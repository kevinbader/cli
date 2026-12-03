/*
 * SPDX-FileCopyrightText: 2020 Stalwart Labs LLC <hello@stalw.art>
 *
 * SPDX-License-Identifier: AGPL-3.0-only OR LicenseRef-SEL
 */

use crate::error::Result;
use crate::plan::AT_TYPE;
use crate::plan::error::{ApplyError, OpRef, PlanError, RefSite};
use crate::plan::format::PlanRef;
use crate::plan::matcher::Signature;
use crate::plan::refs::ClientIdRegistry;
use crate::plan::store::Object;
use crate::schema::{Field, FieldType, Fields, ObjectDef, ObjectSchema, ScalarType, Schema};
use serde_json::Value;
use std::borrow::Cow;
use std::collections::{HashMap, HashSet};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MergeRule {
    /// Set or Map property: keys are identity; emit JSON pointer patches per key.
    Collection,
    /// ObjectList property: match existing items on the listed item properties,
    /// JSON-pointer-patching matched items in place and appending unmatched items.
    ObjectList(Vec<String>),
}

#[derive(Debug, Clone, Default)]
pub struct MergeFields(Vec<(String, MergeRule)>);

impl MergeFields {
    pub fn parse(
        def: ObjectDef<'_>,
        raw: Option<Value>,
        op: OpRef,
    ) -> std::result::Result<Option<Self>, PlanError> {
        let map = match raw {
            None | Some(Value::Null) => return Ok(None),
            Some(Value::Object(m)) if m.is_empty() => return Ok(None),
            Some(Value::Object(m)) => m,
            Some(_) => return Err(PlanError::MergeFieldsNotObject { op }),
        };

        let display = def.display_name();
        let fields = def.all_fields();
        let mut rules = Vec::with_capacity(map.len());

        for (prop, rule_val) in map {
            if !fields.is_empty() && fields.get(&prop).is_none() {
                return Err(PlanError::MergeFieldUnknownProperty {
                    op,
                    property: prop,
                    object: display.to_string(),
                });
            }

            let prop_defs: Vec<&Field> = fields.defs(&prop).collect();
            if !prop_defs.is_empty() && prop_defs.iter().all(|f| !f.is_patchable()) {
                return Err(PlanError::MergeFieldNotPatchable {
                    op,
                    property: prop,
                    object: display.to_string(),
                });
            }

            let rule = match prop_defs.first().map(|f| &f.typ) {
                Some(FieldType::Set { .. } | FieldType::Map { .. }) => match rule_val {
                    Value::Null | Value::Bool(true) => MergeRule::Collection,
                    Value::Array(arr) if arr.is_empty() => MergeRule::Collection,
                    _ => {
                        return Err(PlanError::MergeFieldInvalidRule {
                            op,
                            property: prop,
                            detail: "expected null, true, or [] for a set/map property".to_string(),
                        });
                    }
                },
                Some(FieldType::ObjectList { object_name, .. }) => {
                    let keys = parse_item_match_keys(op, &prop, rule_val)?;
                    validate_item_match_keys(op, &prop, object_name, def.schema(), &keys)?;
                    MergeRule::ObjectList(keys)
                }
                Some(_) => {
                    return Err(PlanError::MergeFieldNotCollection {
                        op,
                        property: prop,
                        object: display.to_string(),
                    });
                }
                None => match rule_val {
                    Value::Null | Value::Bool(true) => MergeRule::Collection,
                    Value::Array(arr) if arr.is_empty() => MergeRule::Collection,
                    other => MergeRule::ObjectList(parse_item_match_keys(op, &prop, other)?),
                },
            };

            rules.push((prop, rule));
        }

        Ok(Some(MergeFields(rules)))
    }

    pub fn get(&self, property: &str) -> Option<&MergeRule> {
        self.0
            .iter()
            .find(|(p, _)| p == property)
            .map(|(_, rule)| rule)
    }

    pub fn iter(&self) -> impl Iterator<Item = (&str, &MergeRule)> {
        self.0.iter().map(|(p, r)| (p.as_str(), r))
    }
}

fn parse_item_match_keys(
    op: OpRef,
    property: &str,
    rule_val: Value,
) -> std::result::Result<Vec<String>, PlanError> {
    let Value::Array(arr) = rule_val else {
        return Err(PlanError::MergeFieldInvalidRule {
            op,
            property: property.to_string(),
            detail: "expected a non-empty list of item property names for an objectList property"
                .to_string(),
        });
    };
    if arr.is_empty() {
        return Err(PlanError::MergeFieldInvalidRule {
            op,
            property: property.to_string(),
            detail: "objectList match key list cannot be empty".to_string(),
        });
    }
    let mut keys = Vec::with_capacity(arr.len());
    for item in arr {
        let Some(s) = item.as_str().filter(|s| !s.is_empty()) else {
            return Err(PlanError::MergeFieldInvalidRule {
                op,
                property: property.to_string(),
                detail: "every item match key must be a non-empty string".to_string(),
            });
        };
        keys.push(s.to_string());
    }
    Ok(keys)
}

fn validate_item_match_keys(
    op: OpRef,
    property: &str,
    item_object_name: &str,
    schema: &Schema,
    keys: &[String],
) -> std::result::Result<(), PlanError> {
    let Some(item_shape) = schema.schemas.get(item_object_name) else {
        return Ok(());
    };
    let is_multi = matches!(item_shape, ObjectSchema::Multiple { .. });
    for key in keys {
        if key == AT_TYPE {
            if !is_multi {
                return Err(PlanError::MergeFieldInvalidRule {
                    op,
                    property: property.to_string(),
                    detail: format!(
                        "`@type` cannot be used in match keys because `{item_object_name}` is not a multi-variant type"
                    ),
                });
            }
            continue;
        }
        let exists = match item_shape {
            ObjectSchema::Single { schema_name } => schema
                .fields
                .get(schema_name)
                .is_none_or(|f| f.properties.contains_key(key)),
            ObjectSchema::Multiple { variants } => variants.iter().any(|v| {
                v.schema_name
                    .as_deref()
                    .and_then(|sn| schema.fields.get(sn))
                    .is_some_and(|f| f.properties.contains_key(key))
            }),
        };
        if !exists {
            return Err(PlanError::MergeFieldUnknownItemProperty {
                op,
                property: property.to_string(),
                item_property: key.clone(),
                item_object: item_object_name.to_string(),
            });
        }
    }
    Ok(())
}

pub fn validate_merge_refs(
    def: ObjectDef<'_>,
    merge_fields: &MergeFields,
    body: &Object,
    declared: &HashSet<&str>,
) -> std::result::Result<(), PlanError> {
    let fields = def.fields_of(body);
    let schema = def.schema();
    for (prop, rule) in merge_fields.iter() {
        let Some(Value::Object(entries)) = body.get(prop) else {
            continue;
        };
        let field_typ = fields.and_then(|f| f.properties.get(prop)).map(|f| &f.typ);
        match (rule, field_typ) {
            (
                MergeRule::Collection,
                Some(
                    FieldType::Set {
                        class: ScalarType::ObjectId { .. },
                        ..
                    }
                    | FieldType::Map {
                        key_class: ScalarType::ObjectId { .. },
                        ..
                    },
                ),
            ) => {
                for raw_key in entries.keys() {
                    if let Some(cid) = PlanRef::client_id(raw_key)
                        && !declared.contains(cid)
                    {
                        return Err(PlanError::unresolved(def, RefSite::Merge, prop, cid));
                    }
                }
            }
            (
                MergeRule::ObjectList(match_keys),
                Some(FieldType::ObjectList { object_name, .. }),
            ) => {
                let item_shape = schema.schemas.get(object_name);
                for item_val in entries.values() {
                    let Some(item_obj) = item_val.as_object() else {
                        continue;
                    };
                    let item_fields = item_fields_of(schema, item_shape, item_obj);
                    for mk in match_keys {
                        if mk == AT_TYPE {
                            continue;
                        }
                        let is_ref = item_fields
                            .and_then(|f| f.properties.get(mk))
                            .is_some_and(Field::is_object_id);
                        if is_ref
                            && let Some(cid) = item_obj.get(mk).and_then(PlanRef::client_id_of)
                            && !declared.contains(cid)
                        {
                            return Err(PlanError::unresolved(
                                def,
                                RefSite::Merge,
                                &format!("{prop}.{mk}"),
                                cid,
                            ));
                        }
                    }
                }
            }
            _ => {}
        }
    }
    Ok(())
}

fn item_fields_of<'s>(
    schema: &'s Schema,
    shape: Option<&'s ObjectSchema>,
    item: &Object,
) -> Option<&'s Fields> {
    match shape? {
        ObjectSchema::Single { schema_name } => schema.fields.get(schema_name),
        ObjectSchema::Multiple { variants } => {
            let at_type = item.get(AT_TYPE).and_then(Value::as_str)?;
            let variant = variants.iter().find(|v| v.name == at_type)?;
            schema.fields.get(variant.schema_name.as_deref()?)
        }
    }
}

pub fn escape_pointer_segment(seg: &str) -> Cow<'_, str> {
    if !seg.contains(['~', '/']) {
        return Cow::Borrowed(seg);
    }
    let mut out = String::with_capacity(seg.len() + 4);
    for ch in seg.chars() {
        match ch {
            '~' => out.push_str("~0"),
            '/' => out.push_str("~1"),
            _ => out.push(ch),
        }
    }
    Cow::Owned(out)
}

pub fn unescape_pointer_segment(seg: &str) -> Cow<'_, str> {
    if !seg.contains('~') {
        return Cow::Borrowed(seg);
    }
    Cow::Owned(seg.replace("~1", "/").replace("~0", "~"))
}

fn resolve_object_refs(
    schema: &Schema,
    shape: Option<&ObjectSchema>,
    obj: &Object,
    ids: &ClientIdRegistry,
) -> Object {
    let fields = item_fields_of(schema, shape, obj);
    obj.iter()
        .map(|(k, v)| {
            let resolved = match fields.and_then(|f| f.properties.get(k)) {
                Some(f) => resolve_field_refs(schema, &f.typ, v, ids),
                None => v.clone(),
            };
            (k.clone(), resolved)
        })
        .collect()
}

/// Resolve known `#clientId` references inside JSON-pointer patch payloads.
/// Stalwart's JMAP `createdIds` substitution does not rewrite `#ref` values nested under
/// JSON-pointer patch keys (for example `aliases/0/domainId` or `aliases/4`), so any
/// already-resolved client ID in `ObjectId` positions must be substituted before patching.
fn resolve_field_refs(
    schema: &Schema,
    field_typ: &FieldType,
    val: &Value,
    ids: &ClientIdRegistry,
) -> Value {
    match (field_typ, val) {
        (FieldType::ObjectId { .. }, _) => {
            if let Some(cid) = PlanRef::client_id_of(val)
                && let Some(server_id) = ids.get(cid)
            {
                Value::String(server_id.to_string())
            } else {
                val.clone()
            }
        }
        (FieldType::Set { class, .. }, Value::Object(map)) => {
            let is_key_ref = matches!(class, ScalarType::ObjectId { .. });
            let out: Object = map
                .iter()
                .map(|(k, v)| {
                    let rk = if is_key_ref
                        && let Some(cid) = PlanRef::client_id(k)
                        && let Some(server_id) = ids.get(cid)
                    {
                        server_id.to_string()
                    } else {
                        k.clone()
                    };
                    (rk, v.clone())
                })
                .collect();
            Value::Object(out)
        }
        (
            FieldType::Map {
                key_class,
                value_class,
                ..
            },
            Value::Object(map),
        ) => {
            let is_key_ref = matches!(key_class, ScalarType::ObjectId { .. });
            let out: Object = map
                .iter()
                .map(|(k, v)| {
                    let rk = if is_key_ref
                        && let Some(cid) = PlanRef::client_id(k)
                        && let Some(server_id) = ids.get(cid)
                    {
                        server_id.to_string()
                    } else {
                        k.clone()
                    };
                    (
                        rk,
                        resolve_field_refs(schema, &value_class.field_type(), v, ids),
                    )
                })
                .collect();
            Value::Object(out)
        }
        (FieldType::Object { object_name, .. }, Value::Object(obj)) => Value::Object(
            resolve_object_refs(schema, schema.schemas.get(object_name), obj, ids),
        ),
        (FieldType::ObjectList { object_name, .. }, Value::Object(map)) => {
            let shape = schema.schemas.get(object_name);
            let out: Object = map
                .iter()
                .map(|(k, v)| match v.as_object() {
                    Some(obj) => (
                        k.clone(),
                        Value::Object(resolve_object_refs(schema, shape, obj, ids)),
                    ),
                    None => (k.clone(), v.clone()),
                })
                .collect();
            Value::Object(out)
        }
        _ => val.clone(),
    }
}

pub struct MergeContext<'a> {
    pub def: ObjectDef<'a>,
    pub fields: Option<&'a Fields>,
    pub existing: Option<&'a Object>,
    pub ids: &'a ClientIdRegistry,
}

impl MergeRule {
    /// Emit JMAP JSON-pointer patches into `patch` for a single `mergeFields` property on a
    /// matched existing object, preserving all existing entries not matched by `desired_val`.
    pub fn apply(
        &self,
        ctx: &MergeContext<'_>,
        prop: &str,
        desired_val: &Value,
        patch: &mut Object,
    ) -> Result<()> {
        let Some(desired_map) = desired_val.as_object() else {
            patch.insert(prop.to_string(), desired_val.clone());
            return Ok(());
        };
        let (def, fields, existing, ids) = (ctx.def, ctx.fields, ctx.existing, ctx.ids);
        let field_typ = fields.and_then(|f| f.properties.get(prop)).map(|f| &f.typ);
        let prop_esc = escape_pointer_segment(prop);

        match self {
            MergeRule::Collection => {
                let is_key_ref = matches!(
                    field_typ,
                    Some(
                        FieldType::Set {
                            class: ScalarType::ObjectId { .. },
                            ..
                        } | FieldType::Map {
                            key_class: ScalarType::ObjectId { .. },
                            ..
                        }
                    )
                );
                let map_value_class = match field_typ {
                    Some(FieldType::Map { value_class, .. }) => Some(value_class),
                    _ => None,
                };
                for (raw_key, entry_val) in desired_map {
                    let resolved_key: Cow<'_, str> =
                        if is_key_ref && let Some(cid) = PlanRef::client_id(raw_key) {
                            Cow::Borrowed(ids.resolve_ref(def, RefSite::Merge, prop, cid)?)
                        } else {
                            Cow::Borrowed(raw_key.as_str())
                        };
                    let resolved_val = match map_value_class {
                        Some(vc) => {
                            resolve_field_refs(def.schema(), &vc.field_type(), entry_val, ids)
                        }
                        None => entry_val.clone(),
                    };
                    let ptr = format!("{prop_esc}/{}", escape_pointer_segment(&resolved_key));
                    patch.insert(ptr, resolved_val);
                }
                Ok(())
            }
            MergeRule::ObjectList(match_keys) => {
                let schema = def.schema();
                let item_shape = match field_typ {
                    Some(FieldType::ObjectList { object_name, .. }) => {
                        schema.schemas.get(object_name)
                    }
                    _ => None,
                };
                let is_multi = matches!(item_shape, Some(ObjectSchema::Multiple { .. }));

                let existing_map = existing
                    .and_then(|o| o.get(prop))
                    .and_then(Value::as_object);
                let mut next_idx: usize = 0;
                let mut existing_by_sig: HashMap<String, Vec<&str>> = HashMap::new();

                if let Some(emap) = existing_map {
                    for (ekey, eval) in emap {
                        if let Ok(n) = ekey.parse::<usize>() {
                            next_idx = next_idx.max(n.saturating_add(1));
                        }
                        let Some(eobj) = eval.as_object() else {
                            continue;
                        };
                        let mut sig = Signature::default();
                        if is_multi {
                            sig.push(eobj.get(AT_TYPE));
                        }
                        for mk in match_keys {
                            sig.push(eobj.get(mk));
                        }
                        existing_by_sig
                            .entry(sig.into_inner())
                            .or_default()
                            .push(ekey.as_str());
                    }
                }

                let mut ordered: Vec<(&String, &Value)> = desired_map.iter().collect();
                ordered.sort_by(
                    |(a, _), (b, _)| match (a.parse::<usize>(), b.parse::<usize>()) {
                        (Ok(na), Ok(nb)) => na.cmp(&nb),
                        (Ok(_), Err(_)) => std::cmp::Ordering::Less,
                        (Err(_), Ok(_)) => std::cmp::Ordering::Greater,
                        (Err(_), Err(_)) => a.cmp(b),
                    },
                );

                let mut matched_desired_sigs: HashSet<String> = HashSet::new();

                for (_, dval) in ordered {
                    let Some(dobj) = dval.as_object() else {
                        continue;
                    };
                    let item_fields = item_fields_of(schema, item_shape, dobj);
                    let mut sig = Signature::default();
                    if is_multi {
                        let Some(at_type) = dobj.get(AT_TYPE) else {
                            return Err(ApplyError::MissingMergeItemProperty {
                                object: def.display_name().to_string(),
                                field: prop.to_string(),
                                property: AT_TYPE.to_string(),
                            }
                            .into());
                        };
                        sig.push(Some(at_type));
                    }
                    for mk in match_keys {
                        let Some(raw) = dobj.get(mk) else {
                            return Err(ApplyError::MissingMergeItemProperty {
                                object: def.display_name().to_string(),
                                field: prop.to_string(),
                                property: mk.clone(),
                            }
                            .into());
                        };
                        let is_ref = item_fields
                            .and_then(|f| f.properties.get(mk))
                            .is_some_and(Field::is_object_id);
                        if is_ref && let Some(cid) = PlanRef::client_id_of(raw) {
                            let resolved =
                                ids.resolve_ref(def, RefSite::Merge, &format!("{prop}.{mk}"), cid)?;
                            let resolved_val = Value::String(resolved.to_string());
                            sig.push(Some(&resolved_val));
                        } else {
                            sig.push(Some(raw));
                        }
                    }
                    let sig_str = sig.into_inner();
                    if !matched_desired_sigs.insert(sig_str.clone()) {
                        return Err(ApplyError::DuplicateMergeItem {
                            object: def.display_name().to_string(),
                            field: prop.to_string(),
                            properties: match_keys.join(", "),
                        }
                        .into());
                    }

                    match existing_by_sig.get(&sig_str).map(Vec::as_slice) {
                        Some([exist_key]) => {
                            let key_esc = escape_pointer_segment(exist_key);
                            for (sub_k, sub_v) in dobj {
                                if sub_k == AT_TYPE {
                                    continue;
                                }
                                let prop_def = item_fields.and_then(|f| f.properties.get(sub_k));
                                if prop_def.is_some_and(|pf| !pf.is_patchable()) {
                                    continue;
                                }
                                let resolved_v = match prop_def {
                                    Some(pf) => resolve_field_refs(schema, &pf.typ, sub_v, ids),
                                    None => sub_v.clone(),
                                };
                                let ptr = format!(
                                    "{prop_esc}/{key_esc}/{}",
                                    escape_pointer_segment(sub_k)
                                );
                                patch.insert(ptr, resolved_v);
                            }
                        }
                        Some(many) if many.len() > 1 => {
                            return Err(ApplyError::AmbiguousMergeItem {
                                object: def.display_name().to_string(),
                                field: prop.to_string(),
                                count: many.len(),
                                properties: match_keys.join(", "),
                            }
                            .into());
                        }
                        _ => {
                            let create_item: Object = dobj
                                .iter()
                                .filter_map(|(sub_k, sub_v)| {
                                    let prop_def =
                                        item_fields.and_then(|f| f.properties.get(sub_k));
                                    if prop_def.is_some_and(|pf| pf.is_server_set()) {
                                        return None;
                                    }
                                    let resolved_v = match prop_def {
                                        Some(pf) => resolve_field_refs(schema, &pf.typ, sub_v, ids),
                                        None => sub_v.clone(),
                                    };
                                    Some((sub_k.clone(), resolved_v))
                                })
                                .collect();
                            patch.insert(
                                format!("{prop_esc}/{next_idx}"),
                                Value::Object(create_item),
                            );
                            next_idx += 1;
                        }
                    }
                }
                Ok(())
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::plan::op::Plan;
    use crate::schema::{FieldUpdate, ObjectType, ObjectVariant, StringFormat};
    use serde_json::json;

    fn test_schema() -> Schema {
        let mut schema = Schema::default();
        schema.objects.insert(
            "x:Domain".into(),
            ObjectType::Object {
                description: "Domain".into(),
                permission_prefix: "sysDomain".into(),
                enterprise: false,
            },
        );
        schema.schemas.insert(
            "x:Domain".into(),
            ObjectSchema::Single {
                schema_name: "x:Domain".into(),
            },
        );
        let mut dom_fields = Fields::default();
        dom_fields.properties.insert(
            "name".into(),
            Field {
                description: "Domain name".into(),
                typ: FieldType::String {
                    format: StringFormat::String,
                    min_length: None,
                    max_length: None,
                    nullable: false,
                },
                update: FieldUpdate::Mutable,
                enterprise: false,
            },
        );
        schema.fields.insert("x:Domain".into(), dom_fields);

        schema.objects.insert(
            "x:Account".into(),
            ObjectType::Object {
                description: "Account".into(),
                permission_prefix: "sysAccount".into(),
                enterprise: false,
            },
        );
        schema.schemas.insert(
            "x:Account".into(),
            ObjectSchema::Multiple {
                variants: vec![ObjectVariant {
                    name: "User".into(),
                    label: "User".into(),
                    schema_name: Some("x:UserAccount".into()),
                }],
            },
        );
        let mut user_fields = Fields::default();
        user_fields.properties.insert(
            "name".into(),
            Field {
                description: "name".into(),
                typ: FieldType::String {
                    format: StringFormat::String,
                    min_length: None,
                    max_length: None,
                    nullable: false,
                },
                update: FieldUpdate::Mutable,
                enterprise: false,
            },
        );
        user_fields.properties.insert(
            "domainId".into(),
            Field {
                description: "domainId".into(),
                typ: FieldType::ObjectId {
                    object_name: "x:Domain".into(),
                    nullable: false,
                },
                update: FieldUpdate::Mutable,
                enterprise: false,
            },
        );
        user_fields.properties.insert(
            "aliases".into(),
            Field {
                description: "aliases".into(),
                typ: FieldType::ObjectList {
                    object_name: "x:EmailAlias".into(),
                    min_items: None,
                    max_items: None,
                },
                update: FieldUpdate::Mutable,
                enterprise: false,
            },
        );
        user_fields.properties.insert(
            "credentials".into(),
            Field {
                description: "credentials".into(),
                typ: FieldType::ObjectList {
                    object_name: "x:Credential".into(),
                    min_items: None,
                    max_items: None,
                },
                update: FieldUpdate::Mutable,
                enterprise: false,
            },
        );
        user_fields.properties.insert(
            "memberGroupIds".into(),
            Field {
                description: "groups".into(),
                typ: FieldType::Set {
                    class: ScalarType::ObjectId {
                        object_name: "x:Account/Group".into(),
                    },
                    min_items: None,
                    max_items: None,
                },
                update: FieldUpdate::Mutable,
                enterprise: false,
            },
        );
        schema.fields.insert("x:UserAccount".into(), user_fields);

        schema.schemas.insert(
            "x:EmailAlias".into(),
            ObjectSchema::Single {
                schema_name: "x:EmailAlias".into(),
            },
        );
        let mut alias_fields = Fields::default();
        alias_fields.properties.insert(
            "name".into(),
            Field {
                description: "local".into(),
                typ: FieldType::String {
                    format: StringFormat::String,
                    min_length: None,
                    max_length: None,
                    nullable: false,
                },
                update: FieldUpdate::Mutable,
                enterprise: false,
            },
        );
        alias_fields.properties.insert(
            "domainId".into(),
            Field {
                description: "domain".into(),
                typ: FieldType::ObjectId {
                    object_name: "x:Domain".into(),
                    nullable: false,
                },
                update: FieldUpdate::Mutable,
                enterprise: false,
            },
        );
        alias_fields.properties.insert(
            "enable".into(),
            Field {
                description: "enable".into(),
                typ: FieldType::Boolean,
                update: FieldUpdate::Mutable,
                enterprise: false,
            },
        );
        schema.fields.insert("x:EmailAlias".into(), alias_fields);

        schema.schemas.insert(
            "x:Credential".into(),
            ObjectSchema::Multiple {
                variants: vec![
                    ObjectVariant {
                        name: "Password".into(),
                        label: "Password".into(),
                        schema_name: Some("x:PasswordCredential".into()),
                    },
                    ObjectVariant {
                        name: "ApiKey".into(),
                        label: "ApiKey".into(),
                        schema_name: Some("x:SecondaryCredential".into()),
                    },
                ],
            },
        );
        let mut pw_fields = Fields::default();
        pw_fields.properties.insert(
            "credentialId".into(),
            Field {
                description: "id".into(),
                typ: FieldType::String {
                    format: StringFormat::String,
                    min_length: None,
                    max_length: None,
                    nullable: false,
                },
                update: FieldUpdate::ServerSet,
                enterprise: false,
            },
        );
        pw_fields.properties.insert(
            "secret".into(),
            Field {
                description: "secret".into(),
                typ: FieldType::String {
                    format: StringFormat::Secret,
                    min_length: None,
                    max_length: None,
                    nullable: false,
                },
                update: FieldUpdate::Mutable,
                enterprise: false,
            },
        );
        pw_fields.properties.insert(
            "allowedIps".into(),
            Field {
                description: "allowedIps".into(),
                typ: FieldType::Set {
                    class: ScalarType::String {
                        format: StringFormat::IpNetwork,
                        min_length: None,
                        max_length: None,
                    },
                    min_items: None,
                    max_items: None,
                },
                update: FieldUpdate::Mutable,
                enterprise: false,
            },
        );
        schema
            .fields
            .insert("x:PasswordCredential".into(), pw_fields);
        schema
            .fields
            .insert("x:SecondaryCredential".into(), Fields::default());

        schema
    }

    #[test]
    fn merges_aliases_preserving_webadmin_entries() {
        let schema = test_schema();
        let def = schema.get_object("x:Account").unwrap();
        let mut ids = ClientIdRegistry::default();
        ids.insert("dom-a".into(), "d1".into());
        ids.insert("dom-b".into(), "d2".into());

        let existing: Object = serde_json::from_value(json!({
            "@type": "User",
            "id": "u1",
            "name": "kevin",
            "domainId": "d1",
            "aliases": {
                "0": {"name": "postmaster", "domainId": "d1", "enable": false, "description": "custom"},
                "3": {"name": "webadmin-only", "domainId": "d1", "enable": true}
            }
        }))
        .unwrap();

        let desired = json!({
            "0": {"name": "postmaster", "domainId": "#dom-a", "enable": true},
            "1": {"name": "tlsrpt", "domainId": "#dom-a", "enable": true},
            "2": {"name": "postmaster", "domainId": "#dom-b", "enable": true}
        });

        let fields = def.fields_of(&existing);
        let rule = MergeRule::ObjectList(vec!["name".into(), "domainId".into()]);
        let ctx = MergeContext {
            def,
            fields,
            existing: Some(&existing),
            ids: &ids,
        };
        let mut patch = Object::new();
        rule.apply(&ctx, "aliases", &desired, &mut patch).unwrap();

        // Matched item 0 patched in place (preserving description) with resolved server IDs;
        // unmatched items appended at 4 and 5 with resolved server IDs; index 3 untouched.
        assert_eq!(patch.get("aliases/0/enable"), Some(&json!(true)));
        assert_eq!(patch.get("aliases/0/name"), Some(&json!("postmaster")));
        assert_eq!(patch.get("aliases/0/domainId"), Some(&json!("d1")));
        assert!(patch.get("aliases/0/description").is_none());
        assert!(patch.get("aliases/3").is_none());
        assert_eq!(
            patch.get("aliases/4"),
            Some(&json!({"name": "tlsrpt", "domainId": "d1", "enable": true}))
        );
        assert_eq!(
            patch.get("aliases/5"),
            Some(&json!({"name": "postmaster", "domainId": "d2", "enable": true}))
        );
    }

    #[test]
    fn merges_credentials_preserving_apikey_and_totp() {
        let schema = test_schema();
        let def = schema.get_object("x:Account").unwrap();
        let ids = ClientIdRegistry::default();

        let existing: Object = serde_json::from_value(json!({
            "@type": "User",
            "id": "u-admin",
            "name": "admin",
            "domainId": "d1",
            "credentials": {
                "0": {"@type": "ApiKey", "credentialId": "1", "secret": "********"},
                "1": {"@type": "Password", "credentialId": "2", "secret": "********", "otpUrl": "********", "allowedIps": {"127.0.0.1/32": true}}
            }
        }))
        .unwrap();

        let desired = json!({
            "0": {"@type": "Password", "secret": "$6$new", "allowedIps": {"100.64.0.0/10": true}}
        });

        let fields = def.fields_of(&existing);
        let rule = MergeRule::ObjectList(vec!["@type".into()]);
        let ctx = MergeContext {
            def,
            fields,
            existing: Some(&existing),
            ids: &ids,
        };
        let mut patch = Object::new();
        rule.apply(&ctx, "credentials", &desired, &mut patch)
            .unwrap();

        assert!(patch.get("credentials/0").is_none());
        assert_eq!(patch.get("credentials/1/secret"), Some(&json!("$6$new")));
        assert_eq!(
            patch.get("credentials/1/allowedIps"),
            Some(&json!({"100.64.0.0/10": true}))
        );
        assert!(patch.get("credentials/1/otpUrl").is_none());
        assert!(patch.get("credentials/1/@type").is_none());
    }

    #[test]
    fn merges_set_with_ref_keys() {
        let schema = test_schema();
        let def = schema.get_object("x:Account").unwrap();
        let mut ids = ClientIdRegistry::default();
        ids.insert("grp-a".into(), "g42".into());

        let existing: Object = serde_json::from_value(json!({
            "@type": "User",
            "memberGroupIds": {"g1": true}
        }))
        .unwrap();
        let desired = json!({"#grp-a": true});
        let fields = def.fields_of(&existing);
        let ctx = MergeContext {
            def,
            fields,
            existing: Some(&existing),
            ids: &ids,
        };
        let mut patch = Object::new();
        MergeRule::Collection
            .apply(&ctx, "memberGroupIds", &desired, &mut patch)
            .unwrap();

        assert_eq!(patch.get("memberGroupIds/g42"), Some(&json!(true)));
        assert!(patch.get("memberGroupIds/g1").is_none());
    }

    #[test]
    fn rejects_invalid_merge_fields_at_parse_time() {
        let schema = test_schema();
        // Scalar field cannot be merged
        let bad_scalar = r#"{"@type":"upsert","object":"Account","matchOn":["name","domainId"],"mergeFields":{"name":null},"value":{"u":{"@type":"User","name":"a","domainId":"d1"}}}"#;
        assert!(Plan::parse(&schema, bad_scalar).is_err());

        // Unknown item match property
        let bad_item_prop = r#"{"@type":"upsert","object":"Account","matchOn":["name","domainId"],"mergeFields":{"aliases":["bogus"]},"value":{"u":{"@type":"User","name":"a","domainId":"d1"}}}"#;
        assert!(Plan::parse(&schema, bad_item_prop).is_err());

        // Unresolved ref in mergeFields objectList match key caught at parse/dry-run
        let bad_ref = r##"{"@type":"upsert","object":"Account","matchOn":["name"],"mergeFields":{"aliases":["name","domainId"]},"value":{"u":{"@type":"User","name":"a","domainId":"d1","aliases":{"0":{"name":"postmaster","domainId":"#missing","enable":true}}}}}"##;
        assert!(Plan::parse(&schema, bad_ref).is_err());

        // Valid plan parses cleanly
        let ok_plan = concat!(
            r##"{"@type":"upsert","object":"Domain","matchOn":["name"],"value":{"dom-a":{"name":"example.com"}}}"##,
            "\n",
            r##"{"@type":"upsert","object":"Account","matchOn":["name","domainId"],"mergeFields":{"aliases":["name","domainId"],"credentials":["@type"]},"value":{"u":{"@type":"User","name":"a","domainId":"#dom-a","aliases":{"0":{"name":"postmaster","domainId":"#dom-a","enable":true}}}}}"##,
        );
        assert!(Plan::parse(&schema, ok_plan).is_ok());
    }
}
