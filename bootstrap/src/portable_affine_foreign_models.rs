// Copyright Bret Taylor

use std::collections::BTreeSet;

use crate::{
    ir::Program,
    proof::{OpaqueModelOperand, OpaqueModelSpec, Predicate},
};

use super::{Check, OUTSIDE, Path, Ty, Value, slot_value};

#[derive(Clone, Copy)]
pub(super) struct Owner {
    pub(super) ty: Ty,
    binding: usize,
    id: usize,
}

#[derive(Clone, Default)]
pub(super) struct Facts {
    next_id: usize,
    positive: BTreeSet<(usize, String)>,
}

impl Facts {
    pub(super) fn fresh(&mut self, program: &Program, ty: Ty) -> Check<Owner> {
        let Ty::Aggregate { id, .. } = ty else {
            return Err(OUTSIDE.into());
        };
        let binding = *program.opaque_types.get(&id).ok_or(OUTSIDE)?;
        let id = self.next_id;
        self.next_id = id.checked_add(1).ok_or(OUTSIDE)?;
        Ok(Owner { ty, binding, id })
    }

    pub(super) fn invalidate(&mut self, value: &Value, writes: bool) {
        match value {
            Value::ForeignOwner(owner) => self.positive.retain(|(id, _)| *id != owner.id),
            Value::ForeignLoan {
                owner,
                mutable: true,
                ..
            } if writes => {
                self.positive.retain(|(id, _)| *id != owner.id);
            }
            Value::Reference(reference) if writes && reference.mutable => {
                self.positive
                    .retain(|(id, _)| !reference.foreign.values().any(|owner| owner.id == *id));
            }
            Value::OwnedStorage { fields, .. } => {
                for field in fields {
                    self.invalidate(&field.value, writes);
                }
            }
            _ => {}
        }
    }

    pub(super) fn import_result(
        &mut self,
        slot: usize,
        postcondition: &Predicate,
        result: &Value,
    ) -> Check<()> {
        match postcondition {
            Predicate::And(left, right) => {
                self.import_result(slot, left, result)?;
                self.import_result(slot, right, result)?;
            }
            Predicate::ResultMatch {
                local,
                offset: 0,
                arms,
                ..
            } if *local == slot => {
                let Value::OwnedStorage { tag: Some(tag), .. } = result else {
                    return Err(OUTSIDE.into());
                };
                let (_, arm) = arms
                    .iter()
                    .find(|(candidate, _)| candidate == tag)
                    .ok_or(OUTSIDE)?;
                self.import_result(slot, arm, result)?;
            }
            Predicate::OpaqueModel(spec)
                if let Some((local, offset, words)) = unary_owner(spec)
                    && local == slot
                    && let Some(owner) = owner_at(result, offset, words, spec.binding) =>
            {
                if self.positive.len() >= 64 {
                    return Err("opaque owner model fact budget exhausted".into());
                }
                self.positive.insert((owner.id, spec.name.clone()));
            }
            _ => {}
        }
        Ok(())
    }
}

pub(super) fn unary_owner(spec: &OpaqueModelSpec) -> Option<(usize, usize, usize)> {
    match spec.arguments.as_slice() {
        [
            OpaqueModelOperand::Owner {
                local,
                offset,
                words,
                entry: false,
            },
        ] => Some((*local, *offset, *words)),
        _ => None,
    }
}

pub(super) fn assume_delegated(
    spec: &OpaqueModelSpec,
    path: &mut Path,
    entry: &[Value],
) -> Check<bool> {
    let Some((0, 0, words)) = unary_owner(spec) else {
        return Ok(false);
    };
    let value = slot_value(0, path, entry, false)?;
    let Value::OwnedStorage {
        tag: None, fields, ..
    } = &value
    else {
        return Ok(false);
    };
    let [field] = fields.as_slice() else {
        return Ok(false);
    };
    if !matches!(
        field.value,
        Value::ForeignLoan {
            origin: 0,
            mutable: false,
            local_owned: false,
            ..
        }
    ) {
        return Ok(false);
    }
    let Some(owner) = owner_at(&value, 0, words, spec.binding) else {
        return Ok(false);
    };
    if path.foreign_models.positive.len() >= 64 {
        return Err("opaque owner model fact budget exhausted".into());
    }
    path.foreign_models
        .positive
        .insert((owner.id, spec.name.clone()));
    Ok(true)
}

fn owner_at(value: &Value, offset: usize, words: usize, binding: usize) -> Option<Owner> {
    match value {
        Value::ForeignOwner(owner) | Value::ForeignLoan { owner, .. }
            if offset == 0 && words == owner.ty.words() && binding == owner.binding =>
        {
            Some(*owner)
        }
        Value::OwnedStorage { fields, .. } => fields.iter().find_map(|field| {
            let local = offset.checked_sub(field.offset)?;
            if local >= field.ty.words() {
                return None;
            }
            owner_at(&field.value, local, words, binding)
        }),
        _ => None,
    }
}

pub(super) fn evaluate(
    spec: &OpaqueModelSpec,
    path: &Path,
    entry: &[Value],
    old: bool,
) -> Check<Option<bool>> {
    if old {
        return Ok(None);
    }
    let Some((local, offset, words)) = unary_owner(spec) else {
        return Ok(None);
    };
    let value = slot_value(local, path, entry, false)?;
    Ok(owner_at(&value, offset, words, spec.binding).map(|owner| {
        path.foreign_models
            .positive
            .contains(&(owner.id, spec.name.clone()))
    }))
}
