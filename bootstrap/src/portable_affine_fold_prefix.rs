// Copyright Bret Taylor

//! Ordered fixed-width encodings of a typed immutable sequence.

use std::collections::BTreeMap;

use super::{
    Check, Conditions, Judgment, Key, OUTSIDE, Path, Value, compare, evaluate_term, fold,
    known_inequality, record_goal, slot_value, windows,
};
use crate::{
    ir::Ty,
    linear::Linear,
    proof::{Comparison, FoldPrefixSpec, PrefixProjection},
};

const LIMIT: usize = 16;

#[derive(Clone, PartialEq, Eq)]
pub(super) struct Fact {
    bytes: usize,
    bytes_start: Linear,
    values: usize,
    values_start: Linear,
    count: Linear,
    layout: (u64, u64, u64),
}

impl Fact {
    fn packed_base64(&self) -> bool {
        self.layout.1 == 0
    }
    fn values_extent(&self, ranks: Linear) -> Check<Linear> {
        Ok(ranks.scale(if self.packed_base64() { 3 } else { 1 })?)
    }

    fn packed_value(&self, path: &Path, rank: Linear) -> Check<Option<Linear>> {
        let index = self.values_start.clone().add(rank.scale(3)?)?;
        let mut packed = Linear::constant(0);
        for offset in 0..3 {
            let index = index.clone().add(Linear::constant(offset))?;
            let observed = super::history::initialized_cell(path, self.values, &index)
                .or_else(|| path.reads.get(&(self.values, index.clone())));
            let observed = if observed.is_some() {
                observed
            } else {
                let mut found = None;
                for ((origin, known), value) in &path.reads {
                    if *origin == self.values && windows::direct_equality(path, &index, known)? {
                        found = Some(value);
                        break;
                    }
                }
                found
            };
            let Some(byte) = observed else {
                return Ok(None);
            };
            packed = packed.scale(256)?.add(byte.clone())?;
        }
        Ok(Some(packed))
    }

    pub(super) fn restore_after_call(
        &self,
        path: &mut Path,
        writes_before: Option<usize>,
    ) -> Check<()> {
        let footprint = self.count.clone().scale(i128::from(self.layout.0))?;
        if !path.fold_prefixes.contains(self)
            && windows::call_preserves_range(path, self.bytes, &self.bytes_start, &footprint)?
            && windows::preserved_after_call(
                path,
                writes_before,
                self.values,
                &self.values_start,
                &self.values_extent(self.count.clone())?,
            )?
        {
            retain(path, self.clone())?;
        }
        Ok(())
    }
}

pub(super) fn evaluate(
    spec: &FoldPrefixSpec,
    mut path: Path,
    entry: &[Value],
    old: bool,
    remaining: &mut usize,
    roots: &mut BTreeMap<Key, Judgment>,
) -> Check<Conditions> {
    let Some(base) = &spec.fixed_base else {
        return Err(OUTSIDE.into());
    };
    let PrefixProjection::Integer(ty @ Ty::Unsigned(8 | 16 | 32 | 64)) = spec.projection else {
        return Err(OUTSIDE.into());
    };
    let packed_base64 =
        spec.radix == 0 && spec.bias == 1 && spec.stride == 4 && ty == Ty::Unsigned(8);
    if old
        || spec.storage_offset.is_some()
        || spec.stride == 0
        || spec.stride > 8
        || spec.maximum_width != spec.stride
        || spec.bias > 255
        || spec.radix < 2 && !packed_base64
        || spec.radix > 256 - spec.bias
    {
        return Err(OUTSIDE.into());
    }
    let count = evaluate_term(&spec.bound, &mut path, entry, false, remaining, roots)?;
    let witness = spec
        .witness
        .as_ref()
        .map(|value| evaluate_term(value, &mut path, entry, false, remaining, roots))
        .transpose()?;
    if let Some(witness) = &witness {
        if !witness.terms.is_empty() {
            return Err(OUTSIDE.into());
        }
        record_goal(roots, &path.facts, witness.clone())?;
        record_goal(
            roots,
            &path.facts,
            count
                .clone()
                .sub(witness.clone())?
                .sub(Linear::constant(1))?,
        )?;
    }
    let bounds = if witness.is_some() {
        vec![(path, true)]
    } else if known_inequality(&path.facts, &count.clone().scale(-1)?) {
        return Ok(vec![(path, true)]);
    } else if known_inequality(&path.facts, &count) {
        vec![(path, true)]
    } else {
        compare(
            path,
            count.clone(),
            Linear::constant(0),
            Comparison::Greater,
        )?
    };
    let mut results = Vec::new();
    for (mut path, nonempty) in bounds {
        if !nonempty {
            results.push((path, true));
            continue;
        }
        let bytes = slot_value(spec.bytes, &path, entry, false)?.slice()?;
        let values = slot_value(spec.values, &path, entry, false)?.slice()?;
        if bytes.origin == values.origin || bytes.element != Ty::Unsigned(8) || values.element != ty
        {
            return Err(OUTSIDE.into());
        }
        let offset = evaluate_term(base, &mut path, entry, false, remaining, roots)?;
        let footprint = count.clone().scale(i128::from(spec.stride))?;
        for goal in [
            offset.clone(),
            bytes.length.sub(offset.clone())?.sub(footprint)?,
            values
                .length
                .sub(count.clone().scale(if packed_base64 { 3 } else { 1 })?)?,
        ] {
            record_goal(roots, &path.facts, goal)?;
        }
        let wanted = Fact {
            bytes: bytes.origin,
            bytes_start: bytes.offset.add(offset)?,
            values: values.origin,
            values_start: values.offset,
            count: count.clone(),
            layout: (spec.stride, spec.radix, spec.bias),
        };
        if let Some(witness) = &witness {
            if !established(&path, &wanted)? {
                return Err(OUTSIDE.into());
            }
            let encoded = wanted
                .bytes_start
                .clone()
                .add(witness.clone().scale(i128::from(spec.stride))?)?;
            let expected = if wanted.packed_base64() {
                wanted
                    .packed_value(&path, witness.clone())?
                    .ok_or(OUTSIDE)?
            } else {
                let position = wanted.values_start.clone().add(witness.clone())?;
                super::history::initialized_cell(&path, wanted.values, &position)
                    .or_else(|| path.reads.get(&(wanted.values, position)))
                    .ok_or(OUTSIDE)?
                    .clone()
            };
            fold::instantiate(&mut path, wanted.bytes, encoded, wanted.layout, expected)?;
            results.push((path, true));
        } else if established(&path, &wanted)? {
            results.push((path, true));
        } else {
            let mut holds = path.clone();
            retain(&mut holds, wanted)?;
            results.extend([(holds, true), (path, false)]);
        }
    }
    Ok(results)
}

fn retain(path: &mut Path, fact: Fact) -> Check<()> {
    if path.fold_prefixes.len() == LIMIT {
        return Err("portable fixed fold prefix fact budget exhausted".into());
    }
    path.fold_prefixes.push(fact);
    Ok(())
}

fn established(path: &Path, wanted: &Fact) -> Check<bool> {
    let rank = wanted.count.clone().sub(Linear::constant(1))?;
    let equal = |a, b| windows::direct_equality(path, a, b);
    let zero = Linear::constant(0);
    let mut preceding = equal(&rank, &zero)?;
    for known in &path.fold_prefixes {
        if known.bytes != wanted.bytes
            || known.values != wanted.values
            || known.layout != wanted.layout
            || !equal(&known.bytes_start, &wanted.bytes_start)?
            || !equal(&known.values_start, &wanted.values_start)?
        {
            continue;
        }
        if equal(&known.count, &wanted.count)? {
            return Ok(true);
        }
        preceding |= equal(&known.count, &rank)?;
    }
    if !preceding {
        return Ok(false);
    }

    // A successful runtime read provides exactly the value encoded by the
    // adjoining fold. Both facts carry their current backing identity.
    let encoded = wanted
        .bytes_start
        .clone()
        .add(rank.clone().scale(i128::from(wanted.layout.0))?)?;
    if wanted.packed_base64() {
        if let Some(value) = wanted.packed_value(path, rank)? {
            return fold::encoded_cell(path, wanted.bytes, &encoded, wanted.layout, &value);
        }
        return Ok(false);
    }
    let position = wanted.values_start.clone().add(rank.clone())?;
    for ((origin, index), value) in &path.reads {
        if *origin == wanted.values
            && equal(index, &position)?
            && fold::encoded_cell(path, wanted.bytes, &encoded, wanted.layout, value)?
        {
            return Ok(true);
        }
    }
    Ok(false)
}

pub(super) fn forget(path: &mut Path, origin: usize) {
    path.fold_prefixes
        .retain(|fact| fact.bytes != origin && fact.values != origin);
}

pub(super) fn write(path: &mut Path, write: &windows::WriteWindow) -> Check<()> {
    for fact in std::mem::take(&mut path.fold_prefixes) {
        if fact.values == write.origin
            && !windows::disjoint_range(
                path,
                write,
                &fact.values_start,
                &fact.values_extent(fact.count.clone())?,
            )?
        {
            continue;
        }
        let extent = fact.count.clone().scale(i128::from(fact.layout.0))?;
        if fact.bytes != write.origin
            || windows::disjoint_range(path, write, &fact.bytes_start, &extent)?
        {
            path.fold_prefixes.push(fact);
        }
    }
    Ok(())
}

pub(super) fn encodes(
    path: &Path,
    bytes: (usize, &Linear),
    values: (usize, &Linear),
    count: &Linear,
    stride: u64,
) -> Check<bool> {
    for fact in &path.fold_prefixes {
        if fact.bytes == bytes.0
            && fact.values == values.0
            && fact.layout == (stride, 256, 0)
            && windows::direct_equality(path, &fact.bytes_start, bytes.1)?
            && windows::direct_equality(path, &fact.values_start, values.1)?
            && windows::direct_equality(path, &fact.count, count)?
        {
            return Ok(true);
        }
    }
    Ok(false)
}
