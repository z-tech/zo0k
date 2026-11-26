//! Opt-in diagnostics of serialized bytes. Never stores message values.
//!
//! Categories are based on exact Rust types used by the P-256 experiment, not
//! byte contents. Unsupported types remain explicitly unclassified.

use std::{any::type_name, collections::BTreeMap};

use serde::Serialize;

use crate::{
    algebra::fields::{P256, P256Ext},
    hash::Hash,
};

#[derive(Clone, Debug, Default, Serialize)]
pub struct Entry {
    pub calls: usize,
    pub bytes: usize,
    pub p256_elements: usize,
    pub p256_ext_elements: usize,
    pub hash_nodes: usize,
    pub fixed_bytes: usize,
    pub length_prefix_bytes: usize,
    pub unclassified_bytes: usize,
}

#[derive(Clone, Debug, Serialize)]
pub struct Record {
    pub phase: String,
    pub stream: String,
    pub rust_type: String,
    pub site: String,
    #[serde(flatten)]
    pub counts: Entry,
}

#[derive(Clone, Debug, Serialize)]
pub struct Report {
    pub format: &'static str,
    pub narg_bytes: usize,
    pub hint_bytes: usize,
    pub total_bytes: usize,
    pub entries: Vec<Record>,
}

#[derive(Debug, Default)]
pub struct ByteLedger {
    phase: &'static str,
    entries: BTreeMap<(&'static str, &'static str, &'static str, String), Entry>,
}

impl ByteLedger {
    pub fn set_phase(&mut self, phase: &'static str) {
        self.phase = phase;
    }

    pub fn record<T: ?Sized>(
        &mut self,
        stream: &'static str,
        bytes: usize,
        file: &'static str,
        line: u32,
        ark: bool,
    ) {
        let kind = type_name::<T>();
        let entry = self
            .entries
            .entry((self.phase, stream, kind, format!("{file}:{line}")))
            .or_default();
        entry.calls += 1;
        entry.bytes += bytes;
        if !ark && kind == type_name::<P256>() && bytes == 32 {
            entry.p256_elements += 1;
        } else if !ark && kind == type_name::<P256Ext>() && bytes == 64 {
            entry.p256_ext_elements += 1;
        } else if !ark && kind == type_name::<Hash>() && bytes == 32 {
            entry.hash_nodes += 1;
        } else if !ark && kind == type_name::<[u8; 32]>() && bytes == 32 {
            // Raw fixed bytes (e.g. the outer transcript hash), not Merkle nodes.
            entry.fixed_bytes += bytes;
        } else if ark
            && kind == type_name::<Vec<P256>>()
            && bytes >= 8
            && (bytes - 8).is_multiple_of(32)
        {
            entry.p256_elements += (bytes - 8) / 32;
            entry.length_prefix_bytes += 8;
        } else if ark
            && kind == type_name::<Vec<P256Ext>>()
            && bytes >= 8
            && (bytes - 8).is_multiple_of(64)
        {
            entry.p256_ext_elements += (bytes - 8) / 64;
            entry.length_prefix_bytes += 8;
        } else {
            entry.unclassified_bytes += bytes;
        }
    }

    pub fn report(&self, narg_bytes: usize, hint_bytes: usize) -> Report {
        let entries: Vec<_> = self
            .entries
            .iter()
            .map(|(&(phase, stream, rust_type, ref site), counts)| Record {
                phase: phase.to_owned(),
                stream: stream.to_owned(),
                rust_type: rust_type.to_owned(),
                site: site.clone(),
                counts: counts.clone(),
            })
            .collect();
        let narg: usize = entries
            .iter()
            .filter(|r| r.stream == "narg")
            .map(|r| r.counts.bytes)
            .sum();
        let hints: usize = entries
            .iter()
            .filter(|r| r.stream == "hints")
            .map(|r| r.counts.bytes)
            .sum();
        assert_eq!(
            narg, narg_bytes,
            "byte ledger did not reconcile narg stream"
        );
        assert_eq!(
            hints, hint_bytes,
            "byte ledger did not reconcile hints stream"
        );
        for r in &entries {
            let e = &r.counts;
            assert_eq!(
                e.bytes,
                32 * e.p256_elements
                    + 64 * e.p256_ext_elements
                    + 32 * e.hash_nodes
                    + e.fixed_bytes
                    + e.length_prefix_bytes
                    + e.unclassified_bytes
            );
        }
        Report {
            format: "zkgolf-serialized-byte-ledger-v1",
            narg_bytes,
            hint_bytes,
            total_bytes: narg_bytes + hint_bytes,
            entries,
        }
    }
}

#[cfg(test)]
mod tests {
    use ark_ff::{AdditiveGroup, Field};
    use ark_serialize::CanonicalSerialize;

    use super::*;
    use crate::transcript::{DomainSeparator, ProverState, codecs::Empty};

    #[test]
    fn ledger_classifies_real_serialization_and_reconciles() {
        let ds = DomainSeparator::protocol(&"ledger-test").instance(&Empty);
        let mut ps = ProverState::new_std(&ds);
        ps.enable_byte_ledger();
        ps.set_byte_ledger_phase("test");
        ps.prover_message(&P256::ONE);
        ps.prover_message(&P256Ext::ONE);
        ps.prover_message(&Hash::default());
        ps.prover_message(&[0u8; 32]);
        ps.prover_hint(&Hash::default());
        ps.prover_hint_ark(&vec![P256::ZERO; 3]);
        ps.prover_hint_ark(&vec![P256Ext::ZERO; 2]);
        let report = ps.byte_ledger_report().unwrap();
        assert_eq!(report.narg_bytes, 160);
        assert_eq!(report.hint_bytes, 272);
        assert_eq!(
            report
                .entries
                .iter()
                .map(|r| r.counts.unclassified_bytes)
                .sum::<usize>(),
            0
        );
        assert_eq!(
            report
                .entries
                .iter()
                .map(|r| r.counts.p256_elements)
                .sum::<usize>(),
            4
        );
        assert_eq!(
            report
                .entries
                .iter()
                .map(|r| r.counts.p256_ext_elements)
                .sum::<usize>(),
            3
        );
        assert_eq!(
            report
                .entries
                .iter()
                .map(|r| r.counts.hash_nodes)
                .sum::<usize>(),
            2
        );
        let proof = ps.proof();
        assert_eq!(
            report.total_bytes,
            proof.narg_string.len() + proof.hints.len()
        );
        assert_eq!(vec![P256Ext::ZERO; 2].compressed_size(), 136);
    }

    #[test]
    fn unknown_types_are_not_misclassified_by_width() {
        let mut ledger = ByteLedger::default();
        ledger.record::<[u8; 64]>("narg", 64, "test", 1, false);
        let report = ledger.report(64, 0);
        assert_eq!(report.entries[0].counts.unclassified_bytes, 64);
        assert_eq!(report.entries[0].counts.p256_ext_elements, 0);
    }

    #[test]
    fn disabled_ledger_records_nothing_and_changes_no_bytes() {
        let ds = DomainSeparator::protocol(&"ledger-test").instance(&Empty);
        let mut normal = ProverState::new_std(&ds);
        let mut recorded = ProverState::new_std(&ds);
        recorded.enable_byte_ledger();
        for ps in [&mut normal, &mut recorded] {
            ps.prover_message(&P256::ONE);
            ps.prover_message(&P256Ext::ONE);
            ps.prover_hint_ark(&vec![P256Ext::ONE; 2]);
        }
        assert!(normal.byte_ledger_report().is_none());
        let a = normal.proof();
        let b = recorded.proof();
        assert_eq!(a.narg_string, b.narg_string);
        assert_eq!(a.hints, b.hints);
    }
}
