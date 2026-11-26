//! Parameter feasibility only: the registered P256 engine can size domains but
//! cannot encode or prove anything. No subgroup generator is fabricated.
//! This is not a native zo0k implementation or a composed security guarantee.
use std::sync::Arc;

use whir::{
    algebra::{
        embedding::Identity,
        fields::{P256Ext, P256},
        ntt::{Polynomials, ReedSolomon, NTT},
    },
    buffer::Buffer,
    hash,
    protocols::params::{
        DecodingRegime, FoldingFactor, Mode, PowBudget, ProtocolConfig, RateSchedule,
        SecuritySpec, TuningSpec,
    },
};

#[derive(Debug)]
struct SizingOnlyRs;
impl ReedSolomon<P256> for SizingOnlyRs {
    fn next_order(&self, size: usize) -> Option<usize> {
        size.checked_next_power_of_two().filter(|&n| n <= 1 << 20)
    }
    fn generator(&self, _: usize) -> P256 {
        panic!("Sizing-only engine has no subgroup generator")
    }
    fn evaluation_points(&self, _: usize, _: usize, _: &[usize]) -> Vec<P256> {
        panic!("Sizing-only engine cannot open commitments")
    }
    fn interleaved_encode(&self, _: Polynomials<'_, P256>, _: usize) -> Buffer<P256> {
        panic!("Sizing-only engine cannot encode")
    }
}

fn settings(size: usize, fold: usize, rate: u32) -> (SecuritySpec, TuningSpec) {
    (
        SecuritySpec {
            mode: Mode::ZeroKnowledge,
            decoding_regime: DecodingRegime::Johnson,
            target_security_bits: 128,
            pow_budget: PowBudget::Forbidden,
            hash_id: hash::SHA2,
        },
        TuningSpec {
            vector_size: size,
            starting_log_inv_rate: rate,
            folding_factor: FoldingFactor::Constant(fold),
            rate_schedule: RateSchedule::Capped {
                max_log_inv_rate: rate,
            },
        },
    )
}

fn main() {
    let (spec, tuning) = settings(2048, 4, 2);
    let stock_error = ProtocolConfig::<Identity<P256>>::derive(spec, tuning)
        .expect_err("Expected the unmodified P256 NTT limitation");
    NTT.insert(Arc::new(SizingOnlyRs) as Arc<dyn ReedSolomon<P256>>);
    let mut entries = Vec::new();
    for size in [512, 2048, 4096] {
        for (fold, rate) in [(4, 2), (2, 4), (2, 6)] {
            let (spec, tuning) = settings(size, fold, rate);
            let native = ProtocolConfig::<Identity<P256>>::derive(spec.clone(), tuning.clone());
            let extension = ProtocolConfig::<Identity<P256Ext>>::derive(spec, tuning);
            let native = match native {
                Ok(config) => {
                    config.validate().expect("Native hypothetical config invariants");
                    serde_json::json!({"config": config})
                }
                Err(error) => serde_json::json!({"error": format!("{error:?}")}),
            };
            let extension = match extension {
                Ok(config) => {
                    config.validate().expect("Extension config invariants");
                    serde_json::json!({"config": config})
                }
                Err(error) => serde_json::json!({"error": format!("{error:?}")}),
            };
            entries.push(serde_json::json!({
                "vector_size": size, "fold": fold, "log_inverse_rate": rate,
                "native_sizing_only": native, "existing_extension": extension,
            }));
        }
    }
    println!("{}", serde_json::to_string_pretty(&serde_json::json!({
        "scope": "Hypothetical native RS parameter sizing; no native proof, encoder or joint CCS-mask openings",
        "security": "128 bits requested per configured step; no composed security assertion",
        "domain_limit": 1 << 20,
        "unmodified_native_failure": format!("{stock_error:?}"),
        "entries": entries,
    })).unwrap());
}
