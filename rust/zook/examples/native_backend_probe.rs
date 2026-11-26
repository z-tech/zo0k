//! Native geometric RS compatibility and exact serialized-size probe.
//! Slow Horner encoding is intentional; timings are not optimized forecasts.
//! This proves synthetic linear claims, not CCS or ECDSA constraints.
#[path = "support/native_horner.rs"]
mod native_horner;

use std::{sync::Arc, time::Instant};
use ark_ff::Field;
use whir::{
    algebra::{embedding::Identity, fields::P256,
        linear_form::{Evaluate, LinearForm, MultilinearExtension}, ntt::{ReedSolomon, NTT}},
    hash,
    protocols::params::{DecodingRegime, FoldingFactor, Mode, PowBudget, ProtocolConfig,
                       RateSchedule, SecuritySpec, TuningSpec},
    transcript::{codecs::Empty, DomainSeparator, Proof, ProverState, VerifierState},
};

fn main() {
    let size: usize = std::env::args().nth(1).unwrap_or("2048".into()).parse().unwrap();
    let fold: usize = std::env::args().nth(2).unwrap_or("4".into()).parse().unwrap();
    let rate: u32 = std::env::args().nth(3).unwrap_or("2".into()).parse().unwrap();
    assert!(size.is_power_of_two() && size <= 4096);
    let encoder = Arc::new(native_horner::NativeHorner::default());
    NTT.insert(encoder.clone() as Arc<dyn ReedSolomon<P256>>);
    let config = ProtocolConfig::<Identity<P256>>::derive(
        SecuritySpec { mode: Mode::ZeroKnowledge, decoding_regime: DecodingRegime::Johnson,
            target_security_bits: 128, pow_budget: PowBudget::Forbidden, hash_id: hash::SHA2 },
        TuningSpec { vector_size: size, starting_log_inv_rate: rate,
            folding_factor: FoldingFactor::Constant(fold),
            rate_schedule: RateSchedule::Capped { max_log_inv_rate: rate } },
    ).expect("Native configuration");
    config.validate().unwrap();
    let witness: Vec<P256> = (0..size).map(|i| P256::from(i as u64 + 7).square()).collect();
    let form = MultilinearExtension::<P256> {
        point: (0..size.trailing_zeros()).map(|i| P256::from(i as u64 + 2)).collect() };
    let value = form.evaluate(&Identity::default(), &witness);
    let form_ref: &dyn LinearForm<P256> = &form;
    let session = format!("native-p256-horner-probe-v1;geometric-rs;generator=2;limit=1048576;point={:?};value={value}", form.point);
    let ds = DomainSeparator::protocol(&config).session(&session).instance(&Empty);
    type Sponge = spongefish::instantiations::Hash<sha2::Sha256>;
    let mut prover = ProverState::new(&ds, Sponge::default());
    let start = Instant::now();
    let committed = config.commit(&mut prover, witness.into());
    let commit_encoder_calls = encoder.take_calls();
    config.prove(&mut prover, committed, &[form_ref, form_ref], &[value, value]);
    let opening_encoder_calls = encoder.take_calls();
    let proof = prover.proof();
    let mut framed = Vec::new();
    framed.extend_from_slice(&(proof.narg_string.len() as u64).to_le_bytes());
    framed.extend_from_slice(&(proof.hints.len() as u64).to_le_bytes());
    framed.extend_from_slice(&proof.narg_string);
    framed.extend_from_slice(&proof.hints);
    let proving_ms = start.elapsed().as_secs_f64() * 1000.0;
    let n = u64::from_le_bytes(framed[..8].try_into().unwrap()) as usize;
    let h = u64::from_le_bytes(framed[8..16].try_into().unwrap()) as usize;
    assert_eq!(16 + n + h, framed.len());
    let mut parsed = proof.clone();
    parsed.narg_string = framed[16..16+n].to_vec();
    parsed.hints = framed[16+n..].to_vec();
    let verify = |proof: &Proof, claimed: P256| {
        let mut verifier = VerifierState::new(&ds, proof, Sponge::default());
        config.receive_commitment(&mut verifier)
            .and_then(|c| config.verify(&mut verifier, c, &[form_ref, form_ref], &[claimed, value]))
            .and_then(|c| c.verify(&[form_ref, form_ref]))
            .and_then(|_| verifier.check_eof())
    };
    let start = Instant::now();
    verify(&parsed, value).expect("Full native verification, final claim and EOF");
    let verifier_encoder_calls = encoder.take_calls();
    let verifier_ms = start.elapsed().as_secs_f64() * 1000.0;
    assert!(verify(&parsed, value + P256::ONE).is_err());
    let mut bad = parsed.clone(); bad.narg_string[0] ^= 1;
    assert!(verify(&bad, value).is_err());
    let mut bad = parsed.clone(); bad.hints.push(0);
    assert!(verify(&bad, value).is_err());
    let mut bad = parsed.clone(); bad.narg_string.pop();
    assert!(verify(&bad, value).is_err());
    println!("{}", serde_json::to_string_pretty(&serde_json::json!({
        "scope": "Synthetic linear claims only; native geometric RS with slow Horner reference encoder; not CCS/ECDSA or an optimized speed benchmark",
        "size": size, "fold": fold, "log_inverse_rate": rate,
        "requested_security_bits_per_step": 128, "pow_bits": 0,
        "domain": "2^j in P256, bound in session", "hash": "SHA256",
        "proof_bytes": framed.len(), "narg_bytes": n, "hint_bytes": h,
        "reference_proving_ms": proving_ms, "verifier_ms": verifier_ms,
        "encoder_call_tuple": "[coefficient_length, codeword_length, polynomial_count]",
        "commit_encoder_calls": commit_encoder_calls,
        "opening_encoder_calls": opening_encoder_calls,
        "verifier_encoder_calls": verifier_encoder_calls,
        "verification": "roundtrip, final claims, EOF, wrong value, corruption, truncation, trailing hints passed",
    })).unwrap());
}
