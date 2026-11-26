//! Complete experimental native-field CCS proof; no established ZK theorem.
#[path = "support/cached_covector.rs"]
mod cached_covector;
#[path = "support/ccs_reduction.rs"]
mod ccs_reduction;
#[path = "support/native_blocked.rs"]
mod native_blocked;
use std::{sync::Arc, time::Instant};

use ark_ff::Field;
use ccs_reduction::{Circuit, MaskLayout, Sponge, F};
use sha2::{Digest, Sha256};
use whir::{
    algebra::{
        embedding::Identity,
        linear_form::LinearForm,
        ntt::{ReedSolomon, NTT},
    },
    hash,
    protocols::params::{
        DecodingRegime, FoldingFactor, Mode, PowBudget, ProtocolConfig, RateSchedule, SecuritySpec,
        TuningSpec,
    },
    transcript::{
        codecs::Empty, DomainSeparator, NargDeserialize, NargSerialize, Proof, ProverState,
        VerificationResult, VerifierState,
    },
};
type Config = ProtocolConfig<Identity<F>>;
#[repr(C)]
struct Timespec {
    seconds: std::os::raw::c_long,
    nanos: std::os::raw::c_long,
}
unsafe extern "C" {
    fn clock_gettime(id: i32, ts: *mut Timespec) -> i32;
}
fn cpu_ms() -> f64 {
    #[cfg(target_os = "macos")]
    const CLOCK: i32 = 12;
    #[cfg(not(target_os = "macos"))]
    const CLOCK: i32 = 2;
    let mut ts = Timespec {
        seconds: 0,
        nanos: 0,
    };
    assert_eq!(unsafe { clock_gettime(CLOCK, &mut ts) }, 0);
    ts.seconds as f64 * 1000.0 + ts.nanos as f64 / 1e6
}
fn ms(t: Instant) -> f64 {
    t.elapsed().as_secs_f64() * 1000.0
}
fn frame(proof: &Proof) -> Vec<u8> {
    let mut b = Vec::with_capacity(16 + proof.narg_string.len() + proof.hints.len());
    b.extend_from_slice(&(proof.narg_string.len() as u64).to_le_bytes());
    b.extend_from_slice(&(proof.hints.len() as u64).to_le_bytes());
    b.extend_from_slice(&proof.narg_string);
    b.extend_from_slice(&proof.hints);
    b
}
fn parse(bytes: &[u8]) -> Option<Proof> {
    let n = usize::try_from(u64::from_le_bytes(bytes.get(..8)?.try_into().ok()?)).ok()?;
    let h = usize::try_from(u64::from_le_bytes(bytes.get(8..16)?.try_into().ok()?)).ok()?;
    let middle = 16usize.checked_add(n)?;
    let end = middle.checked_add(h)?;
    if end != bytes.len() {
        return None;
    }
    Some(Proof {
        narg_string: bytes.get(16..middle)?.to_vec(),
        hints: bytes.get(middle..end)?.to_vec(),
        #[cfg(debug_assertions)]
        pattern: Vec::new(),
    })
}
fn session(layout: MaskLayout, circuit: &Circuit, public: &[F; 3]) -> String {
    format!(
        "{};layout={};circuit-sha256={};circuit-id={};public={},{},{}",
        ccs_reduction::PROTOCOL,
        layout.description(),
        circuit.digest,
        circuit.circuit_id,
        public[0],
        public[1],
        public[2]
    )
}
/// Public-only verifier; no sample/witness parameter or captured private state.
fn verify(
    layout: MaskLayout,
    config: &Config,
    circuit: &Circuit,
    public: &[F; 3],
    proof: &Proof,
    alter_claim: bool,
) -> VerificationResult<()> {
    let ds = DomainSeparator::protocol(config)
        .session(&session(layout, circuit, public))
        .instance(&Empty);
    let mut vs = VerifierState::new(&ds, proof, Sponge::default());
    let commitment = config.receive_commitment(&mut vs)?;
    let claims = ccs_reduction::verify(layout, &mut vs, circuit, public, alter_claim)?;
    let cached: Vec<_> = claims
        .witness
        .iter()
        .map(|f| cached_covector::CachedCovector::new(f.vector.clone()))
        .collect();
    let w: Vec<&dyn LinearForm<F>> = cached.iter().map(|f| f as &dyn LinearForm<F>).collect();
    let a: Vec<&dyn LinearForm<F>> = claims
        .auxiliary
        .iter()
        .map(|f| f as &dyn LinearForm<F>)
        .collect();
    config
        .verify_with_auxiliary_masks(&mut vs, commitment, &w, &a, &claims.values)?
        .verify(&w)?;
    vs.check_eof()
}
fn mutate_scalar(proof: &Proof, offset: usize) -> Proof {
    let mut bad = proof.clone();
    let mut slice = &bad.narg_string[offset..offset + 32];
    let value = F::deserialize_from_narg(&mut slice).unwrap() + F::ONE;
    let mut encoded = Vec::new();
    value.serialize_into_narg(&mut encoded);
    assert_eq!(encoded.len(), 32);
    bad.narg_string[offset..offset + 32].copy_from_slice(&encoded);
    bad
}
fn median(samples: &[serde_json::Value], key: &str) -> f64 {
    let mut values: Vec<f64> = samples.iter().map(|s| s[key].as_f64().unwrap()).collect();
    values.sort_by(f64::total_cmp);
    values[values.len() / 2]
}
fn main() {
    assert!(!cfg!(debug_assertions), "probe requires --release");
    let args: Vec<String> = std::env::args().collect();
    assert!(args.len()>=3,"native_ccs_probe circuit.json source-witness.json [fold=3] [log_inverse_rate=3] [iterations=21] [mask_layout=336|92] [mask_log_inverse_rate=4]");
    let fold: usize = args.get(3).map_or("3", String::as_str).parse().unwrap();
    let rate: u32 = args.get(4).map_or("3", String::as_str).parse().unwrap();
    let iterations: usize = args.get(5).map_or("21", String::as_str).parse().unwrap();
    assert!(iterations > 0 && iterations % 2 == 1);
    let layout = match args.get(6).map_or("336", String::as_str) {
        "336" => MaskLayout::Wide336,
        "92" => MaskLayout::Terminal92,
        _ => panic!("mask layout must be 336 or 92"),
    };
    let mask_rate: u32 = args.get(7).map_or("4", String::as_str).parse().unwrap();
    ccs_reduction::check_reduction();
    native_blocked::check_ffi_rejections();
    let start = Instant::now();
    let circuit_bytes = std::fs::read(&args[1]).expect("public circuit file");
    let circuit = Circuit::load(&circuit_bytes);
    let circuit_load_ms = ms(start);
    assert_eq!(
        (circuit.columns, circuit.rows, circuit.products.len()),
        (1928, 1927, 15379),
        "expected checked source instance"
    );
    let start = Instant::now();
    let (public, witness) =
        circuit.sample(&std::fs::read(&args[2]).expect("separate source sample"));
    let witness_load_and_validation_ms = ms(start);
    let encoder = Arc::new(native_blocked::NativeBlocked::default());
    NTT.insert(encoder.clone() as Arc<dyn ReedSolomon<F>>);
    let start = Instant::now();
    let config = Config::derive_with_auxiliary_masks_and_mask_rate(
        SecuritySpec {
            mode: Mode::ZeroKnowledge,
            decoding_regime: DecodingRegime::Johnson,
            target_security_bits: 128,
            pow_budget: PowBudget::Forbidden,
            hash_id: hash::SHA2,
        },
        TuningSpec {
            vector_size: ccs_reduction::WITNESS_SIZE,
            starting_log_inv_rate: rate,
            folding_factor: FoldingFactor::Constant(fold),
            rate_schedule: RateSchedule::Capped {
                max_log_inv_rate: rate,
            },
        },
        layout.size(),
        mask_rate,
    )
    .expect("joint auxiliary configuration");
    config.validate().unwrap();
    let configuration_ms = ms(start);
    let ds = DomainSeparator::protocol(&config)
        .session(&session(layout, &circuit, &public))
        .instance(&Empty);
    let mut samples = Vec::new();
    let mut cold_prover_ms = 0.0;
    let mut setup_ms = 0.0;
    let mut cold_ledger = None;
    for iteration in 0..=iterations {
        let start = Instant::now();
        let cpu = cpu_ms();
        let mut ps = ProverState::new(&ds, Sponge::default());
        if iteration == 0 {
            ps.enable_byte_ledger();
        }
        ps.set_byte_ledger_phase("ccs-commit-witness-and-auxiliary");
        let phase = Instant::now();
        let commitment = config.commit(&mut ps, witness.clone().into());
        let commit_ms = ms(phase);
        let commit_end = if iteration == 0 {
            ps.byte_ledger_report().unwrap().narg_bytes
        } else {
            0
        };
        ps.set_byte_ledger_phase("ccs-masked-reduction");
        let (claims, reduction) = ccs_reduction::prove(
            layout,
            &mut ps,
            &circuit,
            &public,
            &witness,
            commitment.auxiliary_masks(),
        );
        if iteration == 0 {
            claims.assert_values(&witness, commitment.auxiliary_masks());
        }
        let phase = Instant::now();
        let w: Vec<&dyn LinearForm<F>> = claims
            .witness
            .iter()
            .map(|f| f as &dyn LinearForm<F>)
            .collect();
        let a: Vec<&dyn LinearForm<F>> = claims
            .auxiliary
            .iter()
            .map(|f| f as &dyn LinearForm<F>)
            .collect();
        ps.set_byte_ledger_phase("ccs-joint-opening");
        config
            .prove_with_auxiliary_masks(&mut ps, commitment, &w, &a, &claims.values)
            .expect("joint mixed claims");
        let backend_opening_ms = ms(phase);
        if iteration == 0 {
            cold_ledger = ps.byte_ledger_report();
        }
        let phase = Instant::now();
        let proof = ps.proof();
        let bytes = frame(&proof);
        let serialization_ms = ms(phase);
        let prover_cpu_ms = cpu_ms() - cpu;
        let prover_ms = ms(start);
        let start = Instant::now();
        let cpu = cpu_ms();
        let parsed = parse(&bytes).expect("serialized proof frame");
        verify(layout, &config, &circuit, &public, &parsed, false)
            .expect("complete public-only verification");
        let verifier_cpu_ms = cpu_ms() - cpu;
        let verifier_ms = ms(start);
        if iteration == 0 {
            cold_prover_ms = prover_ms;
            setup_ms = encoder.setup_ms();
            for i in 0..3 {
                let mut changed = public;
                changed[i] += F::ONE;
                assert!(verify(layout, &config, &circuit, &changed, &parsed, false).is_err());
            }
            assert!(verify(layout, &config, &circuit, &public, &parsed, true).is_err());
            for offset in [
                commit_end,
                commit_end + 32,
                commit_end + 32 * (1 + layout.round_fields()),
            ] {
                assert!(verify(
                    layout,
                    &config,
                    &circuit,
                    &public,
                    &mutate_scalar(&parsed, offset),
                    false
                )
                .is_err());
            }
            let mut changed = circuit.clone();
            changed.products[0].coefficient += F::ONE;
            assert!(
                verify(layout, &config, &changed, &public, &parsed, false).is_err(),
                "verifier must derive forms from constraints"
            );
            let mut changed_json: serde_json::Value =
                serde_json::from_slice(&circuit_bytes).unwrap();
            changed_json["terms"][0]["coefficient"] = serde_json::json!("2");
            changed_json.as_object_mut().unwrap().remove("circuit_id");
            let new_id = hex::encode(Sha256::digest(serde_json::to_vec(&changed_json).unwrap()));
            changed_json["circuit_id"] = serde_json::json!(new_id);
            let changed = Circuit::load(&serde_json::to_vec(&changed_json).unwrap());
            assert!(
                verify(layout, &config, &changed, &public, &parsed, false).is_err(),
                "new circuit identity must reject old proof"
            );
            let mut bad = parsed.clone();
            bad.narg_string[0] ^= 1;
            assert!(verify(layout, &config, &circuit, &public, &bad, false).is_err());
            let mut bad = parsed.clone();
            bad.hints.push(0);
            assert!(verify(layout, &config, &circuit, &public, &bad, false).is_err());
            let mut bad = parsed.clone();
            bad.narg_string.pop();
            assert!(verify(layout, &config, &circuit, &public, &bad, false).is_err());
            assert!(parse(&bytes[..bytes.len() - 1]).is_none());
            let mut bad = bytes.clone();
            bad.push(0);
            assert!(parse(&bad).is_none());
        } else {
            assert_eq!(encoder.setup_ms(), setup_ms, "public setup after warmup");
            samples.push(serde_json::json!({"iteration":iteration-1,"prover_ms":prover_ms,"prover_cpu_ms":prover_cpu_ms,"verifier_ms":verifier_ms,"verifier_cpu_ms":verifier_cpu_ms,
                "commit_ms":commit_ms,"tables_ms":reduction.tables_ms,"sumcheck_ms":reduction.sumcheck_ms,"covectors_ms":reduction.covectors_ms,"backend_opening_ms":backend_opening_ms,"serialization_ms":serialization_ms,
                "proof_bytes":bytes.len(),"narg_bytes":proof.narg_string.len(),"hint_bytes":proof.hints.len()}));
        }
    }
    let prover_median = median(&samples, "prover_ms");
    let phases = serde_json::json!({"commit_ms":median(&samples,"commit_ms"),"tables_ms":median(&samples,"tables_ms"),"sumcheck_ms":median(&samples,"sumcheck_ms"),"covectors_ms":median(&samples,"covectors_ms"),"backend_opening_ms":median(&samples,"backend_opening_ms"),"serialization_ms":median(&samples,"serialization_ms")});
    println!("{}",serde_json::to_string_pretty(&serde_json::json!({
        "scope":"Experimental complete masked degree-four CCS proof for the checked projected relation; degree-four masking/joint privacy, extraction, Fiat-Shamir composition and full security accounting remain unresolved",
        "circuit_sha256":circuit.digest,"circuit_id":circuit.circuit_id,"columns":circuit.columns,"rows":circuit.rows,"factored_products":circuit.products.len(),"term_table_size":ccs_reduction::TABLE_SIZE,
        "private_values":circuit.columns-4,"witness_size":ccs_reduction::WITNESS_SIZE,"auxiliary_coefficients":layout.size(),"mask_layout":layout.description(),"term_order":"row-slot","mixed_claims":19,"fold":fold,"log_inverse_rate":rate,"mask_log_inverse_rate":mask_rate,"iterations":iterations,"single_thread":true,
        "requested_security_bits_per_step":128,"hash":"SHA256","pow_bits":0,"circuit_load_ms":circuit_load_ms,"witness_load_and_validation_ms":witness_load_and_validation_ms,"configuration_ms":configuration_ms,
        "cold_prover_including_public_setup_ms":cold_prover_ms,"public_encoder_setup_ms":setup_ms,"cached_encoder_shapes":encoder.cached_shapes(),
        "prover_ms_median":prover_median,"verifier_ms_median":median(&samples,"verifier_ms"),"proof_bytes_median":median(&samples,"proof_bytes")as usize,"phase_medians":phases,"samples":samples,
        "cold_byte_ledger":cold_ledger,"timing_interruption_detected":samples.iter().any(|s|s["prover_ms"].as_f64().unwrap()>1000.0_f64.max(20.0*prover_median)),
        "included":"Fresh commitment randomness and all selected auxiliary masks; witness copy; four table assembly; masked sumcheck; public challenge-dependent covector derivation; all native encodings and field conversions; joint mixed openings; serialization. Verifier includes parse, public covector construction, terminal and final claims, EOF.",
        "excluded":"Source witness generation/loading and reusable checked public circuit/config/kernel loading; cold public setup separately reported. No private tables, masks or reductions reused.",
        "checks":"Every serialized proof completely verified using only public circuit and public inputs. Independent round-polynomial and Boolean-table interpolation checks. All 19 mixed claim values independently checked on warmup. Rejected changed pk_x, pk_y, digest, mu, sumcheck message, terminal masked claim, constraint coefficient (same and recomputed circuit identity), transcript corruption/truncation, trailing hints/frame and malformed framing. FFI length and canonicality rejections."
    })).unwrap());
}
