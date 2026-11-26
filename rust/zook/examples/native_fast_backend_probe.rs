//! Whole native backend benchmark, synthetic linear claims only. Not CCS/ECDSA.
#[path = "support/native_blocked.rs"] mod native_blocked;
#[allow(dead_code)] #[path = "support/native_horner.rs"] mod native_horner;
use std::{sync::Arc, time::Instant};
use ark_ff::Field;
use whir::{
    algebra::{embedding::Identity, fields::P256,
        linear_form::{Evaluate, LinearForm, MultilinearExtension},
        ntt::{PolynomialSegment, Polynomials, ReedSolomon, NTT}},
    buffer::{Buffer, BufferOps}, hash,
    protocols::params::{DecodingRegime, FoldingFactor, Mode, PowBudget, ProtocolConfig, RateSchedule, SecuritySpec, TuningSpec},
    transcript::{codecs::Empty, DomainSeparator, Proof, ProverState, VerifierState},
};
#[repr(C)] struct Timespec { seconds: std::os::raw::c_long, nanos: std::os::raw::c_long }
unsafe extern "C" { fn clock_gettime(id: i32, ts: *mut Timespec) -> i32; }
fn cpu_ms() -> f64 {
    #[cfg(target_os="macos")] const CLOCK: i32 = 12;
    #[cfg(not(target_os="macos"))] const CLOCK: i32 = 2;
    let mut ts = Timespec { seconds: 0, nanos: 0 };
    assert_eq!(unsafe { clock_gettime(CLOCK, &mut ts) }, 0);
    ts.seconds as f64 * 1000.0 + ts.nanos as f64 / 1e6
}
fn frame(proof: &Proof) -> Vec<u8> {
    let mut bytes = Vec::with_capacity(16 + proof.narg_string.len() + proof.hints.len());
    bytes.extend_from_slice(&(proof.narg_string.len() as u64).to_le_bytes());
    bytes.extend_from_slice(&(proof.hints.len() as u64).to_le_bytes());
    bytes.extend_from_slice(&proof.narg_string); bytes.extend_from_slice(&proof.hints); bytes
}
fn parse(bytes: &[u8]) -> Option<Proof> {
    let n = usize::try_from(u64::from_le_bytes(bytes.get(..8)?.try_into().ok()?)).ok()?;
    let h = usize::try_from(u64::from_le_bytes(bytes.get(8..16)?.try_into().ok()?)).ok()?;
    let middle = 16usize.checked_add(n)?; let end = middle.checked_add(h)?;
    if end != bytes.len() { return None; }
    Some(Proof { narg_string: bytes.get(16..middle)?.to_vec(), hints: bytes.get(middle..end)?.to_vec(),
                 #[cfg(debug_assertions)] pattern: Vec::new() })
}
fn median(values: impl Iterator<Item=f64>) -> f64 {
    let mut values: Vec<_> = values.collect(); values.sort_by(f64::total_cmp); values[values.len()/2]
}
fn check_adapter() {
    native_blocked::check_ffi_rejections();
    let fast = native_blocked::NativeBlocked::default(); let slow = native_horner::NativeHorner::default();
    for k in [1, 3, 7, 16] { for count in [1, 3] {
        let split = k / 2;
        let left: Buffer<P256> = (0..count*split).map(|i| P256::from(i as u64+91).pow([31])).collect::<Vec<_>>().into();
        let right: Buffer<P256> = (0..count*(k-split)).map(|i| P256::from(i as u64+203).pow([29])).collect::<Vec<_>>().into();
        let left_refs=[&left];let right_refs=[&right];
        let parts=[PolynomialSegment::new(&left_refs,count,split), PolynomialSegment::new(&right_refs,count,k-split)];
        let actual=fast.interleaved_encode(Polynomials::from_segments(&parts),64);
        let expected=slow.interleaved_encode(Polynomials::from_segments(&parts),64);
        assert_eq!(actual.to_slice(),expected.to_slice());
    }}
}
fn main() {
    assert!(!cfg!(debug_assertions), "benchmark requires --release");
    let args: Vec<_> = std::env::args().collect();
    let size: usize=args.get(1).map_or("2048",String::as_str).parse().unwrap();
    let fold: usize=args.get(2).map_or("2",String::as_str).parse().unwrap();
    let rate: u32=args.get(3).map_or("4",String::as_str).parse().unwrap();
    let iterations: usize=args.get(4).map_or("21",String::as_str).parse().unwrap();
    assert!(size.is_power_of_two() && size<=4096 && iterations>0 && iterations%2==1);
    check_adapter();
    let encoder=Arc::new(native_blocked::NativeBlocked::default());
    NTT.insert(encoder.clone() as Arc<dyn ReedSolomon<P256>>);
    let start=Instant::now();
    let config=ProtocolConfig::<Identity<P256>>::derive(
        SecuritySpec{mode:Mode::ZeroKnowledge,decoding_regime:DecodingRegime::Johnson,target_security_bits:128,pow_budget:PowBudget::Forbidden,hash_id:hash::SHA2},
        TuningSpec{vector_size:size,starting_log_inv_rate:rate,folding_factor:FoldingFactor::Constant(fold),rate_schedule:RateSchedule::Capped{max_log_inv_rate:rate}}
    ).expect("native config");config.validate().unwrap();
    let config_ms=start.elapsed().as_secs_f64()*1000.0;
    let witness:Vec<P256>=(0..size).map(|i|P256::from(i as u64+7).pow([37])).collect();
    let form=MultilinearExtension::<P256>{point:(0..size.trailing_zeros()).map(|i|P256::from(i as u64+2)).collect()};
    let value=form.evaluate(&Identity::default(),&witness); let form_ref:&dyn LinearForm<P256>=&form;
    let session=format!("native-p256-blocked-v1;geometric-rs;generator=2;limit=1048576;point={:?};value={value}",form.point);
    let ds=DomainSeparator::protocol(&config).session(&session).instance(&Empty);
    type Sponge=spongefish::instantiations::Hash<sha2::Sha256>;
    let verify=|proof:&Proof,claimed:P256|{
        let mut vs=VerifierState::new(&ds,proof,Sponge::default());
        config.receive_commitment(&mut vs)
            .and_then(|c|config.verify(&mut vs,c,&[form_ref,form_ref],&[claimed,value]))
            .and_then(|c|c.verify(&[form_ref,form_ref])).and_then(|_|vs.check_eof())
    };
    let mut samples=Vec::new();let mut cold_ms=0.0;let mut setup_ms=0.0;
    for iteration in 0..=iterations {
        let start=Instant::now();let cpu=cpu_ms();
        let mut ps=ProverState::new(&ds,Sponge::default());
        let commitment=config.commit(&mut ps,witness.clone().into());
        config.prove(&mut ps,commitment,&[form_ref,form_ref],&[value,value]);
        let bytes=frame(&ps.proof());
        let prover_cpu_ms=cpu_ms()-cpu;let prover_ms=start.elapsed().as_secs_f64()*1000.0;
        let start=Instant::now();let cpu=cpu_ms();
        let proof=parse(&bytes).expect("framed readback");verify(&proof,value).expect("complete verify");
        let verifier_cpu_ms=cpu_ms()-cpu;let verifier_ms=start.elapsed().as_secs_f64()*1000.0;
        if iteration==0 {
            cold_ms=prover_ms;setup_ms=encoder.setup_ms();
            assert!(verify(&proof,value+P256::ONE).is_err());
            let mut bad=proof.clone();bad.narg_string[0]^=1;assert!(verify(&bad,value).is_err());
            let mut bad=proof.clone();bad.hints.push(0);assert!(verify(&bad,value).is_err());
            let mut bad=proof.clone();bad.narg_string.pop();assert!(verify(&bad,value).is_err());
            assert!(parse(&bytes[..bytes.len()-1]).is_none());
            let mut bad=bytes.clone();bad.push(0);assert!(parse(&bad).is_none());
        }else{
            assert_eq!(encoder.setup_ms(),setup_ms,"new public setup appeared after warmup");
            samples.push(serde_json::json!({"iteration":iteration-1,"prover_ms":prover_ms,"prover_cpu_ms":prover_cpu_ms,"verifier_ms":verifier_ms,"verifier_cpu_ms":verifier_cpu_ms,"proof_bytes":bytes.len(),"narg_bytes":proof.narg_string.len(),"hint_bytes":proof.hints.len()}));
        }
    }
    let prover_median=median(samples.iter().map(|s|s["prover_ms"].as_f64().unwrap()));
    let interrupted=samples.iter().any(|s|s["prover_ms"].as_f64().unwrap()>1000.0_f64.max(20.0*prover_median));
    println!("{}",serde_json::to_string_pretty(&serde_json::json!({
        "scope":"Complete native backend proofs of two synthetic linear claims; not CCS/ECDSA, no external constraint-reduction or joint-mask proof included",
        "size":size,"fold":fold,"log_inverse_rate":rate,"iterations":iterations,"single_thread":true,
        "requested_security_bits_per_step":128,"hash":"SHA256","pow_bits":0,
        "configuration_ms":config_ms,"cold_prover_including_public_setup_ms":cold_ms,"public_encoder_setup_ms":setup_ms,"cached_encoder_shapes":encoder.cached_shapes(),
        "prover_ms_median":prover_median,"verifier_ms_median":median(samples.iter().map(|s|s["verifier_ms"].as_f64().unwrap())),
        "proof_bytes_median":median(samples.iter().map(|s|s["proof_bytes"].as_f64().unwrap())) as usize,
        "timing_interruption_detected":interrupted,"samples":samples,
        "included":"ProverState construction, private input copying, random masks, encoding and all Rust/C++ field conversions, commitments, openings, allocation, serialization; verifier parsing and complete checks",
        "excluded":"Witness generation and reusable config/domain/kernel setup; separately recorded cold/setup costs",
        "checks":"8 segmented-buffer FFI/Horner comparisons; FFI rejects noncanonical field values, invalid input/output byte lengths and zero polynomial count; every serialized proof fully verified; wrong value, corruption, malformed frame, truncated transcript and trailing hint/frame rejection",
    })).unwrap());
}
