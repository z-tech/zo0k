//! Compare the same linear-opening statement, not complete proof protocols.
//! The separate crate is the only place where both implementations are linked.
use bizook3::{field::F128 as B, protocol as bizook, sha::Rng};
use flock_core::{
    field::F128 as F,
    pcs::{
        hiding,
        ligerito::{LigeritoProfile, LigeritoSecurityConfig},
    },
};
use std::{error::Error, time::Instant};

const BIZOOK_BITS: u32 = 110;
const CONTEXT: &[u8] = b"same-packed-linear-opening-v1";

#[derive(Clone)]
struct Sample {
    commit_ms: f64,
    open_ms: f64,
    verify_ms: f64,
    proof_bytes: usize,
    commitment_bytes: usize,
}
fn ms(t: Instant) -> f64 {
    t.elapsed().as_secs_f64() * 1000.0
}
fn median(mut values: Vec<f64>) -> f64 {
    values.sort_by(f64::total_cmp);
    if values.len() % 2 == 1 {
        values[values.len() / 2]
    } else {
        (values[values.len() / 2 - 1] + values[values.len() / 2]) / 2.0
    }
}
fn as_f(x: B) -> F {
    F::new(x.0 as u64, (x.0 >> 64) as u64)
}

fn native(
    w: &[F],
    a: &[F],
    b: F,
    previous: &mut Option<[u8; 32]>,
) -> Result<Sample, Box<dyn Error>> {
    let start = Instant::now();
    let state = hiding::commit(w)?;
    let root = state.commitment();
    let root_bytes = bincode::serialize(&root)?;
    let commit_ms = ms(start);
    assert_ne!(
        *previous,
        Some(root.root),
        "native commitment reused random masks"
    );
    *previous = Some(root.root);
    let start = Instant::now();
    let proof = state.open(a, b, CONTEXT)?;
    let proof_bytes = bincode::serialize(&proof)?;
    let open_ms = ms(start);
    let start = Instant::now();
    let received_root: hiding::Commitment = bincode::deserialize(&root_bytes)?;
    let received: hiding::Proof = bincode::deserialize(&proof_bytes)?;
    let valid = hiding::verify(&received_root, a, b, CONTEXT, &received);
    let verify_ms = ms(start);
    assert!(valid, "native proof rejected");
    // Untimed correctness check, matching the direct Bizook check below.
    assert!(!hiding::verify(
        &received_root,
        a,
        b + F::ONE,
        CONTEXT,
        &received
    ));
    Ok(Sample {
        commit_ms,
        open_ms,
        verify_ms,
        proof_bytes: proof_bytes.len(),
        commitment_bytes: root_bytes.len(),
    })
}

fn direct(
    w: &[B],
    a: &[B],
    b: B,
    previous: &mut Option<[u8; 32]>,
) -> Result<Sample, Box<dyn Error>> {
    let start = Instant::now();
    // Explicit security parameter avoids an inherited BZ3_SEC environment
    // silently changing this comparison. OS entropy is inside the timer.
    let mut rng = Rng::from_os()?;
    let mut state = bizook::commit_with(w, &[], &[], BIZOOK_BITS, &mut rng, true)?;
    let root = state.root();
    let commit_ms = ms(start);
    assert_ne!(
        *previous,
        Some(root),
        "Bizook commitment reused random masks"
    );
    *previous = Some(root);
    let start = Instant::now();
    let proof = state.prove(a, b, CONTEXT)?;
    // Native open consumes and frees its commitment state; include the same
    // release here instead of leaving Bizook's large buffers outside timing.
    drop(state);
    let open_ms = ms(start);
    let start = Instant::now();
    let valid = bizook::verify_with(w.len(), &[], &[], BIZOOK_BITS, &root, a, b, CONTEXT, &proof);
    let verify_ms = ms(start);
    assert!(valid, "Bizook proof rejected");
    assert!(!bizook::verify_with(
        w.len(),
        &[],
        &[],
        BIZOOK_BITS,
        &root,
        a,
        b + B::ONE,
        CONTEXT,
        &proof
    ));
    Ok(Sample {
        commit_ms,
        open_ms,
        verify_ms,
        proof_bytes: proof.len(),
        commitment_bytes: root.len(),
    })
}

fn print_sample(name: &str, n: usize, trial: usize, s: &Sample) {
    println!("TRIAL system={name} n={n} trial={trial} warmup={} commit_ms={:.4} open_ms={:.4} total_ms={:.4} verify_ms={:.4} proof_bytes={} commitment_bytes={} wire_bytes={}",
        trial==0,s.commit_ms,s.open_ms,s.commit_ms+s.open_ms,s.verify_ms,s.proof_bytes,s.commitment_bytes,s.proof_bytes+s.commitment_bytes);
}
fn summary(name: &str, n: usize, s: &[Sample]) {
    let med = |f: fn(&Sample) -> f64| median(s.iter().map(f).collect());
    let min_bytes = s.iter().map(|v| v.proof_bytes).min().unwrap();
    let max_bytes = s.iter().map(|v| v.proof_bytes).max().unwrap();
    println!("MEDIAN system={name} n={n} repeats={} threads=1 commit_ms={:.4} open_ms={:.4} total_ms={:.4} verify_ms={:.4} proof_bytes_min={min_bytes} proof_bytes_max={max_bytes} commitment_bytes={}",
        s.len(),med(|v|v.commit_ms),med(|v|v.open_ms),med(|v|v.commit_ms+v.open_ms),med(|v|v.verify_ms),s[0].commitment_bytes);
}
fn parameters(n: usize) -> Result<(), Box<dyn Error>> {
    // Mirrors the public documented native hiding layout; opening checks the
    // actual implementation, and these are reporting values, never protocol input.
    let native_cells = (512 + n.div_ceil(32)).next_power_of_two() * 64;
    let m = native_cells.trailing_zeros() as usize + 7;
    let s = LigeritoSecurityConfig::derive_profile(m, LigeritoProfile::Secure)?;
    let (p, _) = s.to_prover_verifier_configs()?;
    let l = bizook::Layout::new(n, &[], &[], BIZOOK_BITS)?;
    println!("PARAM native n={n} target_bits={} padded_field_cells={native_cells} m={m} initial_k={} rates_log2={:?} queries={:?} query_grinding={:?} fold_grinding={:?} ood={:?} merkle=Blake3 transcript=Blake3 form_digest=SHA256 analysis={}",s.target_security_bits,p.initial_k,p.log_inv_rates,p.queries,p.grinding_bits,p.fold_grinding_bits,p.ood_samples,s.analysis_version);
    println!("PARAM bizook n={n} target_bits={} triples=0 members=0 l0={} p0={} m0={} d0={} queries0={} l1={} d1={} queries1={} merkle=SHA256 transcript=SHA256",l.sec,l.l0,l.p0,l.m0,l.d0,l.t0,l.l1,l.d1,l.t1);
    Ok(())
}
fn run(repeats: usize) -> Result<(), Box<dyn Error>> {
    println!("SCOPE same vector/form/target over GF(2^128), one linear opening; not complete Zlock versus Bizook; security settings differ");
    println!("BUILD arch={} os={} target_feature_aes={} target_feature_sha2={} threads={} profile=release lto=thin target_cpu=native",std::env::consts::ARCH,std::env::consts::OS,cfg!(target_feature="aes"),cfg!(target_feature="sha2"),rayon::current_num_threads());
    println!("TIMING includes fresh OS entropy, masks, encoder, commitments, opening, native serialization/deserialization; excludes public input construction and target calculation; one warmup per system/size");
    for n in [16_384, 65_536] {
        parameters(n)?;
        let mut seed = [42u8; 32];
        seed[..8].copy_from_slice(&(n as u64).to_le_bytes());
        let mut data = Rng::from_seed(seed);
        let bw = data.fields(n);
        let ba = data.fields(n);
        let bb = bizook3::field::dot(&ba, &bw);
        let fw: Vec<_> = bw.iter().copied().map(as_f).collect();
        let fa: Vec<_> = ba.iter().copied().map(as_f).collect();
        let fb = fa.iter().zip(&fw).fold(F::ZERO, |s, (&x, &y)| s + x * y);
        assert_eq!(
            fb,
            as_f(bb),
            "field representations or inner products differ"
        );
        let (mut native_samples, mut bizook_samples) = (Vec::new(), Vec::new());
        let (mut previous_native, mut previous_bizook) = (None, None);
        for trial in 0..=repeats {
            let (ns, bs) = if trial % 2 == 0 {
                let ns = native(&fw, &fa, fb, &mut previous_native)?;
                let bs = direct(&bw, &ba, bb, &mut previous_bizook)?;
                (ns, bs)
            } else {
                let bs = direct(&bw, &ba, bb, &mut previous_bizook)?;
                let ns = native(&fw, &fa, fb, &mut previous_native)?;
                (ns, bs)
            };
            print_sample("native-hiding", n, trial, &ns);
            print_sample("direct-bizook", n, trial, &bs);
            if trial != 0 {
                native_samples.push(ns);
                bizook_samples.push(bs);
            }
        }
        summary("native-hiding", n, &native_samples);
        summary("direct-bizook", n, &bizook_samples);
    }
    Ok(())
}
fn main() -> Result<(), Box<dyn Error>> {
    let repeats = std::env::args()
        .nth(1)
        .map(|s| s.parse::<usize>())
        .transpose()?
        .unwrap_or(5);
    if repeats == 0 {
        return Err("repeat count must be positive".into());
    }
    // A single local worker contains all Rayon work; direct Bizook is built
    // without its optional parallel feature. No global hardware thread pool.
    let pool = rayon::ThreadPoolBuilder::new().num_threads(1).build()?;
    pool.install(|| run(repeats).map_err(|e| e.to_string()))
        .map_err(Into::into)
}
