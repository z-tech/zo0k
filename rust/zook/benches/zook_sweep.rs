//! Runtime-parameterised timing of Zook commit/open/verify, to look for settings
//! that are fast at a ~2,000-value witness. Settings come from environment variables:
//!   TUNE_FIELD   p256ext (default) | bn254
//!   TUNE_MODE    zk (default) | std
//!   TUNE_SEC     target security bits (default 110)
//!   TUNE_POW     proof-of-work bits per slot (default 0)
//!   TUNE_RATE    starting log2 inverse rate (default 2)
//!   TUNE_FOLD    folding factor (default 4); TUNE_FOLD0 overrides the first round
//!   TUNE_SCHED   stepping (default) | capped:<log_inv_rate> | adaptive[:weight]
//!   TUNE_REGIME  johnson (default) | unique | capacity
//!   TUNE_LOG     log2 witness length (default 11); TUNE_ITERS (default 15)
use std::time::{Duration, Instant};

use ark_std::rand::{rngs::StdRng, SeedableRng};
use whir::{
    algebra::{
        embedding::Identity,
        fields::{Field256, P256Ext, P256},
        linear_form::{Evaluate, LinearForm, MultilinearExtension},
        random_vector,
    },
    hash,
    protocols::params::{
        DecodingRegime, FoldingFactor, KneeWeight, Mode, PowBudget, ProtocolConfig, RateSchedule,
        SecuritySpec, TuningSpec,
    },
    transcript::{codecs::Empty, DomainSeparator, ProverState, VerifierState},
};

// Explicit transport framing: two little-endian u64 lengths plus both byte strings.
fn frame(narg: &[u8], hints: &[u8]) -> Vec<u8> {
    let mut out=Vec::with_capacity(16+narg.len()+hints.len());
    out.extend_from_slice(&(narg.len() as u64).to_le_bytes()); out.extend_from_slice(narg);
    out.extend_from_slice(&(hints.len() as u64).to_le_bytes()); out.extend_from_slice(hints); out
}
fn unframe(bytes: &[u8]) -> Option<(Vec<u8>,Vec<u8>)> {
    let n=usize::try_from(u64::from_le_bytes(bytes.get(..8)?.try_into().ok()?)).ok()?;
    let end=8usize.checked_add(n)?;
    let narg=bytes.get(8..end)?.to_vec();
    let next=end.checked_add(8)?;
    let h=usize::try_from(u64::from_le_bytes(bytes.get(end..next)?.try_into().ok()?)).ok()?;
    let last=next.checked_add(h)?;
    if last!=bytes.len() {return None;}
    Some((narg,bytes.get(next..last)?.to_vec()))
}

fn var(name: &str, default: &str) -> String {
    std::env::var(name).unwrap_or_else(|_| default.to_string())
}
fn num(name: &str, default: u32) -> u32 {
    var(name, &default.to_string()).parse().expect(name)
}
fn median(mut v: Vec<Duration>) -> f64 {
    v.sort();
    v[v.len() / 2].as_secs_f64() * 1000.0
}

fn settings() -> (SecuritySpec, TuningSpec, usize) {
    let log = num("TUNE_LOG", 11);
    let mode = if var("TUNE_MODE", "zk") == "zk" { Mode::ZeroKnowledge } else { Mode::Standard };
    let regime = match var("TUNE_REGIME", "johnson").as_str() {
        "unique" => DecodingRegime::Unique,
        "capacity" => DecodingRegime::Capacity,
        _ => DecodingRegime::Johnson,
    };
    let sched = var("TUNE_SCHED", "stepping");
    let rate_schedule = if let Some(cap) = sched.strip_prefix("capped:") {
        RateSchedule::Capped { max_log_inv_rate: cap.parse().unwrap() }
    } else if let Some(w) = sched.strip_prefix("adaptive") {
        let w = w.trim_start_matches(':');
        RateSchedule::Adaptive {
            knee_weight: if w.is_empty() { KneeWeight::DEFAULT } else { KneeWeight::new(w.parse().unwrap()) },
        }
    } else {
        RateSchedule::Stepping
    };
    let fold = num("TUNE_FOLD", 4) as usize;
    let fold0 = num("TUNE_FOLD0", fold as u32) as usize;
    let folding_factor = if fold0 == fold {
        FoldingFactor::Constant(fold)
    } else {
        FoldingFactor::ConstantFromSecondRound { initial: fold0, rest: fold }
    };
    let spec = SecuritySpec {
        mode,
        decoding_regime: regime,
        target_security_bits: num("TUNE_SEC", 110),
        pow_budget: PowBudget::per_slot(num("TUNE_POW", 0)),
        hash_id: hash::SHA2,
    };
    let tuning = TuningSpec {
        vector_size: 1usize << log,
        starting_log_inv_rate: num("TUNE_RATE", 2),
        folding_factor,
        rate_schedule,
    };
    (spec, tuning, num("TUNE_ITERS", 15) as usize)
}

macro_rules! run {
    ($name:ident, $F:ty, $witness:expr) => {
        fn $name() -> Result<String, String> {
            type F = $F;
            let (spec, tuning, iters) = settings();
            let size = tuning.vector_size;
            let log = size.trailing_zeros() as usize;
            println!("requested_spec={spec:?} tuning={tuning:?}");
            let config = ProtocolConfig::<Identity<F>>::derive(spec, tuning)
                .map_err(|e| format!("derive: {e:?}"))?;
            if std::env::var("TUNE_DEBUG").is_ok() {
                eprintln!("{config:#?}");
            }
            let mut rng = StdRng::seed_from_u64(0);
            let witness: Vec<F> = $witness(&mut rng, size);
            let form = MultilinearExtension::<F> { point: (0..log).map(|i| F::from((i+2) as u64)).collect() };
            let evaluation = form.evaluate(&Identity::<F>::default(), &witness);
            let (mut c, mut p, mut v, mut total) = (vec![], vec![], vec![], vec![]);
            let mut size_samples: Vec<(usize,usize,usize)> = vec![];
            for _ in 0..iters {
                let statement = format!("zook-sweep;copies=2;point={:?};evaluation={evaluation}", form.point);
                let ds = DomainSeparator::protocol(&config).session(&statement).instance(&Empty);
                let mut ps = ProverState::new(&ds, spongefish::instantiations::Hash::<sha2::Sha256>::default());
                let buffer = witness.clone().into();
                let t = Instant::now();
                let committed = config.commit(&mut ps, buffer);
                let commit_elapsed = t.elapsed(); c.push(commit_elapsed);
                let form_ref: &dyn LinearForm<F> = &form;
                let t = Instant::now();
                config.prove(&mut ps, committed, &[form_ref, form_ref], &[evaluation, evaluation]);
                let original_proof = ps.proof();
                let wire = frame(&original_proof.narg_string, &original_proof.hints);
                let prove_elapsed = t.elapsed(); p.push(prove_elapsed); total.push(commit_elapsed + prove_elapsed);
                size_samples.push((wire.len(),original_proof.narg_string.len(),original_proof.hints.len()));
                let (narg,hints)=unframe(&wire).expect("framing roundtrip");
                let mut proof=original_proof.clone(); proof.narg_string=narg; proof.hints=hints;
                assert_eq!(proof,original_proof);
                assert!(unframe(&wire[..wire.len()-1]).is_none());
                let mut trailing=wire.clone(); trailing.push(0); assert!(unframe(&trailing).is_none());
                
                let mut vs = VerifierState::new(&ds, &proof, spongefish::instantiations::Hash::<sha2::Sha256>::default());
                let t = Instant::now();
                let commitment = config.receive_commitment(&mut vs).map_err(|e| format!("{e:?}"))?;
                let claim = config
                    .verify(&mut vs, commitment, &[form_ref, form_ref], &[evaluation, evaluation])
                    .map_err(|e| format!("verify: {e:?}"))?;
                claim.verify(&[form_ref, form_ref]).map_err(|e| format!("final claim: {e:?}"))?;
                vs.check_eof().map_err(|e| format!("trailing data: {e:?}"))?;
                v.push(t.elapsed());
                let mut bad_vs = VerifierState::new(&ds, &proof, spongefish::instantiations::Hash::<sha2::Sha256>::default());
                let bad_commit = config.receive_commitment(&mut bad_vs).map_err(|e| format!("negative receive: {e:?}"))?;
                let bad = config.verify(&mut bad_vs, bad_commit, &[form_ref, form_ref], &[evaluation+F::from(1u64),evaluation]).and_then(|x|x.verify(&[form_ref,form_ref])).and_then(|_| bad_vs.check_eof());
                assert!(bad.is_err(), "wrong evaluation accepted");
                for kind in 0..2 {
                    let mut corrupted=proof.clone();
                    if kind==0 {corrupted.narg_string[0]^=1;} else {corrupted.narg_string.push(0);}
                    let mut cv=VerifierState::new(&ds,&corrupted,spongefish::instantiations::Hash::<sha2::Sha256>::default());
                    let result=config.receive_commitment(&mut cv).and_then(|c| config.verify(&mut cv,c,&[form_ref,form_ref],&[evaluation,evaluation])).and_then(|x|x.verify(&[form_ref,form_ref])).and_then(|_|cv.check_eof());
                    assert!(result.is_err(), "tampered or trailing proof accepted");
                }
            }
            println!("framed_proof_sizes={:?}", size_samples.iter().map(|x|x.0).collect::<Vec<_>>());
            size_samples.sort_unstable();
            let (bytes,narg_bytes,hint_bytes)=size_samples[size_samples.len()/2];
            println!("proof_parts narg={narg_bytes} hints={hint_bytes}; all final verification and wrong-evaluation controls passed; framing/truncation/tamper/EOF checked");
            let (c, p, v) = (median(c), median(p), median(v));
            Ok(format!(
                "commit {c:7.2} ms  open {p:7.2} ms  total {:7.2} ms  verify {v:6.2} ms  proof {bytes:7} B",
                median(total)
            ))
        }
    };
}

fn base_embedded(rng: &mut StdRng, n: usize) -> Vec<P256Ext> {
    {
      let vals: Vec<P256Ext> = std::fs::read_to_string(std::env::var("ZKGOLF_WITNESS").unwrap()).unwrap().lines().map(|x|P256Ext::new(x.parse::<P256>().unwrap(),P256::from(0u64))).collect();
      assert_eq!(vals.len(),n); vals
    }
}
fn plain(rng: &mut StdRng, n: usize) -> Vec<Field256> {
    random_vector::<Field256>(rng, n)
}
run!(run_p256, P256Ext, base_embedded);
run!(run_bn254, Field256, plain);

fn main() {
    let result = if var("TUNE_FIELD", "p256ext") == "bn254" { run_bn254() } else { run_p256() };
    let label = ["TUNE_FIELD", "TUNE_MODE", "TUNE_SEC", "TUNE_POW", "TUNE_RATE", "TUNE_FOLD", "TUNE_FOLD0", "TUNE_SCHED", "TUNE_REGIME", "TUNE_LOG"]
        .iter()
        .filter_map(|k| std::env::var(k).ok().map(|v| format!("{}={v}", k.trim_start_matches("TUNE_").to_lowercase())))
        .collect::<Vec<_>>()
        .join(" ");
    match result {
        Ok(line) => println!("{label:<60} {line}"),
        Err(e) => println!("{label:<60} FAILED {e}"),
    }
}
