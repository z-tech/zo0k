//! Actual one-use precomputation measurements; see precompute_results.md.
use ark_ff::AdditiveGroup;
mod mldsa_field;
use mldsa_field::{Q as Field64,Q8 as F};
use std::{sync::Arc, time::Instant};
use whir::{
    algebra::{
        embedding::Basefield,
        linear_form::{Evaluate, LinearForm, MultilinearExtension},
        ntt::{self, ReedSolomon},
    },
    buffer::{BufferOps},
    hash,
    protocols::params::{
        DecodingRegime, FoldingFactor, Mode, PowBudget, ProtocolConfig, RateSchedule, SecuritySpec,
        TuningSpec,
    },
    transcript::{codecs::Empty, DomainSeparator, ProverState, VerifierState},
};

fn median(v: &[f64]) -> f64 {
    let mut s = v.to_vec();
    s.sort_by(f64::total_cmp);
    s[s.len() / 2]
}
type M = Basefield<F>;
type H = spongefish::instantiations::Hash<sha2::Sha256>;
type PS = ProverState<H>;
type CW = whir::protocols::zook::CommittedWitness<M>;
type Prepared<'a> =
    whir::protocols::zook::commit::PreparedCommitment<'a, M, H, ark_std::rand::rngs::StdRng>;
use whir::transcript::{codecs::U64, VerificationError, VerificationResult};
struct Pending<'a> {
    ps: Option<PS>,
    masks: Option<Prepared<'a>>,
    committed: Option<CW>,
}
fn config(log: u32, sec: u32, first: usize) -> ProtocolConfig<M> {
    let c = ProtocolConfig::<M>::derive(
        SecuritySpec {
            mode: Mode::ZeroKnowledge,
            decoding_regime: DecodingRegime::Johnson,
            target_security_bits: sec,
            pow_budget: PowBudget::Forbidden,
            hash_id: if std::env::var_os("PRECOMPUTE_BLAKE3").is_some() {
                hash::BLAKE3
            } else {
                hash::SHA2
            },
        },
        TuningSpec {
            vector_size: 1 << log,
            starting_log_inv_rate: 2,
            folding_factor: FoldingFactor::ConstantFromSecondRound {
                initial: first,
                rest: 4,
            },
            rate_schedule: RateSchedule::Stepping,
        },
    )
    .unwrap();
    c.validate().unwrap();
    c
}
fn point(log: u32, claim: u32, nonce: u64) -> Vec<F> {
    (0..log)
        .map(|i| {
            mldsa_field::sample(2+3*i as u64+17*claim as u64+nonce*31)
        })
        .collect()
}
fn forms(log: u32, nonce: u64, key_split: bool) -> [MultilinearExtension<F>; 2] {
    std::array::from_fn(|j| {
        let p = point(if key_split { 14 } else { log }, j as u32, nonce);
        MultilinearExtension {
            point: p[(p.len() - log as usize)..].to_vec(),
        }
    })
}
// The opening API does not absorb its input claims itself. Fix the public
// nonce, BOTH full point descriptions, and BOTH values before batching.
fn bind_claims(ps: &mut PS, nonce: u64, forms: &[MultilinearExtension<F>; 2], values: &[F; 2]) {
    ps.prover_message(&U64(nonce));
    for f in forms {
        ps.prover_messages(&f.point);
    }
    ps.prover_messages(values);
}
fn receive_claims(
    vs: &mut VerifierState<H>,
    nonce: u64,
    forms: &[MultilinearExtension<F>; 2],
    values: &[F; 2],
) -> VerificationResult<()> {
    let got: U64 = vs.prover_message()?;
    if got.0 != nonce {
        return Err(VerificationError);
    }
    for expected in forms
        .iter()
        .flat_map(|f| f.point.iter())
        .chain(values.iter())
    {
        let got: F = vs.prover_message()?;
        if got != *expected {
            return Err(VerificationError);
        }
    }
    Ok(())
}
fn verify(
    c: &ProtocolConfig<M>,
    proof: &whir::transcript::Proof,
    nonce: u64,
    fs: &[MultilinearExtension<F>; 2],
    values: &[F; 2],
) -> VerificationResult<()> {
    let ds = DomainSeparator::protocol(c)
        .session(&"one-use-precompute-bound-openings-v1")
        .instance(&Empty);
    let mut vs = VerifierState::new(&ds, proof, H::default());
    let commitment = c.receive_commitment(&mut vs)?;
    receive_claims(&mut vs, nonce, fs, values)?;
    let refs: [&dyn LinearForm<F>; 2] = [&fs[0], &fs[1]];
    c.verify(&mut vs, commitment, &refs, values)?
        .verify(&refs)?;
    vs.check_eof()
}
fn witness(log: u32, key_split: bool, index: usize) -> Vec<Field64> {
    (0..1 << log)
        .map(|i| {
            let offset = if key_split && index == 1 { 8192 } else { 0 };
            if key_split && i + offset >= 9216 {
                Field64::ZERO
            } else {
                Field64::from(((i + offset) as u64).wrapping_mul(2654435761) % 8380417)
            }
        })
        .collect()
}
fn run(mode: &str, logs: &[u32], sec: u32, first: usize, iters: usize, key_split: bool) {
    let configs: Vec<_> = logs.iter().map(|&log| config(log, sec, first)).collect();
    let witnesses: Vec<_> = logs
        .iter()
        .enumerate()
        .map(|(index, &log)| witness(log, key_split, index))
        .collect();
    for (i, c) in configs.iter().enumerate() {
        println!("config mode={mode} part={i} log={} security={sec} first={first} analytic_bits={} rounds={} joint_values={} joint_codeword={}",logs[i],c.analytic_bits(),c.num_rounds(),c.joint_masks().unwrap().commit().vector_size(),c.joint_masks().unwrap().commit().codeword_length());
    }
    let (mut offline, mut finish, mut eval, mut opening, mut online, mut verifies, mut sizes) =
        (vec![], vec![], vec![], vec![], vec![], vec![], vec![]);
    let mut previous: Vec<Option<Vec<u8>>> = vec![None; logs.len()];
    for iteration in 0..iters + 2 {
        let nonce = iteration as u64 + 1;
        let states: Vec<_> = configs
            .iter()
            .map(|c| {
                let ds = DomainSeparator::protocol(c)
                    .session(&"one-use-precompute-bound-openings-v1")
                    .instance(&Empty);
                ProverState::new(&ds, H::default())
            })
            .collect();
        let t = Instant::now();
        let mut pending = Vec::new();
        for ((c, ps), w) in configs.iter().zip(states).zip(witnesses.iter()) {
            let mut p = Pending {
                ps: Some(ps),
                masks: None,
                committed: None,
            };
            if mode == "masks" {
                p.masks = Some(c.prepare_commitment(p.ps.take().unwrap()));
            }
            if mode == "static" {
                p.committed = Some(c.commit(p.ps.as_mut().unwrap(), w.clone().into()));
            }
            pending.push(p);
        }
        let offline_ms = t.elapsed().as_secs_f64() * 1000.;
        // No challenge-dependent data is used to prepare the prefix. This nonce and
        // the complete opening claims are constructed only after offline preparation.
        let t = Instant::now();
        let (mut finish_ms, mut eval_ms, mut open_ms) = (0., 0., 0.);
        let mut results = Vec::new();
        for (part, ((c, mut p), w)) in configs
            .iter()
            .zip(pending.drain(..))
            .zip(witnesses.iter())
            .enumerate()
        {
            let fstart = Instant::now();
            if mode == "masks" {
                let (ps, committed) = p.masks.take().unwrap().finish(w.clone().into());
                p.ps = Some(ps);
                p.committed = Some(committed);
            }
            if mode == "full" {
                p.committed = Some(c.commit(p.ps.as_mut().unwrap(), w.clone().into()));
            }
            finish_ms += fstart.elapsed().as_secs_f64() * 1000.;
            let estart = Instant::now();
            let fs = forms(logs[part], nonce, key_split);
            let values = fs.each_ref().map(|f| f.evaluate(&M::default(), w));
            assert_ne!(values[0], values[1]);
            eval_ms += estart.elapsed().as_secs_f64() * 1000.;
            let ostart = Instant::now();
            let mut ps = p.ps.take().unwrap();
            bind_claims(&mut ps, nonce, &fs, &values);
            let refs: [&dyn LinearForm<F>; 2] = [&fs[0], &fs[1]];
            c.prove(&mut ps, p.committed.take().unwrap(), &refs, &values);
            let proof = ps.proof();
            open_ms += ostart.elapsed().as_secs_f64() * 1000.;
            results.push((fs, values, proof));
        }
        let online_ms = t.elapsed().as_secs_f64() * 1000.;
        let mut verify_ms = 0.;
        let mut bytes = 0;
        for (part, (fs, values, proof)) in results.iter().enumerate() {
            if let Some(old) = &previous[part] {
                assert_ne!(old, &proof.narg_string, "proof reused");
                assert_ne!(
                    &old[..32],
                    &proof.narg_string[..32],
                    "joint-mask commitment reused"
                );
            }
            previous[part] = Some(proof.narg_string.clone());
            let t = Instant::now();
            verify(&configs[part], proof, nonce, fs, values).unwrap();
            verify_ms += t.elapsed().as_secs_f64() * 1000.;
            if iteration == 0 {
                assert!(verify(
                    &configs[part],
                    proof,
                    nonce,
                    fs,
                    &[values[0] + F::from(1u64), values[1]]
                )
                .is_err());
                assert!(verify(&configs[part], proof, nonce + 1, fs, values).is_err());
                let mut bad = proof.clone();
                let last = bad.narg_string.len() - 1;
                bad.narg_string[last] ^= 1;
                assert!(verify(&configs[part], &bad, nonce, fs, values).is_err());
            }
            bytes += proof.narg_string.len() + proof.hints.len();
        }
        // Splitting the same 9216-coordinate key must retain the monolithic MLE claim.
        if key_split && logs.len() == 2 {
            let whole = witness(14, true, 0);
            for j in 0..2 {
                let full = MultilinearExtension {
                    point: point(14, j as u32, nonce),
                };
                let p = &full.point;
                let combined = (F::from(1u64) - p[0]) * results[0].1[j]
                    + p[0] * (F::from(1u64) - p[1]) * (F::from(1u64) - p[2]) * results[1].1[j];
                assert_eq!(combined, full.evaluate(&M::default(), &whole));
            }
        }
        if iteration >= 2 {
            offline.push(offline_ms);
            finish.push(finish_ms);
            eval.push(eval_ms);
            opening.push(open_ms);
            online.push(online_ms);
            verifies.push(verify_ms);
            sizes.push(bytes);
        }
    }
    println!("result mode={mode} logs={logs:?} key_split={key_split} security={sec} first={first} iterations={iters} offline_ms={:.4} finish_ms={:.4} evaluate_ms={:.4} open_ms={:.4} online_ms={:.4} verify_ms={:.4} proof_bytes_min={} proof_bytes_max={} all_verified=true negative_claim_nonce_corruption_rejected=true",median(&offline),median(&finish),median(&eval),median(&opening),median(&online),median(&verifies),sizes.iter().min().unwrap(),sizes.iter().max().unwrap());
    println!("samples_offline_ms={offline:?}\nsamples_online_ms={online:?}");
}
fn main() {
    println!(
        "merkle_hash={}",
        if std::env::var_os("PRECOMPUTE_BLAKE3").is_some() {
            "blake3"
        } else {
            "sha256"
        }
    );
    mldsa_field::validate();
    ntt::NTT.insert(Arc::new(mldsa_field::base_engine()) as Arc<dyn ReedSolomon<Field64>>);
    let a: Vec<String> = std::env::args().collect();
    ntt::NTT.insert(Arc::new(mldsa_field::Coefficientwise::new()) as Arc<dyn ReedSolomon<F>>);
    if a[1] == "validate" {
        mldsa_field::validate_encoder();
        return;
    }
    let sec = a[2].parse().unwrap();
    let first = a[3].parse().unwrap();
    let iters = a[4].parse().unwrap();
    if a[1] == "keymono" {
        run("static", &[14], sec, first, iters, true);
    } else if a[1] == "keysplit" {
        run("static", &[13, 11], sec, first, iters, true);
    } else {
        for log in &a[5..] {
            run(&a[1], &[log.parse().unwrap()], sec, first, iters, false);
        }
    }
}
