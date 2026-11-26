//! Single-thread ZOOK calibration. See BACKEND_PROFILE.md for scope and reproduction.
mod mldsa_field;
use mldsa_field::{Q as Field64, Q8 as F};
use std::{sync::Arc, time::Instant};
use whir::{
    algebra::{
        embedding::Basefield,
        linear_form::{Evaluate, LinearForm, MultilinearExtension},
        ntt::{self, ReedSolomon},
    },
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
fn run(log: u32, sec: u32, rate: u32, first: usize, rest: usize, iters: usize, encoder: &str) {
    let config_result = ProtocolConfig::<Basefield<F>>::derive(
        SecuritySpec {
            mode: Mode::ZeroKnowledge,
            decoding_regime: DecodingRegime::Johnson,
            target_security_bits: sec,
            pow_budget: PowBudget::Forbidden,
            hash_id: hash::SHA2,
        },
        TuningSpec {
            vector_size: 1usize << log,
            starting_log_inv_rate: rate,
            folding_factor: FoldingFactor::ConstantFromSecondRound {
                initial: first,
                rest,
            },
            rate_schedule: RateSchedule::Stepping,
        },
    )
    ;
    let config=match config_result { Ok(c)=>c, Err(e)=>{println!("unsupported log={log} sec={sec} first={first} reason={e:?}");return;} };
    config.validate().unwrap();
    let joint = config.joint_masks().unwrap();
    println!("config encoder={encoder} log={log} security={sec} rate_log={rate} first={first} rest={rest} analytic_bits={} rounds={} padded={} joint_values={} joint_codeword={} joint_queries={} mask_ranges={:?}",config.analytic_bits(),config.num_rounds(),config.padded_vector_size(),joint.commit().vector_size(),joint.commit().codeword_length(),joint.commit().in_domain_samples(),joint.witness_masks().iter().map(|r|r.len()).collect::<Vec<_>>());
    let witness: Vec<Field64> = (0..1usize << log)
        .map(|i| Field64::from((i as u64).wrapping_mul(2654435761) % 8380417))
        .collect();
    let forms: [MultilinearExtension<F>; 2] = std::array::from_fn(|j| MultilinearExtension {
        point: (0..log)
            .map(|i| {
                mldsa_field::sample((2 + 3 * i + 17 * j as u32) as u64)
            })
            .collect(),
    });
    let frefs: [&dyn LinearForm<F>; 2] = [&forms[0], &forms[1]];
    let evals = forms
        .each_ref()
        .map(|f| f.evaluate(&Basefield::<F>::default(), &witness));
    assert_ne!(evals[0], evals[1]);
    let (mut commits, mut opens, mut totals, mut verifies, mut sizes) =
        (vec![], vec![], vec![], vec![], vec![]);
    let mut previous_proof = None;
    for i in 0..iters + 2 {
        // Fixed statement/domain; fresh ProverState obtains fresh OS randomness every proof.
        let ds = DomainSeparator::protocol(&config)
            .session(&"ml-dsa-backend-profile-independent-claims-v1")
            .instance(&Empty);
        let mut ps = ProverState::new(
            &ds,
            spongefish::instantiations::Hash::<sha2::Sha256>::default(),
        );
        let buffer = witness.clone().into();
        let start = Instant::now();
        let committed = config.commit(&mut ps, buffer);
        let commit_ms = start.elapsed().as_secs_f64() * 1000.;
        let open_start = Instant::now();
        config.prove(&mut ps, committed, &frefs, &evals);
        let proof = ps.proof();
        let open_ms = open_start.elapsed().as_secs_f64() * 1000.;
        let total_ms = start.elapsed().as_secs_f64() * 1000.;
        if let Some(previous) = &previous_proof {
            assert_ne!(
                &proof.narg_string, previous,
                "proof randomization was reused"
            );
        }
        previous_proof = Some(proof.narg_string.clone());
        let mut vs = VerifierState::new(
            &ds,
            &proof,
            spongefish::instantiations::Hash::<sha2::Sha256>::default(),
        );
        let t = Instant::now();
        let commitment = config.receive_commitment(&mut vs).unwrap();
        config
            .verify(&mut vs, commitment, &frefs, &evals)
            .unwrap()
            .verify(&frefs)
            .unwrap();
        vs.check_eof().unwrap();
        let verify_ms = t.elapsed().as_secs_f64() * 1000.;
        if i == 0 {
            let wrong = [evals[0] + F::from(1u64), evals[1]];
            let mut rejected = VerifierState::new(
                &ds,
                &proof,
                spongefish::instantiations::Hash::<sha2::Sha256>::default(),
            );
            let commitment = config.receive_commitment(&mut rejected).unwrap();
            let accepted = config
                .verify(&mut rejected, commitment, &frefs, &wrong)
                .and_then(|claim| claim.verify(&frefs))
                .is_ok();
            assert!(!accepted, "modified opening claim was accepted");
        }
        if i >= 2 {
            commits.push(commit_ms);
            opens.push(open_ms);
            totals.push(total_ms);
            verifies.push(verify_ms);
            sizes.push(proof.narg_string.len() + proof.hints.len());
        }
    }
    println!("result encoder={encoder} log={log} security={sec} rate_log={rate} first={first} rest={rest} iterations={iters} commit_ms={:.4} open_ms={:.4} total_ms={:.4} verify_ms={:.4} proof_bytes_min={} proof_bytes_max={} all_verified=true",median(&commits),median(&opens),median(&totals),median(&verifies),sizes.iter().min().unwrap(),sizes.iter().max().unwrap());
    println!("samples_total_ms={totals:?}");
}
fn main() {
    let a: Vec<String> = std::env::args().collect();
    mldsa_field::validate();
    ntt::NTT.insert(Arc::new(mldsa_field::base_engine()) as Arc<dyn ReedSolomon<Field64>>);
    if std::env::var_os("NATIVE_STOCK").is_some() {
        ntt::NTT.insert(Arc::new(mldsa_field::extension_engine()) as Arc<dyn ReedSolomon<F>>);
    } else {
        ntt::NTT.insert(Arc::new(mldsa_field::Coefficientwise::new()) as Arc<dyn ReedSolomon<F>>);
    }
    if a[1] == "validate" { mldsa_field::validate_encoder(); return; }
    for log in &a[6..] {
        run(log.parse().unwrap(), a[1].parse().unwrap(), a[2].parse().unwrap(),
            a[3].parse().unwrap(), a[4].parse().unwrap(), a[5].parse().unwrap(), "native-q8");
    }
}
