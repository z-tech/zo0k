//! Executable compatibility probes, NOT a circuit proof or performance claim.
use ark_ff::{AdditiveGroup, Field};
use ark_std::{UniformRand, rand::{SeedableRng, rngs::StdRng}};
use whir::{
    algebra::{embedding::{Basefield, Identity}, fields::{P256, P256Ext},
        linear_form::{Covector, Evaluate, LinearForm}},
    hash,
    protocols::params::{DecodingRegime, FoldingFactor, Mode, PowBudget,
        ProtocolConfig, RateSchedule, SecuritySpec, TuningSpec},
    transcript::{codecs::Empty, DomainSeparator, ProverState, VerifierState, VerifierMessage},
};
type F = P256Ext;
type Sponge = spongefish::instantiations::Hash<sha2::Sha256>;

fn settings() -> (SecuritySpec, TuningSpec) {
    (SecuritySpec { mode: Mode::ZeroKnowledge, decoding_regime: DecodingRegime::Johnson,
        target_security_bits: 128, pow_budget: PowBudget::Forbidden, hash_id: hash::SHA2 },
     TuningSpec { vector_size: 2048, starting_log_inv_rate: 2,
        folding_factor: FoldingFactor::Constant(4),
        rate_schedule: RateSchedule::Capped { max_log_inv_rate: 2 } })
}

#[test]
fn native_p256_configuration_reports_unsupported_ntt() {
    let (s,t) = settings();
    let result = ProtocolConfig::<Basefield<F>>::derive(s,t);
    let error = result.expect_err("Native P256 unexpectedly works: reassess feasibility");
    println!("native P256 configuration: {error:?}");
}

// A relation-specific verifier can construct its linear forms after commitment.
// This exercises that ordering, rather than fixed duplicate MLE openings.
fn adaptive_linear_opening(nonbase: bool) {
    let (s,t) = settings();
    let config = ProtocolConfig::<Identity<F>>::derive(s,t).unwrap();
    let n = config.tuning().vector_size;
    let mut witness = vec![F::from(7u64); n];
    if nonbase {
        witness[0] = F::new(P256::from(0u64), P256::from(1u64));
        assert_eq!(witness[0] * witness[0] + F::ONE, F::ZERO);
        assert_ne!(witness[0].c1, P256::from(0u64));
    }
    let label = if nonbase { "nonbase-witness-probe" } else { "adaptive-linear-probe" };
    let ds = DomainSeparator::protocol(&config).session(&label).instance(&Empty);
    let mut ps = ProverState::new(&ds, Sponge::default());
    let committed = config.commit(&mut ps, witness.clone().into());
    let challenge: F = ps.verifier_message();
    let make_form = |r: F| {
        let mut weights = vec![F::ZERO; n];
        weights[0] = F::ONE; weights[3] = r; weights[17] = r*r;
        Covector::new(weights)
    };
    let form = make_form(challenge);
    let evaluation = form.evaluate(&Identity::<F>::default(), &witness);
    ps.prover_message(&evaluation);
    let forms: [&dyn LinearForm<F>; 1] = [&form];
    config.prove(&mut ps, committed, &forms, &[evaluation]);
    let proof = ps.proof();
    let verify = |proof: &whir::transcript::Proof, alter_claim: bool, alter_form: bool| {
        let mut vs = VerifierState::new(&ds, proof, Sponge::default());
        let committed = config.receive_commitment(&mut vs)?;
        let r: F = vs.verifier_message();
        let mut value: F = vs.prover_message()?;
        if alter_claim { value += F::ONE; }
        let form = make_form(if alter_form { r + F::ONE } else { r });
        let forms: [&dyn LinearForm<F>; 1] = [&form];
        config.verify(&mut vs, committed, &forms, &[value])?.verify(&forms)?;
        vs.check_eof()
    };
    assert!(verify(&proof, false, false).is_ok());
    assert!(verify(&proof, true, false).is_err());
    assert!(verify(&proof, false, true).is_err());
    let mut bad = proof.clone(); bad.narg_string.push(0);
    assert!(verify(&bad, false, false).is_err());
    let mut bad = proof.clone(); bad.narg_string.pop();
    assert!(verify(&bad, false, false).is_err());
    let mut bad = proof.clone(); bad.narg_string[0] ^= 1;
    assert!(verify(&bad, false, false).is_err());
    println!("nonbase={nonbase}: adaptive covector verified; wrong claim/form, truncation, appended and corrupted data rejected; bytes={}", proof.narg_string.len()+proof.hints.len());
}

#[test]
fn adaptive_covector_with_basefield_witness() { adaptive_linear_opening(false); }

#[test]
fn identity_embedding_does_not_enforce_basefield_membership() { adaptive_linear_opening(true); }

// Candidate adapter: reserve a fresh base-field mask as coefficient zero,
// commit first, then sample r in the BASE field and open the polynomial at r.
// Require the result to lie in the base field. This tests the imaginary-part
// polynomial while the fresh constant coefficient hides the honest evaluation.
// These are integration probes, not a proof of composed zero knowledge.
#[test]
fn blinded_basefield_membership_adapter() {
    let (s,t)=settings();
    let config=ProtocolConfig::<Identity<F>>::derive(s,t).unwrap();
    let n=config.tuning().vector_size;
    for nonbase in [false,true] {
        let mut rng=StdRng::from_entropy();
        let mut witness=vec![F::from(7u64);n];
        witness[0]=F::new(P256::rand(&mut rng),P256::ZERO);
        if nonbase { witness[1]=F::new(P256::ZERO,P256::ONE); }
        let ds=DomainSeparator::protocol(&config).session(&"blinded-membership-v1").instance(&Empty);
        let mut ps=ProverState::new(&ds,Sponge::default());
        let committed=config.commit(&mut ps,witness.clone().into());
        let r: P256=ps.verifier_message();
        let make_form=|r:P256| {
            let mut power=F::ONE;
            let r=F::new(r,P256::ZERO);
            Covector::new((0..n).map(|_| {let result=power;power*=r;result}).collect())
        };
        let form=make_form(r);
        let value=form.evaluate(&Identity::<F>::default(),&witness);
        ps.prover_message(&value);
        config.prove(&mut ps,committed,&[&form],&[value]);
        let proof=ps.proof();
        let mut vs=VerifierState::new(&ds,&proof,Sponge::default());
        let committed=config.receive_commitment(&mut vs).unwrap();
        let r:P256=vs.verifier_message();
        let value:F=vs.prover_message().unwrap();
        let form=make_form(r);
        config.verify(&mut vs,committed,&[&form],&[value]).unwrap().verify(&[&form]).unwrap();
        vs.check_eof().unwrap();
        let membership_ok=value.c1==P256::ZERO;
        // For the malicious vector the imaginary part is exactly r. Account
        // for the protocol's legitimate 1/p soundness error instead of flaking.
        assert_eq!(membership_ok,!nonbase || r==P256::ZERO);
        println!("blinded membership nonbase={nonbase}: PCS verified, membership accepted={membership_ok}");
    }
}

// Candidate three-product adapter for the masked Longfellow residual.
// Commit a,b,c and fresh r,s=r*b before t. Open z=r+t*a and
// s+t*c-z*b=0. Two accepting challenges force c=a*b. Only the
// masked z is disclosed. Full transcript/privacy composition remains separate.
#[test]
fn three_product_adapter() {
    let (s,t)=settings();
    let config=ProtocolConfig::<Identity<F>>::derive(s,t).unwrap();
    let n=config.tuning().vector_size;
    for invalid in [false,true] {
        let mut rng=StdRng::from_entropy();
        let mut witness=vec![F::ZERO;n];
        for j in 0..3 {
            let k=5*j;
            witness[k]=F::from((j+2) as u64);
            witness[k+1]=F::from((j+9) as u64);
            witness[k+2]=witness[k]*witness[k+1];
            witness[k+3]=F::new(P256::rand(&mut rng),P256::ZERO);
            witness[k+4]=witness[k+3]*witness[k+1];
        }
        if invalid { witness[2]+=F::ONE; }
        let ds=DomainSeparator::protocol(&config).session(&"three-products-v1").instance(&Empty);
        let mut ps=ProverState::new(&ds,Sponge::default());
        let committed=config.commit(&mut ps,witness.clone().into());
        let challenge:P256=ps.verifier_message();
        let challenge=F::new(challenge,P256::ZERO);
        let forms_for=|t:F,z:&[F]| {
            let mut forms=Vec::new();
            for j in 0..3 {
                let k=5*j;
                let mut first=vec![F::ZERO;n];first[k+3]=F::ONE;first[k]=t;
                let mut second=vec![F::ZERO;n];second[k+4]=F::ONE;second[k+2]=t;second[k+1]=-z[j];
                forms.push(Covector::new(first));forms.push(Covector::new(second));
            }
            forms
        };
        let z:Vec<F>=(0..3).map(|j|witness[5*j+3]+challenge*witness[5*j]).collect();
        for value in &z {ps.prover_message(value);}
        let forms=forms_for(challenge,&z);
        let values:Vec<F>=forms.iter().map(|f|f.evaluate(&Identity::<F>::default(),&witness)).collect();
        // Publish actual residuals even for the bad witness. A bare PCS is
        // allowed to accept them; the multiplication wrapper must require zero.
        for j in 0..3 {ps.prover_message(&values[2*j+1]);}
        let refs:Vec<&dyn LinearForm<F>>=forms.iter().map(|f|f as &dyn LinearForm<F>).collect();
        config.prove(&mut ps,committed,&refs,&values);
        let proof=ps.proof();
        let mut vs=VerifierState::new(&ds,&proof,Sponge::default());
        let committed=config.receive_commitment(&mut vs).unwrap();
        let t:P256=vs.verifier_message();let t=F::new(t,P256::ZERO);
        let z:Vec<F>=(0..3).map(|_|vs.prover_message().unwrap()).collect();
        let residuals:Vec<F>=(0..3).map(|_|vs.prover_message().unwrap()).collect();
        let values:Vec<F>=(0..3).flat_map(|j|[z[j],residuals[j]]).collect();
        let forms=forms_for(t,&z);
        let refs:Vec<&dyn LinearForm<F>>=forms.iter().map(|f|f as &dyn LinearForm<F>).collect();
        config.verify(&mut vs,committed,&refs,&values).unwrap().verify(&refs).unwrap();
        vs.check_eof().unwrap();
        let accepted=residuals.iter().all(|x|*x==F::ZERO);
        assert_eq!(accepted,!invalid || t==F::ZERO);
        println!("three products invalid={invalid}: PCS verified, product checks accepted={accepted}");
    }
}
