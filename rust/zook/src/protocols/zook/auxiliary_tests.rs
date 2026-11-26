//! Correctness and rejection tests for the experimental mixed-claim interface.
//! These tests are not a zero-knowledge or composition proof.

use std::panic::{catch_unwind, AssertUnwindSafe};

use ark_ff::{AdditiveGroup, Field};
use ark_std::rand::{rngs::StdRng, SeedableRng};

use super::{CommittedWitness, ProtocolConfig};
use crate::{
    algebra::{
        embedding::{Basefield, Embedding, Identity},
        fields::{Field64, Field64_2},
        linear_form::{Covector, LinearForm},
    },
    buffer::{Buffer, BufferMath, BufferOps},
    protocols::params::{FoldingFactor, Mode, PowBudget, RateSchedule, SecuritySpec, TuningSpec},
    transcript::{
        codecs::Empty, DomainSeparator, Proof, ProverState, VerificationResult, VerifierState,
    },
};

type F = Field64_2;
type Config = ProtocolConfig<Identity<F>>;

fn spec() -> SecuritySpec {
    SecuritySpec::new(40)
        .with_mode(Mode::ZeroKnowledge)
        .with_pow_budget(PowBudget::Forbidden)
}

fn tuning(size: usize) -> TuningSpec {
    TuningSpec {
        vector_size: size,
        starting_log_inv_rate: 2,
        folding_factor: FoldingFactor::Constant(2),
        rate_schedule: RateSchedule::Stepping,
    }
}

fn refs(forms: &[Covector<F>]) -> Vec<&dyn LinearForm<F>> {
    forms
        .iter()
        .map(|form| form as &dyn LinearForm<F>)
        .collect()
}

fn dot(weights: &[F], values: &[F]) -> F {
    weights.iter().zip(values).map(|(&a, &b)| a * b).sum()
}

struct Fixture {
    config: Config,
    proof: Proof,
    witness_forms: Vec<Covector<F>>,
    auxiliary_forms: Vec<Covector<F>>,
}

fn fixture(size: usize, mutate: impl FnOnce(&mut CommittedWitness<Identity<F>>)) -> Fixture {
    fixture_with_mode(size, false, mutate)
}

fn fixture_with_mode(
    size: usize,
    mask_only: bool,
    mutate: impl FnOnce(&mut CommittedWitness<Identity<F>>),
) -> Fixture {
    fixture_with_mask_rate(size, mask_only, 4, mutate)
}

fn fixture_with_mask_rate(
    size: usize,
    mask_only: bool,
    mask_log_inv_rate: u32,
    mutate: impl FnOnce(&mut CommittedWitness<Identity<F>>),
) -> Fixture {
    let config = Config::derive_with_auxiliary_masks_and_mask_rate(
        spec(),
        tuning(size),
        7,
        mask_log_inv_rate,
    )
    .unwrap();
    let mut rng = StdRng::seed_from_u64(571);
    let witness = Buffer::<F>::random(&mut rng, size);
    let original = witness.to_slice().to_vec();
    // Mixed, mask-only, and witness-only claims share one batching challenge.
    let mut witness_forms = vec![
        Covector::new((0..size).map(|i| F::from((i + 1) as u64)).collect()),
        Covector::new(Vec::new()),
        Covector::new(vec![F::ONE; 3]),
    ];
    if mask_only {
        witness_forms = (0..3).map(|_| Covector::new(Vec::new())).collect();
    }
    let auxiliary_forms = vec![
        Covector::new((0..7).map(|i| F::from(i + 2)).collect()),
        Covector::new(vec![F::ONE; 7]),
        Covector::new(vec![F::ZERO; 7]),
    ];
    let ds = DomainSeparator::protocol(&config)
        .session(&"experimental-auxiliary-test")
        .instance(&Empty);
    let mut ps = ProverState::new_std(&ds);
    let mut committed = config.commit(&mut ps, witness);
    assert_eq!(committed.auxiliary_masks().len(), 7);
    mutate(&mut committed);
    let values: Vec<_> = witness_forms
        .iter()
        .zip(&auxiliary_forms)
        .map(|(w, a)| dot(&w.vector, &original) + dot(&a.vector, committed.auxiliary_masks()))
        .collect();
    ps.prover_messages(&values);
    config
        .prove_with_auxiliary_masks(
            &mut ps,
            committed,
            &refs(&witness_forms),
            &refs(&auxiliary_forms),
            &values,
        )
        .unwrap();
    Fixture {
        config,
        proof: ps.proof(),
        witness_forms,
        auxiliary_forms,
    }
}

fn verify(fixture: &Fixture, change_values: impl FnOnce(&mut Vec<F>)) -> VerificationResult<()> {
    let ds = DomainSeparator::protocol(&fixture.config)
        .session(&"experimental-auxiliary-test")
        .instance(&Empty);
    let mut vs = VerifierState::new_std(&ds, &fixture.proof);
    let commitment = fixture.config.receive_commitment(&mut vs)?;
    let mut values = vs.prover_messages_vec(3)?;
    change_values(&mut values);
    let witness = refs(&fixture.witness_forms);
    let claim = fixture.config.verify_with_auxiliary_masks(
        &mut vs,
        commitment,
        &witness,
        &refs(&fixture.auxiliary_forms),
        &values,
    )?;
    claim.verify(&witness)?;
    vs.check_eof()
}

#[test]
fn experimental_auxiliary_mixed_and_mask_only_roundtrip() {
    for size in [8, 4096] {
        let fixture = fixture(size, |_| {});
        assert_eq!(fixture.config.has_rounds(), size == 4096);
        verify(&fixture, |_| {}).unwrap();
        verify(&fixture_with_mode(size, true, |_| {}), |_| {}).unwrap();
    }
}

#[test]
fn experimental_auxiliary_cross_field_roundtrip() {
    let config =
        ProtocolConfig::<Basefield<F>>::derive_with_auxiliary_masks(spec(), tuning(4096), 7)
            .unwrap();
    let mut rng = StdRng::seed_from_u64(912);
    let witness = Buffer::<Field64>::random(&mut rng, 4096);
    let original: Vec<F> = witness
        .to_slice()
        .iter()
        .map(|&value| Basefield::<F>::new().map(value))
        .collect();
    let w = Covector::new(vec![F::ONE; 4096]);
    let a = Covector::new(vec![F::ONE; 7]);
    let ds = DomainSeparator::protocol(&config)
        .session(&"auxiliary-cross-field")
        .instance(&Empty);
    let mut ps = ProverState::new_std(&ds);
    let committed = config.commit(&mut ps, witness);
    let values = [dot(&w.vector, &original) + dot(&a.vector, committed.auxiliary_masks())];
    ps.prover_messages(&values);
    config
        .prove_with_auxiliary_masks(&mut ps, committed, &[&w], &[&a], &values)
        .unwrap();
    let proof = ps.proof();
    let mut vs = VerifierState::new_std(&ds, &proof);
    let commitment = config.receive_commitment(&mut vs).unwrap();
    let values = vs.prover_messages_vec(1).unwrap();
    let claim = config
        .verify_with_auxiliary_masks(&mut vs, commitment, &[&w], &[&a], &values)
        .unwrap();
    claim.verify(&[&w]).unwrap();
    vs.check_eof().unwrap();
}

#[test]
fn experimental_auxiliary_rejects_other_commitment_layout() {
    let config = Config::derive_with_auxiliary_masks(spec(), tuning(8), 7).unwrap();
    let changed = Config::derive_with_auxiliary_masks(spec(), tuning(8), 8).unwrap();
    let ds = DomainSeparator::protocol(&config)
        .session(&"auxiliary-mismatched-layout")
        .instance(&Empty);
    let mut ps = ProverState::new_std(&ds);
    let committed = config.commit(&mut ps, Buffer::from(vec![F::ONE; 8]));
    let w = Covector::new(vec![F::ONE; 8]);
    let a = Covector::new(vec![F::ONE; 8]);
    assert!(changed
        .prove_with_auxiliary_masks(&mut ps, committed, &[&w], &[&a], &[F::ONE])
        .is_err());
    let proof = ps.proof();
    let mut vs = VerifierState::new_std(&ds, &proof);
    let _ = config.receive_commitment(&mut vs).unwrap();
    vs.check_eof().unwrap();
}

#[test]
fn experimental_auxiliary_rejects_changed_values_and_forms() {
    let mut fixture = fixture(8, |_| {});
    for index in 0..3 {
        assert!(verify(&fixture, |values| values[index] += F::ONE).is_err());
    }
    fixture.witness_forms[0].vector[0] += F::ONE;
    assert!(verify(&fixture, |_| {}).is_err());
    fixture.witness_forms[0].vector[0] -= F::ONE;
    fixture.auxiliary_forms[0].vector[0] += F::ONE;
    assert!(verify(&fixture, |_| {}).is_err());
    fixture.auxiliary_forms[0].vector[0] -= F::ONE;
    verify(&fixture, |_| {}).unwrap();
}

#[test]
fn experimental_auxiliary_rejects_mutated_precommitted_coefficients() {
    let fixture = fixture(8, |committed| {
        let joint = committed.joint_masks.as_mut().unwrap();
        let mut coefficients = joint.coefficients.to_slice().to_vec();
        coefficients[joint.auxiliary_range.as_ref().unwrap().start] += F::ONE;
        joint.coefficients = Buffer::from(coefficients);
    });
    assert!(verify(&fixture, |_| {}).is_err());
}

#[test]
fn experimental_auxiliary_rejects_bad_encoding_and_requires_eof() {
    let mut fixture = fixture(8, |_| {});
    for stream in 0..2 {
        let bytes = if stream == 0 {
            &fixture.proof.narg_string
        } else {
            &fixture.proof.hints
        };
        let original = bytes.clone();
        for mutation in 0..3 {
            let bytes = if stream == 0 {
                &mut fixture.proof.narg_string
            } else {
                &mut fixture.proof.hints
            };
            *bytes = original.clone();
            match mutation {
                0 => bytes[0] ^= 1,
                1 => {
                    bytes.pop();
                }
                _ => bytes.push(0),
            }
            assert!(
                verify(&fixture, |_| {}).is_err(),
                "stream {stream}, mutation {mutation}"
            );
        }
        let bytes = if stream == 0 {
            &mut fixture.proof.narg_string
        } else {
            &mut fixture.proof.hints
        };
        *bytes = original;
    }
    verify(&fixture, |_| {}).unwrap();
}

#[test]
fn experimental_auxiliary_rejects_malformed_shapes_without_transcript_changes() {
    let config = Config::derive_with_auxiliary_masks(spec(), tuning(8), 7).unwrap();
    let ds = DomainSeparator::protocol(&config)
        .session(&"auxiliary-shapes")
        .instance(&Empty);
    let good_w = Covector::new(vec![F::ONE; 8]);
    let long_w = Covector::new(vec![F::ONE; 9]);
    let good_a = Covector::new(vec![F::ONE; 7]);
    let short_a = Covector::new(vec![F::ONE; 6]);
    let long_a = Covector::new(vec![F::ONE; 8]);
    for (w, a, values) in [
        (vec![&good_w], vec![&short_a], vec![F::ONE]),
        (vec![&good_w], vec![&long_a], vec![F::ONE]),
        (vec![&long_w], vec![&good_a], vec![F::ONE]),
        (vec![&good_w], vec![], vec![F::ONE]),
        (vec![&good_w], vec![&good_a], vec![]),
        (vec![], vec![], vec![]),
    ] {
        let mut ps = ProverState::new_std(&ds);
        let committed = config.commit(&mut ps, Buffer::from(vec![F::ONE; 8]));
        let w: Vec<&dyn LinearForm<F>> = w.into_iter().map(|v| v as _).collect();
        let a: Vec<&dyn LinearForm<F>> = a.into_iter().map(|v| v as _).collect();
        assert!(config
            .prove_with_auxiliary_masks(&mut ps, committed, &w, &a, &values)
            .is_err());
        let prefix = ps.proof();
        let mut vs = VerifierState::new_std(&ds, &prefix);
        let received = config.receive_commitment(&mut vs).unwrap();
        assert!(config
            .verify_with_auxiliary_masks(&mut vs, received, &w, &a, &values)
            .is_err());
        vs.check_eof().unwrap();
    }
}

#[test]
fn experimental_auxiliary_layout_validation_and_default_format() {
    assert!(Config::derive_with_auxiliary_masks(spec(), tuning(8), 0).is_err());
    assert!(Config::derive_with_auxiliary_masks(spec(), tuning(8), usize::MAX).is_err());
    assert!(
        Config::derive_with_auxiliary_masks(spec().with_mode(Mode::Standard), tuning(8), 7)
            .is_err()
    );
    let ordinary = Config::derive(spec(), tuning(8)).unwrap();
    assert!(ordinary.joint_masks().unwrap().auxiliary_masks().is_none());
    let serialized = serde_json::to_value(&ordinary).unwrap();
    assert!(serialized["joint_masks"].get("auxiliary_masks").is_none());
    let roundtrip: Config = serde_json::from_value(serialized).unwrap();
    assert_eq!(ordinary, roundtrip);
    let config = Config::derive_with_auxiliary_masks(spec(), tuning(8), 7).unwrap();
    let layout = config.joint_masks().unwrap();
    let range = layout.auxiliary_masks().unwrap();
    assert_eq!(range.len(), 7);
    assert_eq!(range.start, layout.witness_masks().last().unwrap().end);
    assert_eq!(range.end, layout.blinder().start);
    assert_eq!(
        layout.blinder().len(),
        layout.commit().in_domain_samples() + 1
    );
    assert_eq!(layout.commit().num_vectors(), 2);
    let serialized = serde_json::to_value(&config).unwrap();
    let roundtrip: Config = serde_json::from_value(serialized.clone()).unwrap();
    assert_eq!(config, roundtrip);
    for invalid in [
        serde_json::json!({"start":0,"end":7}),
        serde_json::json!({"start":range.start,"end":range.start}),
        serde_json::Value::Null,
    ] {
        let mut altered = serialized.clone();
        altered["joint_masks"]["auxiliary_masks"] = invalid;
        let altered: Config = serde_json::from_value(altered).unwrap();
        assert!(altered.validate().is_err());
    }
}

#[test]
fn experimental_auxiliary_mask_rate_default_and_bounds() {
    for size in [8, 4096] {
        let default = Config::derive_with_auxiliary_masks(spec(), tuning(size), 7).unwrap();
        let explicit =
            Config::derive_with_auxiliary_masks_and_mask_rate(spec(), tuning(size), 7, 4).unwrap();
        assert_eq!(default, explicit);
        assert_eq!(
            serde_json::to_value(&default).unwrap(),
            serde_json::to_value(&explicit).unwrap()
        );
        let lower_rate =
            Config::derive_with_auxiliary_masks_and_mask_rate(spec(), tuning(size), 7, 5).unwrap();
        lower_rate.validate().unwrap();
        assert_eq!(default.first_round(), lower_rate.first_round());
        assert_eq!(default.tail_rounds(), lower_rate.tail_rounds());
        assert_eq!(default.basecase(), lower_rate.basecase());
        let before = default.joint_masks().unwrap();
        let after = lower_rate.joint_masks().unwrap();
        assert_eq!(before.sumcheck_masks(), after.sumcheck_masks());
        assert_eq!(before.witness_masks(), after.witness_masks());
        assert_eq!(before.auxiliary_masks(), after.auxiliary_masks());
        assert_ne!(before.commit(), after.commit());
        assert!(after.commit().rate() <= 1.0 / 32.0);
        assert!(after.commit().vector_size() < before.commit().vector_size());
        assert_eq!(after.blinder().start, after.auxiliary_masks().unwrap().end);
        assert_eq!(
            after.blinder().len(),
            after.commit().in_domain_samples() + 1
        );
        assert_eq!(after.basefield_blinder().start, after.blinder().end);
        assert!(after.basefield_blinder().end <= after.commit().vector_size());
        let serialized = serde_json::to_value(&lower_rate).unwrap();
        let decoded: Config = serde_json::from_value(serialized).unwrap();
        decoded.validate().unwrap();
        assert_eq!(decoded, lower_rate);
    }
}

#[test]
fn experimental_auxiliary_mask_rate_five_roundtrip_and_rejections() {
    for size in [8, 4096] {
        let mut fixture = fixture_with_mask_rate(size, false, 5, |_| {});
        verify(&fixture, |_| {}).unwrap();
        assert!(verify(&fixture, |values| values[0] += F::ONE).is_err());
        fixture.config = Config::derive_with_auxiliary_masks(spec(), tuning(size), 7).unwrap();
        // Different rates change transcript message counts. Debug mode checks
        // the recorded interaction pattern with assertions; the serialized
        // release verifier must return an ordinary verification error.
        let changed_rate = catch_unwind(AssertUnwindSafe(|| verify(&fixture, |_| {})));
        assert!(!matches!(&changed_rate, Ok(Ok(()))));
        if !cfg!(debug_assertions) {
            assert!(matches!(changed_rate, Ok(Err(_))));
        }
        verify(&fixture_with_mask_rate(size, true, 5, |_| {}), |_| {}).unwrap();
    }
    for invalid in [0, 1, 2, 3, 6, u32::MAX] {
        assert!(
            Config::derive_with_auxiliary_masks_and_mask_rate(spec(), tuning(8), 7, invalid)
                .is_err()
        );
    }
    assert!(Config::derive_with_auxiliary_masks_and_mask_rate(spec(), tuning(8), 0, 5).is_err());
    assert!(Config::derive_with_auxiliary_masks_and_mask_rate(
        spec().with_mode(Mode::Standard),
        tuning(8),
        7,
        5
    )
    .is_err());
}
