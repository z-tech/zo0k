//! Real Fiat–Shamir tests for the native masking reduction. These check its
//! algebraic obligations, not a standalone proof of zero knowledge.
use flock_core::{
    challenger::{Challenger, FsChallenger},
    field::F128 as F,
    lincheck::{self, LincheckCircuit, QuirkyPoint, ZCaptureMode, zk_mask as mask},
    pcs::{
        pack::pack_witness,
        ring_switch::{inner_product, tensor_algebra_transpose},
    },
};

struct IdentityCircuit {
    k: usize,
    pin: bool,
}
impl LincheckCircuit for IdentityCircuit {
    fn n_cols(&self) -> usize {
        self.k
    }
    fn fold_alpha_batched(&self, alpha: F, eq: &[F]) -> Vec<F> {
        eq.iter().map(|&x| (alpha + F::ONE) * x).collect()
    }
    fn const_pin_col(&self) -> Option<usize> {
        self.pin.then_some(0)
    }
}
fn values(n: usize, domain: &[u8]) -> Vec<F> {
    FsChallenger::new(domain).sample_f128_vec(n)
}

#[test]
fn masked_native_lincheck_real_fiat_shamir() {
    // Includes zero rounds, no LCH skip, constant-wire pin, and ordinary skip.
    for &(m, k_log, k_skip) in &[(10, 4, 0), (10, 4, 2), (10, 4, 4), (14, 7, 6)] {
        for pin in [false, true] {
            let circuit = IdentityCircuit { k: 1 << k_log, pin };
            let z: Vec<bool> = (0..1 << m)
                .map(|i| (pin && i % circuit.k == 0) || i % 5 == 2)
                .collect();
            let point = QuirkyPoint {
                z_skip: F::new(771, 29),
                x_inner_rest: values(k_log - k_skip, b"inner"),
                x_outer: values(m - k_log, b"outer"),
            };
            let inner = lincheck::build_quirky_eq_table(point.z_skip, &point.x_inner_rest, k_skip);
            let outer = lincheck::build_eq_table(&point.x_outer);
            let mut v = F::ZERO;
            for (i, &bit) in z.iter().enumerate() {
                if bit {
                    v += inner[i % circuit.k] * outer[i / circuit.k];
                }
            }
            let coefficients = values(2 * (k_log - k_skip) + (1 << k_skip), b"masks");
            let pads = [F::new(317, 44), F::new(81, 153)];
            let masks = mask::Mask::from_coefficients(k_log, k_skip, &coefficients).unwrap();
            let mut cp = FsChallenger::new(b"protocol");
            let (proof, private) = mask::prove(
                &lincheck::pack_z_lincheck(&z, m, k_log),
                m,
                k_log,
                k_skip,
                circuit.k,
                &circuit,
                &point,
                &masks,
                pads,
                ZCaptureMode::PreSumcheck,
                &mut cp,
            )
            .unwrap();
            let mut cv = FsChallenger::new(b"protocol");
            let reduction = mask::reduce(
                m,
                k_log,
                k_skip,
                &circuit,
                &point,
                v + pads[0],
                v + pads[1],
                &proof,
                &mut cv,
            )
            .unwrap();
            assert_eq!(reduction.terminal_residual(&masks, pads), F::ZERO);
            assert_eq!(
                inner_product(&reduction.output_kernel, &coefficients),
                reduction.claim.w + private.raw.w
            );
            let next = cp.sample_f128();
            assert_eq!(next, cv.sample_f128());
            if k_log >= 7 {
                let mut block_cp = FsChallenger::new(b"protocol");
                let (block_proof, block_private) = mask::prove_block_major(
                    &pack_witness(&z, m),
                    None,
                    m,
                    k_log,
                    k_skip,
                    circuit.k,
                    &circuit,
                    &point,
                    &masks,
                    pads,
                    ZCaptureMode::PreSumcheck,
                    &mut block_cp,
                )
                .unwrap();
                assert_eq!(proof, block_proof);
                assert_eq!(private.raw, block_private.raw);
                assert_eq!(private.captured, block_private.captured);
                assert_eq!(block_cp.sample_f128(), next);
            }
            let mut bad = proof.clone();
            bad.z_partial[0] += F::ONE;
            let bad = mask::reduce(
                m,
                k_log,
                k_skip,
                &circuit,
                &point,
                v + pads[0],
                v + pads[1],
                &bad,
                &mut FsChallenger::new(b"protocol"),
            )
            .unwrap();
            assert_ne!(bad.terminal_residual(&masks, pads), F::ZERO);
            if !proof.rounds.is_empty() {
                let mut bad = proof.clone();
                bad.rounds[0].0 += F::ONE;
                let bad = mask::reduce(
                    m,
                    k_log,
                    k_skip,
                    &circuit,
                    &point,
                    v + pads[0],
                    v + pads[1],
                    &bad,
                    &mut FsChallenger::new(b"protocol"),
                )
                .unwrap();
                assert_ne!(bad.terminal_residual(&masks, pads), F::ZERO);
            }
        }
    }
}

#[test]
fn tensor_pad_linear_forms_match_both_native_orientations() {
    let pad = mask::TensorPad::from_rows(values(128, b"pad").try_into().unwrap());
    let bits = pad.bits();
    assert_eq!(bits.len(), 16384);
    assert!(bits.iter().all(|&b| b * (b + F::ONE) == F::ZERO));
    let weights = values(128, b"weights");
    assert_eq!(
        inner_product(&mask::tensor_row_coefficients(&weights).unwrap(), &bits),
        inner_product(&weights, pad.rows())
    );
    assert_eq!(
        inner_product(
            &mask::tensor_transpose_coefficients(&weights).unwrap(),
            &bits
        ),
        inner_product(&weights, &pad.transposed())
    );
    let tensor = values(128, b"private-tensor");
    let masked = pad.mask(&tensor).unwrap();
    assert_eq!(
        inner_product(&weights, &tensor_algebra_transpose(&masked)),
        inner_product(&weights, &tensor_algebra_transpose(&tensor))
            + inner_product(
                &mask::tensor_transpose_coefficients(&weights).unwrap(),
                &bits
            )
    );
}

#[test]
fn malformed_shapes_fail_without_dimension_panics() {
    let circuit = IdentityCircuit { k: 16, pin: false };
    let point = QuirkyPoint {
        z_skip: F::ZERO,
        x_inner_rest: vec![],
        x_outer: vec![],
    };
    let proof = lincheck::LincheckProof {
        rounds: vec![],
        z_partial: vec![],
    };
    for (m, k, s) in [
        (1, 4, 2),
        (10, 4, 9),
        (usize::MAX, 4, 2),
        (10, usize::MAX, 2),
    ] {
        assert!(
            mask::reduce(
                m,
                k,
                s,
                &circuit,
                &point,
                F::ZERO,
                F::ZERO,
                &proof,
                &mut FsChallenger::new(b"shape")
            )
            .is_err()
        );
    }
}
