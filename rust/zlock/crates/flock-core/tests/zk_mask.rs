mod tests {
    use flock_core::challenger::{Challenger, FsChallenger};
    use flock_core::field::F128 as F;
    use flock_core::zerocheck::zk_mask::*;
    use flock_core::zerocheck::PaddingSpec;
    fn f(i: u64) -> F {
        F::new(i.wrapping_mul(0x9e3779b97f4a7c15), i ^ 0x12345678)
    }
    #[test]
    fn native_packed_kernels_masked_transcript_and_terminal_identity() {
        for (m, padded) in [(13, false), (14, false), (17, true)] {
            let n = 1usize << m;
            let padding = if padded {
                PaddingSpec {
                    k_log: 13,
                    useful_bits_per_block: 1 << 12,
                }
            } else {
                PaddingSpec::dense(m)
            };
            let active = |i: usize| {
                !padded || (i % ((1 << padding.k_log) / 8)) < padding.useful_bits_per_block / 8
            };
            let a: Vec<_> = (0..n / 8)
                .map(|i| if active(i) { (i * 19 + 71) as u8 } else { 0 })
                .collect();
            let b: Vec<_> = (0..n / 8)
                .map(|i| if active(i) { (i * 113 + 9) as u8 } else { 0 })
                .collect();
            let c: Vec<_> = a.iter().zip(&b).map(|(&a, &b)| a & b).collect();
            let mask = Mask::from_coefficients(
                m,
                &(0..(128 + 2 * (m - 6) + 2))
                    .map(|i| f(i as u64 + 1))
                    .collect::<Vec<_>>(),
            )
            .unwrap();
            let mut pc = FsChallenger::new(b"zk-mask-test");
            let mut vc = FsChallenger::new(b"zk-mask-test");
            let (p, private) = prove(&a, &b, &c, m, &padding, &mask, &mut pc).unwrap();
            assert!(private.captured_c.is_none());
            let mut capture_challenger = FsChallenger::new(b"zk-mask-test");
            let (capture_proof, capture_private) =
                prove_capture(&a, &b, &c, m, &padding, &mask, &mut capture_challenger).unwrap();
            assert_eq!(capture_proof, p);
            assert_eq!(capture_private.raw, private.raw);
            assert_eq!(capture_private.terminal_mask, private.terminal_mask);
            let c_packed: Vec<_> = c
                .chunks_exact(16)
                .map(|chunk| {
                    F::new(
                        u64::from_le_bytes(chunk[..8].try_into().unwrap()),
                        u64::from_le_bytes(chunk[8..].try_into().unwrap()),
                    )
                })
                .collect();
            let suffix = flock_core::lincheck::build_eq_table(&private.raw.r_rest[1..]);
            let expected = flock_core::pcs::ring_switch::fold_1b_rows_naive(&c_packed, &suffix);
            assert_eq!(capture_private.captured_c.unwrap().s_hat_v_c, expected);
            let claim = reduce(m, &p, &mut vc).unwrap();
            assert_eq!(claim.terminal_residual(&mask), F::ZERO);
            assert_eq!(claim.masked_a, private.raw.a_eval + mask.terminal[0]);
            assert_eq!(claim.masked_b, private.raw.b_eval + mask.terminal[1]);
            assert_eq!(claim.masked_c, private.raw.c_eval + mask.c_at(claim.z));
            let next = pc.sample_f128();
            assert_eq!(next, vc.sample_f128());
            assert_eq!(next, capture_challenger.sample_f128());
            let dot = |a: &[F], b: &[F]| a.iter().zip(b).fold(F::ZERO, |s, (&x, &y)| s + x * y);
            let mut cells = mask.coefficients();
            assert_eq!(cells.len(), Mask::coefficient_count(m).unwrap());
            assert_eq!(
                dot(&claim.final_mask_kernel(), &cells),
                private.terminal_mask
            );
            assert_eq!(dot(&claim.c_mask_kernel(), &cells), mask.c_at(claim.z));
            cells.push(mask.terminal[0] * mask.terminal[1]);
            assert_eq!(
                dot(&claim.terminal_linear_kernel(), &cells),
                claim.terminal_target()
            );
            let mut altered = mask.clone();
            altered.terminal[0] += F::ONE;
            assert_ne!(claim.terminal_residual(&altered), F::ZERO);
            let mut invalid = p.clone();
            invalid.final_a_eval += F::ONE;
            let mut bad_challenger = FsChallenger::new(b"zk-mask-test");
            let invalid_claim = reduce(m, &invalid, &mut bad_challenger).unwrap();
            assert_ne!(invalid_claim.terminal_residual(&mask), F::ZERO);
        }
    }
    #[test]
    fn quadratic_mask_has_zero_weighted_sum() {
        for t in [F::ZERO, F::ONE, f(1)] {
            for x in [F::ZERO, F::ONE, f(2)] {
                let (a, b) = (f(3), f(4));
                let q = |x: F| a * (x + t) + b * x * (x + F::ONE);
                assert_eq!((F::ONE + t) * q(F::ZERO) + t * q(F::ONE), F::ZERO);
                assert_eq!(q(x), a * x + a * t + b * x * x + b * x);
            }
        }
    }
}

mod tensor_tests {
    use flock_core::field::F128 as F;
    use flock_core::pcs::ring_switch::tensor_algebra_transpose;
    use flock_core::zerocheck::zk_mask::*;
    fn dot(a: &[F], b: &[F]) -> F {
        a.iter().zip(b).fold(F::ZERO, |s, (&a, &b)| s + a * b)
    }
    #[test]
    fn tensor_lift_matches_both_views_and_is_not_k_linear() {
        let v: Vec<_> = (0..128)
            .map(|i| F::new(i * 7907 + 31, i * 12345 + 17))
            .collect();
        let t = tensor_algebra_transpose(&v);
        let scaled: Vec<_> = v.iter().map(|&x| x * F::new(2, 0)).collect();
        assert_ne!(
            tensor_algebra_transpose(&scaled),
            t.iter().map(|&x| x * F::new(2, 0)).collect::<Vec<_>>()
        );
        let a: Vec<_> = (0..128).map(|i| F::new(i * 79 + 1, i * 11 + 2)).collect();
        let b: Vec<_> = (0..128).map(|i| F::new(i * 17 + 9, i * 97 + 41)).collect();
        let bits = tensor_pad_bits(&v).unwrap();
        let kernel = tensor_pad_kernel(&a, &b).unwrap();
        assert_eq!(dot(&kernel, &bits), dot(&a, &v) + dot(&b, &t));
        let mu: Vec<_> = (0..bits.len())
            .map(|i| F::new(i as u64 + 1, i as u64 * 19))
            .collect();
        let (x, y) = bitness_square_claim(&bits, &mu).unwrap();
        assert_eq!(x * x, y);
        let mut bad = bits;
        bad[0] = F::new(2, 0);
        let (x, y) = bitness_square_claim(&bad, &mu).unwrap();
        assert_ne!(x * x, y);
    }
}
