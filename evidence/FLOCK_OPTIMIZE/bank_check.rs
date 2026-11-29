//! Temporary diagnostic example; do not include in submission.
//! Requires temporary public visibility for field::f128_slice and its
//! fold_bank_major_128x64_rows2 wrapper. Restore both after running.
use flock_core::field::{f128_slice::fold_bank_major_128x64_rows2, F128};

fn oracle(weights: &[F128; 128], input: &[F128]) -> [F128; 64] {
    std::array::from_fn(|lane| {
        let mut sum = F128::ZERO;
        for bank in 0..128 {
            // Independent fully reduced scalar products; no deferred accumulator.
            sum += weights[bank] * input[bank * 64 + lane];
        }
        sum
    })
}
fn check(label: &str, weights: &[F128; 128], input: &[F128]) {
    let expected = oracle(weights, input);
    let sentinel = F128::new(0xdead_beef_dead_beef, 0xfeed_face_feed_face);
    let mut actual = [sentinel; 64];
    fold_bank_major_128x64_rows2(weights, input, &mut actual);
    assert_eq!(actual, expected, "case={label}");
    println!("PASS {label}");
}
fn next(state: &mut u64) -> F128 {
    let mut word = || {
        *state ^= *state << 13;
        *state ^= *state >> 7;
        *state ^= *state << 17;
        *state
    };
    F128::new(word(), word())
}
fn main() {
    #[cfg(not(all(target_arch = "aarch64", target_feature = "aes")))]
    panic!("Build with native Apple CPU features so this checks the NEON kernel");

    check("zero", &[F128::ZERO; 128], &vec![F128::ZERO; 128 * 64]);
    check("one", &[F128::ONE; 128], &vec![F128::ONE; 128 * 64]);
    let ones = F128::new(u64::MAX, u64::MAX);
    check("all-bits-one", &[ones; 128], &vec![ones; 128 * 64]);
    let mut weights = [F128::ZERO; 128];
    let mut input = vec![F128::ZERO; 128 * 64];
    for (i, bank) in [0usize, 1, 126, 127].into_iter().enumerate() {
        weights[bank] = F128::new(0x9e37_79b9_7f4a_7c15 ^ i as u64, 1u64 << (i * 17));
        for lane in [0usize, 1, 2, 3, 60, 61, 62, 63] {
            input[bank * 64 + lane] = F128::new(
                (bank as u64).wrapping_mul(0x1000_0000_01b3) ^ lane as u64,
                1u64 << ((bank + lane) & 63),
            );
        }
    }
    check("bank-and-four-lane-boundaries", &weights, &input);
    let basis = |bit: usize| if bit < 64 {
        F128::new(1u64 << bit, 0)
    } else {
        F128::new(0, 1u64 << (bit - 64))
    };
    let weights = std::array::from_fn(basis);
    let input: Vec<_> = (0..128 * 64).map(|i| basis((i * 29 + 7) & 127)).collect();
    check("basis", &weights, &input);
    let mut state = 0xa409_3822_299f_31d0;
    for label in ["random-0", "random-1", "random-2"] {
        let weights = std::array::from_fn(|_| next(&mut state));
        let input: Vec<_> = (0..128 * 64).map(|_| next(&mut state)).collect();
        check(label, &weights, &input);
    }
    println!("PASS all 8 production-kernel differential cases");
}
