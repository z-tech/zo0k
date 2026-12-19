//! `flock-test`: Zook's own replacements of Flock's sumcheck code, compared value for value with Flock's on the real
//! shape. The only file of this build that names `flock_core::zerocheck` or `flock_core::lincheck`; the prover and the
//! verifier do not. Not part of any timed path.

use crate::*;

/// The Reed-Solomon skip's pins against Flock's two constant tables.
fn pins_match() -> bool {
    let mut flock: Vec<F> = flock_core::zerocheck::univariate_skip_optimized::small_challenges_ghash().to_vec();
    flock.extend(flock_core::zerocheck::univariate_skip_optimized::medium_challenges_ghash());
    let ours = rs_pins();
    let ok = ours == flock;
    println!("flock-test pins: {}", if ok { "equal" } else { "DIFFERENT" });
    ok
}

pub fn flock_test() -> bool {
    let mut ok = true;
    ok &= pins_match();
    ok
}
