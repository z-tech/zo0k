//! Reduced-size end to end: reference prover + verifier, single thread, with timings. Usage: qverify_small [reps=20]
use bizook_pk::qverify_params::Params;
use bizook_pk::qverify_ref::{Cheat, make_instance, prove};
use bizook_pk::qverify_fold::verify;
use std::time::Instant;

fn main() {
    let reps: u64 = std::env::args().nth(1).and_then(|s| s.parse().ok()).unwrap_or(20);
    for p in [Params::reduced_a(), Params::reduced_b()] {
        let inst = make_instance(&p, 1);
        let (mut tp, mut tv, mut sz) = (0.0, 0.0, 0usize);
        for seed in 0..reps {
            let t = Instant::now();
            let pr = prove(&p, &inst, seed, Cheat::None);
            tp += t.elapsed().as_secs_f64();
            let t = Instant::now();
            let r = verify(&p, &inst.stmt, &pr);
            tv += t.elapsed().as_secs_f64();
            assert_eq!(r, Ok(()));
            sz = pr.to_bytes().len();
            let mut bad = pr.clone();
            bad.open[0].cells[0].lo ^= 1;
            assert!(verify(&p, &inst.stmt, &bad).is_err());
        }
        println!("{}: {reps} honest proofs accepted, tampered rejected; proof {} bytes; prove {:.2} ms, verify {:.2} ms (mean)", p.name, sz, 1e3 * tp / reps as f64, 1e3 * tv / reps as f64);
    }
}
