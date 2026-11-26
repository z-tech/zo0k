//! qopen_check: full-size CORRECTNESS check of the Design Q opening against independent dense computations.
//! Usage: qopen_check [dense]    (`dense` also runs the dense reference verifier `qopen_ref::verify_ref` on the full-size proof: ~3 GB, ~1 minute)
//!  1. stage 0 from statistics: sampled rows of the folded witness and folded kernel against the naive definitions;
//!  2. the prover's own self check (claim chain through all stages and switches, kernel/witness consistency, final decision, terminal queries);
//!  3. optional: the dense reference verifier accepts, and flipped proofs are rejected.
use bizook_pk::open_stat::{dot, fold_weight};
use bizook_pk::qopen_code::*;
use bizook_pk::qopen_fold::*;
use bizook_pk::qopen_params::OpenShape;
use bizook_pk::qopen_prover::*;
use bizook_pk::qopen_ref::verify_ref;
use bizook_pk::qopen_standin::build_standin;
use flock_core::challenger::{Challenger, FsChallenger};
use flock_core::hash::HashKind;
use std::time::Instant;

fn main() {
    let dense = std::env::args().nth(1).map(|a| a == "dense").unwrap_or(false);
    let shape = OpenShape::design_q();
    shape.validate().unwrap();
    let t = Instant::now();
    let si = build_standin(&shape, 7, 2, true).0;
    println!("stand-in built in {:.1} s; claim0 consistent by construction", t.elapsed().as_secs_f64());
    let l0 = &shape.levels[0];
    let m0 = l0.m();

    // 1. sampled rows of stage 0
    let t = Instant::now();
    let coins = QRand::from_seed([9; 32]).vec(2 * l0.mu);
    let mask = stage_mask(l0.mu, &coins);
    let mut tr0 = FsChallenger::with_hash(b"qopen-check-stage0", HashKind::Blake3);
    let mut tm = vec![];
    let mut ask = |_: usize, c0: F, c2: F| -> F { tr0.observe_f128_slice(&[c0, c2]); tr0.sample_f128() };
    let out = stage0(&shape, &si.msg, &si.kernel, &mask, &mut ask, &mut tm);
    let w: Vec<F> = (0..m0).map(|c| fold_weight(l0.mu, c, &out.theta)).collect();
    let mut rng = QRand::from_seed([11; 32]);
    let mut bad = 0usize;
    let rows: Vec<usize> = (0..400).map(|i| if i < 20 { i } else if i < 40 { l0.k() - 1 - (i - 20) } else { index_of(rng.f128(), l0.k()) }).collect();
    for &r in &rows {
        let want_v = dot(&w, &si.msg[r * m0..(r + 1) * m0]);
        if want_v != out.v[r] { bad += 1; }
        let ca = l0.carried_at();
        let want_k = if r >= ca { dot(&w, &si.kernel.carried[(r - ca) * m0..(r - ca + 1) * m0]) } else if r < l0.b { let col: Vec<F> = (0..m0).map(|c| l0_sigma_entry(&si.kernel, &shape.geom, m0, r, c)).collect(); dot(&w, &col) } else { F::ZERO };
        if want_k != out.kfold[r] { bad += 1; }
    }
    println!("1. stage 0 sampled rows (400 rows, folded witness and folded kernel vs naive definitions, incl. pad rows with zero kernel and the 6 carried rows): {} mismatches [{:.1} s]", bad, t.elapsed().as_secs_f64());
    assert_eq!(bad, 0);

    // 2. prover with self check
    let t = Instant::now();
    let mut p = QOpenProver::new(shape.clone(), QRand::from_seed([13; 32]), &si.aux_f2);
    let mut tr = FsChallenger::with_hash(b"qopen-check-v0", HashKind::Blake3);
    tr.observe_bytes(&p.w2_root());
    let inp = L0Input { msg: &si.msg, oracle: &si.oracle, kernel: &si.kernel, aux_sigma2: &si.aux_sigma2 };
    let pf = p.prove(&mut tr, &inp, Some(si.claim0));
    println!("2. prover self check passed (claim chain over 17 fold rounds and 3 switches, INTERFACES shape K_0 = 786,709 ... K_3 = 371, <cols,kernel> consistency at each switch, final decision, G_a and G2/W2 query equations) [{:.1} s]; proof {} B", t.elapsed().as_secs_f64(), pf.bytes());

    // 3. dense reference verifier
    if dense {
        let t = Instant::now();
        let mut trv = FsChallenger::with_hash(b"qopen-check-v0", HashKind::Blake3);
        trv.observe_bytes(&pf.w2_root);
        match verify_ref(&mut trv, &shape, &si.oracle.roots(), &si.kernel, si.claim0, &si.aux_sigma2, &pf) {
            Ok(()) => println!("3. dense reference verifier ACCEPTS the full-size proof [{:.1} s]", t.elapsed().as_secs_f64()),
            Err(e) => { println!("3. dense reference verifier REJECTS: {e}"); std::process::exit(1); }
        }
        let mut bad = pf.clone();
        bad.fold_msgs[0][2].1 = bad.fold_msgs[0][2].1 + F::ONE;
        let mut trv = FsChallenger::with_hash(b"qopen-check-v0", HashKind::Blake3);
        trv.observe_bytes(&pf.w2_root);
        println!("   flipped fold message of stage 0: {}", if verify_ref(&mut trv, &shape, &si.oracle.roots(), &si.kernel, si.claim0, &si.aux_sigma2, &bad).is_err() { "rejected" } else { "ACCEPTED (BUG)" });
    }
}
