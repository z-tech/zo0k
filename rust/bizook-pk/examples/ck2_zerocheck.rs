//! Checkpoint 2 micro-benchmark: zero-check on the tight witness with live-row skipping (vendored Flock kernel, PaddingSpec 10,432).
//! Usage: ck2_zerocheck [log2_blocks] [reps]
use bizook_pk::tight::*;
use flock_core::challenger::FsChallenger;
use flock_core::hash::HashKind;
use flock_core::zerocheck::{self, PaddingSpec};
use std::time::Instant;
fn med(mut v: Vec<f64>) -> f64 { v.sort_by(f64::total_cmp); v[v.len() / 2] }
fn main() {
    let lg: usize = std::env::args().nth(1).map(|x| x.parse().unwrap()).unwrap_or(18);
    let reps: usize = std::env::args().nth(2).map(|x| x.parse().unwrap()).unwrap_or(7);
    let _ = flock_core::init_perf_thread_pool();
    let n = 1usize << lg;
    let w = generate(&test_blocks(0xC0FFEE, n));
    let m = 14 + lg;
    let pad = PaddingSpec { k_log: 14, useful_bits_per_block: USEFUL_BITS };
    let run = || {
        let mut ch = FsChallenger::with_hash(b"bizook-pk-ck2", HashKind::Blake3);
        let t = Instant::now();
        let (p, c) = zerocheck::prove_packed_padded(w.a_bytes(), w.b_bytes(), w.c_bytes(), m, &pad, &mut ch);
        (t.elapsed().as_secs_f64(), p, c)
    };
    let _ = run();
    let mut ts = vec![];
    let mut last = None;
    for _ in 0..reps { let (t, p, c) = run(); ts.push(t); last = Some((p, c)); }
    let (p, claim) = last.unwrap();
    let mut chv = FsChallenger::with_hash(b"bizook-pk-ck2", HashKind::Blake3);
    let v = zerocheck::verify(m, &p, &mut chv);
    println!("CK2 zero-check, {} blocks (m={}), useful_bits {}, threads={}: median {:.4} s (min {:.4}); verifier {}; claim eq {}", n, m, USEFUL_BITS,
        rayon::current_num_threads(), med(ts.clone()), ts.iter().cloned().fold(1e9, f64::min), if v.is_ok() { "ACCEPTS" } else { "REJECTS" }, v.as_ref().map(|c| *c == claim).unwrap_or(false));
}
