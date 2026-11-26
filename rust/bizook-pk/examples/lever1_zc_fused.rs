//! lever1: fused zero-check (own multilinear rounds on live rows only; vendored round 1) vs the vendored basic path.
//! Usage: lever1_zc_fused [log2_blocks] [reps] [live_rows]
use bizook_pk::tight::*;
use bizook_pk::zc_fused::*;
use flock_core::challenger::FsChallenger;
use flock_core::field::F128;
use flock_core::hash::HashKind;
use flock_core::zerocheck::{self, PaddingSpec};
use std::time::Instant;
fn med(mut v: Vec<f64>) -> f64 { v.sort_by(f64::total_cmp); v[v.len() / 2] }
#[repr(C)] struct Ru { utime: (i64, i32), stime: (i64, i32), rest: [i64; 14] }
unsafe extern "C" { fn getrusage(who: i32, r: *mut Ru) -> i32; }
fn cpu() -> f64 { let mut ru: Ru = unsafe { std::mem::zeroed() }; unsafe { getrusage(0, &mut ru) }; ru.utime.0 as f64 + ru.utime.1 as f64 * 1e-6 + ru.stime.0 as f64 + ru.stime.1 as f64 * 1e-6 }
fn main() {
    let a: Vec<usize> = std::env::args().skip(1).map(|x| x.parse().unwrap()).collect();
    let (lg, reps, live) = (a.get(0).copied().unwrap_or(18), a.get(1).copied().unwrap_or(7), a.get(2).copied().unwrap_or(163));
    let _ = flock_core::init_perf_thread_pool();
    let w = generate(&test_blocks(0xC0FFEE, 1 << lg));
    let m = 14 + lg;
    let mut seed = 1u64;
    let mut rnd = || { seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407); F128 { lo: seed, hi: seed.rotate_left(29) ^ 0x9E37 } };
    let r_skip: Vec<F128> = (0..6).map(|_| rnd()).collect();
    let r_out: Vec<F128> = (0..m - 13).map(|_| rnd()).collect();
    let r = build_r(m, &r_skip, &r_out);
    let z = rnd();
    let rhos: Vec<F128> = (0..m - 6).map(|_| rnd()).collect();
    for (stat, carry) in [(StatMode::None, false), (StatMode::Pinned, false), (StatMode::None, true)] {
        let (mut t1, mut t2, mut t3, mut tot, mut cp) = (vec![], vec![], vec![], vec![], vec![]);
        for rep in 0..reps + 1 {
            let c0 = cpu();
            let t = Instant::now();
            let (mut zc, _r1) = FusedZc::round1(w.a_bytes(), w.b_bytes(), w.c_bytes(), lg, live, &r, stat);
            if carry { zc.carry_c(w.c_bytes()); }
            let d1 = t.elapsed().as_secs_f64();
            let t = Instant::now();
            let mut cur = Some(zc.skip_bind(z));
            let d2 = t.elapsed().as_secs_f64();
            let t = Instant::now();
            let mut k = 0;
            while cur.is_some() { let tt = Instant::now(); cur = zc.bind(rhos[k]); if rep == reps && k < 10 { eprintln!("  bind {k}: {:.4} s", tt.elapsed().as_secs_f64()); } k += 1; }
            let d3 = t.elapsed().as_secs_f64();
            std::hint::black_box(zc.finals());
            if rep > 0 { t1.push(d1); t2.push(d2); t3.push(d3); tot.push(d1 + d2 + d3); cp.push(cpu() - c0); }
        }
        println!("fused {:?} carry_c={carry}, live {live}, {} blocks: total median {:.4} s (min {:.4}) cpu {:.4} | round1 {:.4} (vendored) + skip-bind+round0 {:.4} + rounds 1.. {:.4}", stat, 1 << lg, med(tot.clone()), tot.iter().cloned().fold(1e9, f64::min), med(cp), med(t1), med(t2), med(t3));
    }
    let pad = PaddingSpec { k_log: 14, useful_bits_per_block: live * 64 };
    let mut ts = vec![];
    for rep in 0..reps + 1 {
        let mut ch = FsChallenger::with_hash(b"l1", HashKind::Blake3);
        let t = Instant::now();
        std::hint::black_box(zerocheck::prove_packed_padded(w.a_bytes(), w.b_bytes(), w.c_bytes(), m, &pad, &mut ch));
        if rep > 0 { ts.push(t.elapsed().as_secs_f64()); }
    }
    println!("vendored basic prove_packed_padded, live {live}: median {:.4} s (min {:.4})", med(ts.clone()), ts.iter().cloned().fold(1e9, f64::min));
}
