//! lever1: zero-check via the Apple tree's public precomputed-AB path (projection with live-line skipping) vs the basic path.
//! Usage: lever1_zc_pre [log2_blocks] [reps]
use bizook_pk::tight::*;
use flock_core::challenger::FsChallenger;
use flock_core::hash::HashKind;
use flock_core::ntt::inv_table::InvNttTableByteSingleGf8;
use flock_core::zerocheck::{self, PaddingSpec, univariate_skip_optimized as uso};
use std::time::Instant;
fn med(mut v: Vec<f64>) -> f64 { v.sort_by(f64::total_cmp); v[v.len() / 2] }
fn cpu() -> f64 { let mut ru: libc_ru = unsafe { std::mem::zeroed() }; unsafe { getrusage(0, &mut ru) }; ru.utime.0 as f64 + ru.utime.1 as f64 * 1e-6 + ru.stime.0 as f64 + ru.stime.1 as f64 * 1e-6 }
#[repr(C)] struct libc_ru { utime: (i64, i32), stime: (i64, i32), rest: [i64; 14] }
unsafe extern "C" { fn getrusage(who: i32, r: *mut libc_ru) -> i32; }
fn main() {
    let lg: usize = std::env::args().nth(1).map(|x| x.parse().unwrap()).unwrap_or(18);
    let reps: usize = std::env::args().nth(2).map(|x| x.parse().unwrap()).unwrap_or(7);
    let _ = flock_core::init_perf_thread_pool();
    let n = 1usize << lg;
    let w = generate(&test_blocks(0xC0FFEE, n));
    let m = 14 + lg;
    let pad = PaddingSpec { k_log: 14, useful_bits_per_block: USEFUL_BITS };
    let tab = InvNttTableByteSingleGf8::cached_standard_k6();
    let run_pre = || {
        let mut ch = FsChallenger::with_hash(b"l1", HashKind::Blake3);
        let (c0, t) = (cpu(), Instant::now());
        let inner = uso::precompute_round1_ab_inner_packed_padded(w.a_bytes(), w.b_bytes(), m, 6, tab, &pad, None);
        let tp = t.elapsed().as_secs_f64();
        let (p, cl, _cap) = zerocheck::prove_packed_padded_capture_s_hat_v_c_with_precomputed_ab(w.a_bytes(), w.b_bytes(), w.c_bytes(), m, &pad, inner, &mut ch);
        (t.elapsed().as_secs_f64(), cpu() - c0, tp, p, cl)
    };
    let run_basic = || {
        let mut ch = FsChallenger::with_hash(b"l1", HashKind::Blake3);
        let (c0, t) = (cpu(), Instant::now());
        let (p, cl) = zerocheck::prove_packed_padded(w.a_bytes(), w.b_bytes(), w.c_bytes(), m, &pad, &mut ch);
        (t.elapsed().as_secs_f64(), cpu() - c0, 0.0, p, cl)
    };
    let pad164 = PaddingSpec { k_log: 14, useful_bits_per_block: 164 * 64 };
    let run_164 = || {
        let mut ch = FsChallenger::with_hash(b"l1", HashKind::Blake3);
        let (c0, t) = (cpu(), Instant::now());
        let (p, cl) = zerocheck::prove_packed_padded(w.a_bytes(), w.b_bytes(), w.c_bytes(), m, &pad164, &mut ch);
        (t.elapsed().as_secs_f64(), cpu() - c0, 0.0, p, cl)
    };
    let run_cap = || {
        let mut ch = FsChallenger::with_hash(b"l1", HashKind::Blake3);
        let (c0, t) = (cpu(), Instant::now());
        let (p, cl, _cap) = zerocheck::prove_packed_padded_capture_s_hat_v_c(w.a_bytes(), w.b_bytes(), w.c_bytes(), m, &pad, &mut ch);
        (t.elapsed().as_secs_f64(), cpu() - c0, 0.0, p, cl)
    };
    for (name, f) in [("basic", &run_basic as &dyn Fn() -> _), ("basic_164rows", &run_164), ("basic_capture_sc(pinned stat)", &run_cap), ("precomputed", &run_pre)] {
        let _ = f();
        let (mut ts, mut cs, mut ps) = (vec![], vec![], vec![]);
        let mut last = None;
        for _ in 0..reps { let (t, c, tp, p, cl) = f(); ts.push(t); cs.push(c); ps.push(tp); last = Some((p, cl)); }
        let (p, claim) = last.unwrap();
        let mut chv = FsChallenger::with_hash(b"l1", HashKind::Blake3);
        let v = zerocheck::verify(m, &p, &mut chv);
        println!("{name}: {} blocks, median wall {:.4} s (min {:.4}) cpu {:.4} s [projection part {:.4}]; verifier {} claim_eq {}", n, med(ts.clone()), ts.iter().cloned().fold(1e9, f64::min), med(cs), med(ps), if v.is_ok() { "ACCEPTS" } else { "REJECTS" }, v.as_ref().map(|c| *c == claim).unwrap_or(false));
    }
}
