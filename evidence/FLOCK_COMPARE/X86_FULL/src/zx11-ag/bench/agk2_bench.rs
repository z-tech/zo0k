//! Track 1 AG kernel screen (X86_FULL/AG_KERNEL.md). NOT a prover. Modes:
//!   check            every variant == scalar reference (ag_suffix_ref) on random groups, and == incumbent on large inputs
//!   time [reps] [v..] whole kernel on 393,216 groups (50,331,648 words per arm, the prover's live3 size), variants
//!                    interleaved round-robin in one process; median/min/max of reps after 2 warm-ups
//!   cache [v..]      one call per variant on 64 groups repeated 2000x (data in L1/L2), ns per word, median of 7
use flock_core::field::F128;
use std::{hint::black_box, time::Instant};
#[path = "/work/zx10-pruned/src/ag_kernel.rs"] #[allow(dead_code)] mod base;
#[path = "/work/zx11-ag/bench/ag_kernel_v3.rs"] #[allow(dead_code)] mod v2;
#[path = "/work/zx11-ag/bench/ag_kernel_x.rs"] #[allow(dead_code)] mod x;
use base::R;
const GW: usize = 128;
const NGROUPS: usize = 3 << 17;

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E3779B97F4A7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58476D1CE4E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D049BB133111EB);
        z ^ (z >> 31)
    }
    fn f(&mut self) -> F128 { F128 { lo: self.next(), hi: self.next() } }
}
fn par(x: u64) -> u64 { (x.count_ones() & 1) as u64 }
fn ext_ref(a: u64) -> [u64; 4] {
    let mut u = [a, 0, 0, 0];
    for k in 1..4 { let n = if k == 3 { 30 } else { 64 }; for i in 0..n { u[k] |= par(a & R[64 * k + i]) << i; } }
    u
}
/// Bit-by-bit AG product suffix (same as X86_TASKS/src/ag_screen.rs `ag_product`).
fn ag_product(a: u64, b: u64) -> [u64; 3] {
    let (u, v) = (ext_ref(a), ext_ref(b));
    let mut p = [0u64; 3];
    for i in 0..64 {
        let bit = |x: u64| (x >> i) & 1;
        p[0] |= ((bit(u[0]) & bit(v[1])) ^ (bit(u[1]) & bit(v[0]))) << i;
        p[1] |= ((bit(u[0]) & bit(v[2])) ^ (bit(u[1]) & bit(v[1])) ^ (bit(u[2]) & bit(v[0]))) << i;
        if i < 30 { p[2] |= ((bit(u[0]) & bit(v[3])) ^ (bit(u[1]) & bit(v[2])) ^ (bit(u[2]) & bit(v[1])) ^ (bit(u[3]) & bit(v[0]))) << i; }
    }
    p
}
/// u64 buffer aligned to 64 bytes (the prover's a and b come from its 64-byte-aligned allocator)
struct Al { v: Vec<[u64; 8]>, n: usize }
#[repr(align(64))] #[derive(Clone, Copy)] struct Line([u64; 8]);
impl std::ops::Deref for Al { type Target = [u64]; fn deref(&self) -> &[u64] { unsafe { std::slice::from_raw_parts(self.v.as_ptr() as *const u64, self.n) } } }
impl std::ops::DerefMut for Al { fn deref_mut(&mut self) -> &mut [u64] { unsafe { std::slice::from_raw_parts_mut(self.v.as_mut_ptr() as *mut u64, self.n) } } }
impl Clone for Al { fn clone(&self) -> Self { let mut x = al(self.n); x.copy_from_slice(self); x } }
fn al(n: usize) -> Al { let lines = n.div_ceil(8) + 8; let mut l: Vec<Line> = vec![Line([0; 8]); lines]; let p = l.as_mut_ptr() as *mut [u64; 8]; let c = l.capacity(); std::mem::forget(l);
    Al { v: unsafe { Vec::from_raw_parts(p, lines, c) }, n } }
fn data(ng: usize, seed: u64) -> (Al, Al, Vec<F128>) {
    use rayon::prelude::*;
    let n = ng * GW;
    let (mut a, mut b) = (al(n), al(n));
    a.par_chunks_mut(1 << 16).enumerate().for_each(|(i, c)| { let mut r = Rng(seed ^ (i as u64) << 20); for x in c { *x = r.next(); } });
    b.par_chunks_mut(1 << 16).enumerate().for_each(|(i, c)| { let mut r = Rng(!seed ^ (i as u64) << 21); for x in c { *x = r.next(); } });
    let mut r = Rng(seed.wrapping_mul(3));
    (a, b, (0..ng).map(|_| r.f()).collect())
}
fn same(x: &[F128], y: &[F128]) -> bool { x.len() == y.len() && x.iter().zip(y).all(|(p, q)| p.lo == q.lo && p.hi == q.hi) }
fn med(mut v: Vec<f64>) -> (f64, f64, f64) { v.sort_by(|x, y| x.partial_cmp(y).unwrap()); (v[v.len() / 2], v[0], v[v.len() - 1]) }

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let mode = args.get(1).map(String::as_str).unwrap_or("check");
    println!("AG KERNEL SCREEN ONLY mode={mode} threads={}", rayon::current_num_threads());
    let pick = |from: usize| -> Vec<String> {
        let v: Vec<String> = args.iter().skip(from).cloned().collect();
        if v.is_empty() { v2::VARIANTS.iter().map(|s| s.to_string()).collect() } else { v }
    };
    let run = |name: &str, a: &[u64], b: &[u64], w: &[F128]| if name == "incumbent" { base::ag_suffix(a, b, w) } else if name == "x" { x::ag_suffix(a, b, w) } else { v2::ag_suffix_variant(name, a, b, w) };
    match mode {
        "check" => {
            let mut ok = true;
            // scalar reference: random groups, several group counts (incl. odd ones, non-multiples of the 64-group chunk)
            for (ng, seed) in [(1usize, 3u64), (3, 4), (130, 5), (4096, 7)] {
                let (mut a, mut b, w) = data(ng, seed);
                if ng == 130 { for x in a[..GW].iter_mut() { *x = !0 } for x in b[GW..2 * GW].iter_mut() { *x = 0 } } // all-ones / zero words
                let t = Instant::now();
                let reference = base::ag_suffix_ref(&a, &b, &w, ag_product);
                let tr = t.elapsed().as_secs_f64();
                let mut line = format!("{ng} groups vs scalar reference ({tr:.1} s):");
                for v in ["incumbent".to_string()].into_iter().chain(v2::VARIANTS.iter().map(|s| s.to_string())) {
                    let e = same(&run(&v, &a, &b, &w), &reference); ok &= e; line += &format!(" {v}={e}");
                }
                println!("{line}");
                
            }
            // large: variants == incumbent at the prover's size
            let (a, b, w) = data(NGROUPS, 11);
            let inc = base::ag_suffix(&a, &b, &w);
            let mut line = format!("{NGROUPS} groups vs incumbent:");
            for v in v2::VARIANTS { let e = same(&run(v, &a, &b, &w), &inc); ok &= e; line += &format!(" {v}={e}"); }
            println!("{line}");
            println!("RESULT check: {}", if ok { "PASS" } else { "FAIL" });
        }
        "time" => {
            let reps: usize = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(9);
            let vs = { let mut v = vec!["incumbent".to_string()]; v.extend(pick(3)); v };
            let (a, b, w) = data(NGROUPS, 11);
            let inc = base::ag_suffix(&a, &b, &w);
            let mut t: Vec<Vec<f64>> = vec![vec![]; vs.len()];
            for i in 0..reps + 2 {
                for (j, v) in vs.iter().enumerate() {
                    let s = Instant::now(); let r = run(v, &a, &b, &w); let e = s.elapsed().as_secs_f64();
                    assert!(same(&r, &inc), "{v} differs from incumbent");
                    black_box(&r); if i >= 2 { t[j].push(e); }
                }
            }
            for (j, v) in vs.iter().enumerate() { let (m, lo, hi) = med(t[j].clone()); println!("time {v:<22} median {:8.3} ms  min {:8.3}  max {:8.3}  (n={reps}, {} words/arm)", m * 1e3, lo * 1e3, hi * 1e3, a.len()); }
        }
        "cache" => {
            let vs = { let mut v = vec!["incumbent".to_string()]; v.extend(pick(2)); v };
            let ng = 64; let rounds = 2000;
            let (a, b, w) = data(ng, 5);
            let mut t: Vec<Vec<f64>> = vec![vec![]; vs.len()];
            for _ in 0..7 { for (j, v) in vs.iter().enumerate() {
                let s = Instant::now(); for _ in 0..rounds { black_box(run(v, black_box(&a), &b, &w)); }
                t[j].push(s.elapsed().as_secs_f64() / (rounds * ng * GW) as f64 * 1e9);
            } }
            for (j, v) in vs.iter().enumerate() { let (m, lo, _) = med(t[j].clone()); println!("cache {v:<22} {m:.3} ns/word (median of 7; min {lo:.3})"); }
        }
        "spin" => {
            // one variant, in cache, for perf stat: spin <variant> <rounds>
            let v = args.get(2).cloned().unwrap_or("incumbent".into());
            let rounds: usize = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(4000);
            let ng = 64; let (a, b, w) = data(ng, 5);
            let s = Instant::now(); for _ in 0..rounds { black_box(run(&v, black_box(&a), &b, &w)); }
            println!("spin {v} {:.3} ns/word ({} words)", s.elapsed().as_secs_f64() / (rounds * ng * GW) as f64 * 1e9, rounds * ng * GW);
        }
        "hot" => {
            // every thread spins on its own in-cache data, no rayon: hot <variant|incumbent> <threads> <rounds>
            let v = args.get(2).cloned().unwrap_or("incumbent".into());
            let nt: usize = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(16);
            let rounds: usize = args.get(4).and_then(|s| s.parse().ok()).unwrap_or(2000);
            let ng = 64;
            let (a0, b0, w0) = data(ng, 5);
            let want = base::ag_suffix(&a0, &b0, &w0);
            let bar = std::sync::Barrier::new(nt + 1);
            let wall = std::thread::scope(|sc| {
                let hs: Vec<_> = (0..nt).map(|_| { let (v, bar, want) = (&v, &bar, &want); let (a, b, w) = (a0.clone(), b0.clone(), w0.clone()); sc.spawn(move || {
                    let one = |a: &[u64]| if v == "incumbent" { x::seq(a, &b, &w) } else { v2::seq(v, a, &b, &w) };
                    assert!(same(&one(&a), want));
                    bar.wait();
                    for _ in 0..rounds { black_box(one(black_box(&a))); }
                }) }).collect();
                std::thread::sleep(std::time::Duration::from_millis(50));
                bar.wait(); let s = Instant::now();
                for h in hs { h.join().unwrap(); }
                s.elapsed().as_secs_f64()
            });
            let words = (nt * rounds * ng * GW) as f64;
            println!("hot {v:<10} threads {nt:2}: {:.3} ns per word pair per thread, {:.4} ns aggregate, = {:.2} ms for {} word pairs", wall / words * nt as f64 * 1e9, wall / words * 1e9, wall / words * (NGROUPS * GW) as f64 * 1e3, NGROUPS * GW);
        }
        "big" => {
            // one variant at full size: big <variant> <reps>; prints every call (for perf stat; data generation is outside the kernel but inside the process)
            let v = args.get(2).cloned().unwrap_or("incumbent".into());
            let reps: usize = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(10);
            let (a, b, w) = data(NGROUPS, 11);
            let mut t = vec![];
            let s0 = Instant::now();
            for _ in 0..reps { let s = Instant::now(); black_box(run(&v, &a, &b, &w)); t.push(s.elapsed().as_secs_f64()); }
            let tot = s0.elapsed().as_secs_f64();
            let (m, lo, hi) = med(t);
            println!("big {v:<10} median {:.3} ms min {:.3} max {:.3} (n={reps}) total {:.1} ms a%64={} b%64={}", m * 1e3, lo * 1e3, hi * 1e3, tot * 1e3, a.as_ptr() as usize % 64, b.as_ptr() as usize % 64);
        }
        "probe" => unsafe { probe() },
        _ => eprintln!("modes: check | time [reps] [variants..] | cache [variants..] | probe"),
    }
}

/// Throughput probe (one thread): 16 independent dependency chains per instruction kind, ns per instruction.
/// vpternlogq zmm (2 ports on Golden Cove) calibrates the cycle time.
#[target_feature(enable = "avx512f,avx512bw,avx512vbmi,gfni,vpclmulqdq")]
unsafe fn probe() {
    use core::arch::x86_64::*;
    const N: usize = 1 << 22;
    macro_rules! chains { ($name:expr, |$x:ident, $c:ident| $op:expr) => {{
        let mut best = f64::MAX;
        for _ in 0..5 {
            let mut v: [__m512i; 16] = core::array::from_fn(|i| _mm512_set1_epi64(black_box(i as i64 * 0x9E3779B97F4A7C15u64 as i64 | 1)));
            let $c = black_box(_mm512_set1_epi64(0x0102040810204080));
            let t = Instant::now();
            for _ in 0..N / 16 { for i in 0..16 { let $x = v[i]; v[i] = $op; } }
            let e = t.elapsed().as_secs_f64();
            black_box(&v);
            best = best.min(e / N as f64 * 1e9);
        }
        println!("probe {:<28} {:.4} ns/instr (best of 5, 16 chains)", $name, best);
        best
    }}}
    let tl = chains!("vpternlogq zmm", |x, c| _mm512_ternarylogic_epi64::<0x96>(x, c, x));
    let af = chains!("vgf2p8affineqb zmm", |x, c| _mm512_gf2p8affine_epi64_epi8::<0>(x, c));
    let pb = chains!("vpermb zmm", |x, c| _mm512_permutexvar_epi8(c, x));
    let pq = chains!("vpermt2q zmm", |x, c| _mm512_permutex2var_epi64(x, c, x));
    let cl = chains!("vpclmulqdq zmm", |x, c| _mm512_clmulepi64_epi128::<0x01>(x, c));
    let xo = chains!("vpxorq zmm", |x, c| _mm512_xor_si512(x, c));
    println!("probe ratios to ternlog: affine {:.2} vpermb {:.2} vpermt2q {:.2} clmul {:.2} xor {:.2}", af / tl, pb / tl, pq / tl, cl / tl, xo / tl);
    // mixed: affine + ternlog interleaved (do they share a port?)
    let mx = chains!("affine+ternlog pairs (2 ops)", |x, c| _mm512_ternarylogic_epi64::<0x96>(_mm512_gf2p8affine_epi64_epi8::<0>(x, c), c, x));
    println!("probe mixed pair / (affine alone) = {:.2}", mx / af);
}
