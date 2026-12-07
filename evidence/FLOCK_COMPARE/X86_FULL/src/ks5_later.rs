//! KS5 later-round screen (X86_FULL, KS5_CARRY.md). NOT a prover change, NOT a KS5 implementation.
//! Question: KS5 doubles the post-skip logical row count (2^(m-6) -> 2^(m-5) field rows per arm).
//! What do round two, the rounds 3+4+5 pass and the later tail cost when they run on twice the rows?
//! Mode `zc M reps`: the production zero-check prover (`prove_packed_padded`, nomat + lookahead +
//!   3var routes, the same round-two / R3-5 / tail code the Zook prover calls) on random packed A, B, C
//!   of 2^M bits, ranked padding (k_log 14, 15409 useful bits per block). Run with FLOCK_ZC_TIMING=1:
//!   M=32 gives 2^26 post-skip rows (KS6 today), M=33 gives 2^27 rows (the KS5 row count). M=33 also
//!   doubles the packed bytes, which KS5 does not, so it is an UPPER bound for KS5's later rounds.
//!   Round one is the generic (non-precomputed) route here and is not used.
//! Mode `clmul secs`: 16-thread throughput of the production `WideGhashX4::mul_acc` instruction
//!   sequence (4 x vpclmulqdq zmm + xor/ternlog), data in L1. Gives the LOWER bound: KS5's extra rows
//!   need at least the round-two products, whatever happens to fold and bandwidth costs.
use flock_core::challenger::FsChallenger;
use flock_core::zerocheck::{self, PaddingSpec};
use rayon::prelude::*;
use std::time::Instant;

fn fill(buf: &mut [u8], seed: u64) {
    buf.par_chunks_mut(1 << 16).enumerate().for_each(|(i, c)| {
        let mut s = seed ^ (i as u64).wrapping_mul(0x9e3779b97f4a7c15) | 1;
        for w in c.chunks_mut(8) {
            s ^= s << 13; s ^= s >> 7; s ^= s << 17;
            w.copy_from_slice(&s.to_le_bytes()[..w.len()]);
        }
    });
}
fn zero_padding(buf: &mut [u8], k_log: usize, useful: usize) {
    let blk = (1usize << k_log) / 8;
    buf.par_chunks_mut(blk).for_each(|b| {
        let full = useful / 8;
        let rem = useful % 8;
        if rem != 0 { b[full] &= (1u8 << rem) - 1; b[full + 1..].fill(0); } else { b[full..].fill(0); }
    });
}
fn median(v: &mut [f64]) -> f64 { v.sort_by(f64::total_cmp); v[v.len() / 2] }

fn zc(m: usize, reps: usize) {
    let n = (1usize << m) / 8;
    let padding = PaddingSpec { k_log: 14, useful_bits_per_block: 15_409 };
    let mut a = vec![0u8; n]; let mut b = vec![0u8; n]; let mut c = vec![0u8; n];
    fill(&mut a, 0x1234_5678_9abc_def1); fill(&mut b, 0x0fed_cba9_8765_4321);
    zero_padding(&mut a, 14, 15_409); zero_padding(&mut b, 14, 15_409);
    c.par_iter_mut().zip(a.par_iter().zip(b.par_iter())).for_each(|(c, (a, b))| *c = a & b);
    println!("ZC SCREEN m={m} post_skip_rows=2^{} packed_bytes_per_arm={n} threads={} live_quarters={}",
        m - 6, rayon::current_num_threads(), flock_core::ZOOK_LIVE_QUARTERS.load(std::sync::atomic::Ordering::Relaxed));
    let mut t = vec![];
    for trial in 0..reps + 2 {
        let mut ch = FsChallenger::new(b"ks5-later-screen");
        eprintln!("[screen] m={m} trial={trial}");
        let s = Instant::now();
        let (proof, claim) = zerocheck::prove_packed_padded(&a, &b, &c, m, &padding, &mut ch);
        let e = s.elapsed().as_secs_f64() * 1e3;
        std::hint::black_box((&proof, &claim));
        if trial >= 2 { t.push(e); }
    }
    println!("ZC m={m} total_median_ms={:.2} samples={:?}", median(&mut t), t);
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,vpclmulqdq")]
unsafe fn clmul_loop(iters: usize, seed: u64) -> u64 {
    use core::arch::x86_64::*;
    unsafe {
        let mut data = [0u64; 512];
        let mut s = seed | 1;
        for d in data.iter_mut() { s ^= s << 13; s ^= s >> 7; s ^= s << 17; *d = s; }
        let p = data.as_ptr() as *const __m512i;
        let mut lo = [_mm512_setzero_si512(); 8];
        let mut hi = lo; let mut mid = lo;
        for it in 0..iters {
            let base = (it * 16) & 127;
            for k in 0..8 {
                // Same sequence as flock_core WideGhashX4::mul_acc.
                let x = _mm512_loadu_si512(p.add(base + 2 * k));
                let y = _mm512_loadu_si512(p.add(base + 2 * k + 1));
                lo[k] = _mm512_xor_si512(lo[k], _mm512_clmulepi64_epi128::<0x00>(x, y));
                hi[k] = _mm512_xor_si512(hi[k], _mm512_clmulepi64_epi128::<0x11>(x, y));
                mid[k] = _mm512_ternarylogic_epi64::<0x96>(mid[k], _mm512_clmulepi64_epi128::<0x01>(x, y), _mm512_clmulepi64_epi128::<0x10>(x, y));
            }
        }
        let mut acc = _mm512_setzero_si512();
        for k in 0..8 { acc = _mm512_xor_si512(acc, _mm512_xor_si512(lo[k], _mm512_xor_si512(hi[k], mid[k]))); }
        let mut out = [0u64; 8];
        _mm512_storeu_si512(out.as_mut_ptr().cast(), acc);
        out.iter().fold(0, |a, b| a ^ b)
    }
}

fn clmul(reps: usize) {
    let threads = rayon::current_num_threads();
    let iters = 1usize << 22; // 8 mul_acc per iteration
    let mut per = vec![];
    for trial in 0..reps + 2 {
        let s = Instant::now();
        let x: u64 = (0..threads).into_par_iter().map(|i| unsafe { clmul_loop(iters, 0x51 + i as u64) }).reduce(|| 0, |a, b| a ^ b);
        let e = s.elapsed().as_secs_f64();
        std::hint::black_box(x);
        let total = (threads * iters * 8) as f64;
        if trial >= 2 { per.push(e / total * 1e9); }
    }
    println!("CLMUL threads={threads} mul_acc(4 vpclmulqdq zmm, 4 F128 lanes) aggregate ns_per_mul_acc median={:.4} samples={:?}", median(&mut per), per);
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    match args.get(1).map(String::as_str) {
        Some("zc") => zc(args[2].parse().unwrap(), args.get(3).map(|x| x.parse().unwrap()).unwrap_or(7)),
        Some("clmul") => clmul(args.get(2).map(|x| x.parse().unwrap()).unwrap_or(7)),
        _ => { eprintln!("usage: ks5_later zc M [reps] | clmul [reps]"); std::process::exit(2) }
    }
}
