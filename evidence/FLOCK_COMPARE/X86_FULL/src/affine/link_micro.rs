// T8 microbenchmark: the operation mix of the zx6-comb front-end LINK (qe2e_fe_x86.rs step 7 + step 9 images), on a
// stand-in GF(2^128) (x^128 + x^7 + x^2 + x + 1, PCLMULQDQ, unreduced 256-bit accumulation then one reduction), single
// thread. It reproduces the op COUNTS and data dependencies of: 4 x frob_sum (128 orbits of 128 squarings + 128x128
// unreduced products), orbit(c_c), orbit(c_ab), d_k (4 products each), the 127-squaring Horner chain, zsq (127 products),
// lam_c/lam_ab (2 x 128 x 2 products), and 2 x LinkConst::images (128 x 128 unreduced products). It does NOT run flock's
// field code; numbers are a measured cost of the same op mix on the benchmark host, not of the production function.
// Build: rustc -O -C target-cpu=native link_micro.rs -o link_micro ; run: ./link_micro
#![allow(clippy::needless_range_loop)]
use std::arch::x86_64::*;
use std::time::Instant;

#[derive(Clone, Copy)]
struct F(__m128i);
#[derive(Clone, Copy)]
struct U(__m128i, __m128i);

#[inline(always)]
unsafe fn mul_u(a: F, b: F) -> U {
    let lo = _mm_clmulepi64_si128(a.0, b.0, 0x00);
    let hi = _mm_clmulepi64_si128(a.0, b.0, 0x11);
    let m1 = _mm_clmulepi64_si128(a.0, b.0, 0x01);
    let m2 = _mm_clmulepi64_si128(a.0, b.0, 0x10);
    let m = _mm_xor_si128(m1, m2);
    U(_mm_xor_si128(lo, _mm_slli_si128(m, 8)), _mm_xor_si128(hi, _mm_srli_si128(m, 8)))
}
#[inline(always)]
unsafe fn red(u: U) -> F {
    // reduce hi * x^128 with x^128 = x^7 + x^2 + x + 1 (poly 0x87), two folds
    let p = _mm_set_epi64x(0, 0x87);
    let t = _mm_clmulepi64_si128(u.1, p, 0x01);
    let hi2 = _mm_xor_si128(u.1, _mm_srli_si128(t, 8));
    let lo2 = _mm_xor_si128(u.0, _mm_slli_si128(t, 8));
    let t2 = _mm_clmulepi64_si128(hi2, p, 0x00);
    F(_mm_xor_si128(lo2, t2))
}
#[inline(always)]
unsafe fn mul(a: F, b: F) -> F { red(mul_u(a, b)) }
#[inline(always)]
unsafe fn x(u: U, v: U) -> U { U(_mm_xor_si128(u.0, v.0), _mm_xor_si128(u.1, v.1)) }
#[inline(always)]
unsafe fn add(a: F, b: F) -> F { F(_mm_xor_si128(a.0, b.0)) }
unsafe fn zero_u() -> U { U(_mm_setzero_si128(), _mm_setzero_si128()) }

unsafe fn orbit(v: F) -> Vec<F> { let mut o = Vec::with_capacity(128); let mut c = v; for _ in 0..128 { o.push(c); c = mul(c, c); } o }
fn fi(k: usize) -> usize { (128 - k) % 128 }
unsafe fn frob_sum(coef: &[F], w: &[F]) -> Vec<F> {
    let orbs: Vec<Vec<F>> = w.iter().map(|&v| orbit(v)).collect();
    (0..128).map(|k| { let i = fi(k); let mut acc = zero_u(); for v in 0..128 { acc = x(acc, mul_u(coef[v], orbs[v][i])); } red(acc) }).collect()
}
unsafe fn images(lam: &[F], finvb: &[F]) -> Vec<F> {
    let mut acc = vec![zero_u(); 128];
    for k in 0..128 { for b in 0..128 { acc[b] = x(acc[b], mul_u(lam[k], finvb[k * 128 + b])); } }
    acc.into_iter().map(|u| red(u)).collect()
}

struct Rng(u64);
impl Rng { fn n(&mut self) -> u64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; self.0 } }
unsafe fn rf(r: &mut Rng) -> F { F(_mm_set_epi64x(r.n() as i64, r.n() as i64)) }

unsafe fn link_once(dual: &[F], bet: &[F], w_c: &[F], w_ab: &[F], s_c: &[F], s_ab: &[F], c_c: F, c_ab: F, mu: F, etap: F, finvb: &[F], parts: &mut [f64; 4]) -> F {
    let t = Instant::now();
    let (om_c, om_ab, ts_c, ts_ab) = (frob_sum(dual, w_c), frob_sum(dual, w_ab), frob_sum(bet, s_c), frob_sum(bet, s_ab));
    let (oc, oab) = (orbit(c_c), orbit(c_ab));
    parts[0] += t.elapsed().as_secs_f64();
    let t = Instant::now();
    let d: Vec<F> = (0..128).map(|k| add(mul(mul(oc[fi(k)], om_c[k]), ts_c[k]), mul(mul(oab[fi(k)], om_ab[k]), ts_ab[k]))).collect();
    let mut h = vec![F(_mm_setzero_si128()); 129];
    let mut q = vec![F(_mm_setzero_si128()); 129];
    for k in (1..128).rev() { h[k] = add(q[k + 1], d[k]); q[k] = mul(h[k], h[k]); }
    let mut zsq = q[1];
    let mut mp = mu;
    for k in 1..128 { zsq = add(zsq, mul(mp, h[k])); mp = mul(mp, mu); }
    parts[1] += t.elapsed().as_secs_f64();
    let t = Instant::now();
    let mut lam_c = Vec::with_capacity(128);
    let mut lam_ab = Vec::with_capacity(128);
    let mut chi = etap;
    for k in 0..128 { lam_c.push(mul(mul(chi, oc[fi(k)]), om_c[k])); lam_ab.push(mul(mul(chi, oab[fi(k)]), om_ab[k])); chi = mul(chi, mu); }
    parts[2] += t.elapsed().as_secs_f64();
    let t = Instant::now();
    let (i1, i2) = (images(&lam_ab, finvb), images(&lam_c, finvb));
    parts[3] += t.elapsed().as_secs_f64();
    add(add(zsq, i1[5]), i2[7])
}

fn main() {
    unsafe {
        let mut r = Rng(0x9E3779B97F4A7C15);
        let mk = |r: &mut Rng, n: usize| -> Vec<F> { (0..n).map(|_| rf(r)).collect() };
        let (dual, bet, w_c, w_ab, s_c, s_ab) = (mk(&mut r, 128), mk(&mut r, 128), mk(&mut r, 128), mk(&mut r, 128), mk(&mut r, 128), mk(&mut r, 128));
        let finvb = mk(&mut r, 128 * 128);
        let (c_c, c_ab, mu, etap) = (rf(&mut r), rf(&mut r), rf(&mut r), rf(&mut r));
        let mut sink = F(_mm_setzero_si128());
        let mut tot = Vec::new();
        let mut parts_all = Vec::new();
        for it in 0..60 {
            let mut parts = [0.0f64; 4];
            let t = Instant::now();
            sink = add(sink, link_once(&dual, &bet, &w_c, &w_ab, &s_c, &s_ab, c_c, c_ab, mu, etap, &finvb, &mut parts));
            if it >= 10 { tot.push(t.elapsed().as_secs_f64()); parts_all.push(parts); }
        }
        tot.sort_by(|a, b| a.partial_cmp(b).unwrap());
        let med = tot[tot.len() / 2];
        let mut pm = [0.0; 4];
        for i in 0..4 { let mut v: Vec<f64> = parts_all.iter().map(|p| p[i]).collect(); v.sort_by(|a, b| a.partial_cmp(b).unwrap()); pm[i] = v[v.len() / 2]; }
        // squaring/multiplication throughput calibration
        let n = 1 << 20;
        let a = mk(&mut r, 256);
        let t = Instant::now();
        let mut acc = zero_u();
        for i in 0..n { acc = x(acc, mul_u(a[i & 255], a[(i * 7 + 3) & 255])); }
        let tm = t.elapsed().as_secs_f64() / n as f64;
        let t = Instant::now();
        let mut c = a[0];
        for _ in 0..n { c = mul(c, c); }
        let ts = t.elapsed().as_secs_f64() / n as f64;
        let s: [u64; 2] = std::mem::transmute(add(add(sink, red(acc)), c).0);
        println!("link op mix, single thread, median of 50 (10 warm-up): total {:.4} ms | 4 frob_sum + 2 orbits {:.4} ms | d + 127-squaring chain + zsq {:.4} ms | lam_c/lam_ab {:.4} ms | 2 x images {:.4} ms", med * 1e3, pm[0] * 1e3, pm[1] * 1e3, pm[2] * 1e3, pm[3] * 1e3);
        println!("calibration: unreduced mul-accumulate {:.2} ns (throughput), dependent squaring {:.2} ns (latency)   [sink {:x}]", tm * 1e9, ts * 1e9, s[0] ^ s[1]);
    }
}
