//! Lever 2, statistics form of the level-0 opening (OPENSIDE_DESIGN.md S1..S6, as corrected by REVIEW_OPENSIDE.md).  ORIGINAL code.
//! PROTOTYPE, UNPROVED: the packed protocol, the tight layout, the trace-dual link and the C claim have no proof.
//!
//! Setting (general, toy-testable): `B` blocks, `2*ncol` cells per block (cell `j = ncol*h + c`, row `2*blk + h`, column `c`),
//! `ncol` live columns of a `2^mu`-position fold (`pos[c]` = fold position of column c; dead positions are zero columns).
//! The level-0 kernel of one claim is `sigma[blk][j] = XOR_{t : bit t of e_blk} g[j][t]`, `e_blk = eq(x, blk)`, i.e. one F2-linear
//! map of the block tensor per cell (bridge `eq*U_j` plus link `Lambda(eq*u_j)` are both of this form: `g[j][t] = U_j beta_t +
//! Lambda(beta_t u_j)`).  Then, exactly (design Lemma A / L1, tested here against the dense kernel):
//!
//! ```text
//!   sum_blk F[blk][j] * sigma[blk][j'] = sum_t g[j'][t] * A[t][j],      A[t][j] = sum_blk eps_t(e_blk) F[blk][j]   (bit-slice statistic)
//! ```
//!
//! so every fold-round message of the masked column sumcheck is a quadratic form in the column weights with the Gram matrices
//! `G_h[c][c'] = sum_t g[ncol h + c'][t] * A[t][ncol h + c]` (2 * ncol^2 * 128 mul-adds, once).  The witness is then streamed ONCE with
//! the final fixed weights (S5) and the folded kernel is `2 * 16` table lookups per block (S6).  `A` is the only witness-dependent
//! object: free if the front end captures it (lincheck `z_vec` for the AB claim, zero-check round-1 capture for C if the challenge is
//! pinned, or C as a third lincheck matrix); otherwise a standalone pass over all cells (`stat_a_mfr`, measured).

use flock_core::field::{F128, F256Unreduced};
use rayon::prelude::*;

#[inline]
pub fn xor(a: F128, b: F128) -> F128 { F128 { lo: a.lo ^ b.lo, hi: a.hi ^ b.hi } }

#[cfg(test)] pub fn rand_f128(s: &mut u64) -> F128 { crate::open_sigma::rand_f128(s) }

#[inline]
pub fn bit(e: F128, t: usize) -> bool { if t < 64 { (e.lo >> t) & 1 == 1 } else { (e.hi >> (t - 64)) & 1 == 1 } }

// ---------------------------------------------------------------------------------------------------------------------------
// Lazy-reduction dot products (PMULL, Karatsuba, accumulate 3 unreduced 128-bit sums, reduce once).
// ---------------------------------------------------------------------------------------------------------------------------

/// Accumulator of unreduced products.  aarch64: three vector accumulators (lo*lo, hi*hi, (lo^hi)*(lo^hi)).
#[derive(Clone, Copy)]
pub struct DotAcc {
    #[cfg(all(target_arch = "aarch64", target_feature = "aes"))]
    v: [core::arch::aarch64::uint64x2_t; 3],
    #[cfg(not(all(target_arch = "aarch64", target_feature = "aes")))]
    s: F256Unreduced,
}

#[cfg(all(target_arch = "aarch64", target_feature = "aes"))]
mod arch {
    use super::*;
    use core::arch::aarch64::*;
    use core::mem::transmute;
    #[inline(always)]
    pub unsafe fn ldv(p: &F128) -> uint64x2_t { unsafe { vld1q_u64(p as *const F128 as *const u64) } }
    #[inline(always)]
    pub unsafe fn pm(a: uint64x2_t, b: uint64x2_t) -> uint64x2_t {
        // lane0 x lane0
        unsafe { transmute::<u128, uint64x2_t>(vmull_p64(vgetq_lane_u64::<0>(a), vgetq_lane_u64::<0>(b))) }
    }
    #[inline(always)]
    pub unsafe fn pm2(a: uint64x2_t, b: uint64x2_t) -> uint64x2_t {
        unsafe { transmute::<u128, uint64x2_t>(vmull_high_p64(vreinterpretq_p64_u64(a), vreinterpretq_p64_u64(b))) }
    }
    /// lane0 = lo ^ hi
    #[inline(always)]
    pub unsafe fn kx(a: uint64x2_t) -> uint64x2_t { unsafe { veorq_u64(a, vextq_u64::<1>(a, a)) } }
}

impl DotAcc {
    #[inline(always)]
    pub fn zero() -> Self {
        #[cfg(all(target_arch = "aarch64", target_feature = "aes"))]
        unsafe { let z = core::arch::aarch64::vdupq_n_u64(0); DotAcc { v: [z, z, z] } }
        #[cfg(not(all(target_arch = "aarch64", target_feature = "aes")))]
        { DotAcc { s: F256Unreduced::ZERO } }
    }
    /// acc += a * b (unreduced)
    #[inline(always)]
    pub fn mac(&mut self, a: &F128, b: &F128) {
        #[cfg(all(target_arch = "aarch64", target_feature = "aes"))]
        unsafe {
            use arch::*;
            use core::arch::aarch64::*;
            let (x, y) = (ldv(a), ldv(b));
            self.v[0] = veorq_u64(self.v[0], pm(x, y));
            self.v[1] = veorq_u64(self.v[1], pm2(x, y));
            self.v[2] = veorq_u64(self.v[2], pm(kx(x), kx(y)));
        }
        #[cfg(not(all(target_arch = "aarch64", target_feature = "aes")))]
        { self.s ^= a.mul_unreduced(*b); }
    }
    /// acc += a * w where `wk` is the prepared weight (`Prep`)
    #[inline(always)]
    pub fn mac_prep(&mut self, a: &F128, w: &Prep) {
        #[cfg(all(target_arch = "aarch64", target_feature = "aes"))]
        unsafe {
            use arch::*;
            use core::arch::aarch64::*;
            let x = ldv(a);
            self.v[0] = veorq_u64(self.v[0], pm(x, w.v));
            self.v[1] = veorq_u64(self.v[1], pm2(x, w.v));
            self.v[2] = veorq_u64(self.v[2], pm(kx(x), w.k));
        }
        #[cfg(not(all(target_arch = "aarch64", target_feature = "aes")))]
        { self.s ^= a.mul_unreduced(w.f); }
    }
    pub fn finish(self) -> F128 {
        #[cfg(all(target_arch = "aarch64", target_feature = "aes"))]
        unsafe {
            use core::arch::aarch64::*;
            let a0 = self.v[0]; let a2 = self.v[1];
            let mid = veorq_u64(veorq_u64(self.v[2], a0), a2);
            let r = F256Unreduced {
                r0: vgetq_lane_u64::<0>(a0),
                r1: vgetq_lane_u64::<1>(a0) ^ vgetq_lane_u64::<0>(mid),
                r2: vgetq_lane_u64::<0>(a2) ^ vgetq_lane_u64::<1>(mid),
                r3: vgetq_lane_u64::<1>(a2),
            };
            r.reduce()
        }
        #[cfg(not(all(target_arch = "aarch64", target_feature = "aes")))]
        { self.s.reduce() }
    }
}

/// A fixed multiplier prepared for `mac_prep`.
#[derive(Clone, Copy)]
pub struct Prep {
    pub f: F128,
    #[cfg(all(target_arch = "aarch64", target_feature = "aes"))]
    v: core::arch::aarch64::uint64x2_t,
    #[cfg(all(target_arch = "aarch64", target_feature = "aes"))]
    k: core::arch::aarch64::uint64x2_t,
}
impl Prep {
    pub fn new(f: F128) -> Self {
        #[cfg(all(target_arch = "aarch64", target_feature = "aes"))]
        unsafe { let v = arch::ldv(&f); Prep { f, v, k: arch::kx(v) } }
        #[cfg(not(all(target_arch = "aarch64", target_feature = "aes")))]
        { Prep { f } }
    }
}

/// `sum_i a[i] * b[i]`
pub fn dot(a: &[F128], b: &[F128]) -> F128 {
    let mut acc = DotAcc::zero();
    for i in 0..a.len() { acc.mac(&a[i], &b[i]); }
    acc.finish()
}

// ---------------------------------------------------------------------------------------------------------------------------
// Layout
// ---------------------------------------------------------------------------------------------------------------------------

#[cfg(test)] #[derive(Clone, Debug)]
pub struct Layout {
    pub ncol: usize,
    pub mu: usize,
    /// fold position of live column c (distinct, < 2^mu)
    pub pos: Vec<usize>,
}

#[cfg(test)] impl Layout {
    #[cfg(test)] pub fn cells(&self) -> usize { 2 * self.ncol }
    /// T44 with the live columns a union of aligned pairs at every round where possible: 4 quarters x 11 positions {0..5, 8..12}
    #[cfg(test)] pub fn t44_aligned() -> Self {
        let s = [0usize, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12];
        let pos = (0..44).map(|c| (c / 11) * 16 + s[c % 11]).collect();
        Layout { ncol: 44, mu: 6, pos }
    }
    /// T44 with live columns 0..43 (a contiguous prefix of the 64 positions)
    #[cfg(test)] pub fn t44_prefix() -> Self { Layout { ncol: 44, mu: 6, pos: (0..44).collect() } }
    /// number of fold multiplications per row of the F side (round by round, dead partners cost one multiplication when the other is live)
    #[cfg(test)] pub fn fold_mults_per_row(&self) -> usize {
        let mut live = vec![false; 1 << self.mu];
        for &p in &self.pos { live[p] = true; }
        let mut m = 0;
        let mut w = 1usize << self.mu;
        while w > 1 {
            let h = w / 2;
            let mut nl = vec![false; h];
            for i in 0..h { if live[i] || live[i + h] { m += 1; nl[i] = true; } }
            live = nl; w = h;
        }
        m
    }
}

/// fold weight of position `pos` for challenges `theta[0..]` (top bit bound first): bit 0 -> 1+theta, bit 1 -> theta
pub fn fold_weight(mu: usize, pos: usize, theta: &[F128]) -> F128 {
    let mut w = F128::ONE;
    for (s, &th) in theta.iter().enumerate() {
        let b = (pos >> (mu - 1 - s)) & 1;
        w = w * if b == 0 { xor(F128::ONE, th) } else { th };
    }
    w
}

// ---------------------------------------------------------------------------------------------------------------------------
// Dense reference (naive)
// ---------------------------------------------------------------------------------------------------------------------------

#[cfg(test)] pub fn apply_g(g: &[F128], e: F128) -> F128 {
    let mut a = F128::ZERO;
    for t in 0..128 { if bit(e, t) { a = xor(a, g[t]); } }
    a
}

/// dense kernel `sigma[blk][j]` (naive) from generators `g[j*128 + t]`
#[cfg(test)] pub fn sigma_dense(lay: &Layout, g: &[F128], e: &[F128]) -> Vec<F128> {
    let j2 = lay.cells();
    let mut out = vec![F128::ZERO; e.len() * j2];
    for (b, &eb) in e.iter().enumerate() { for j in 0..j2 { out[b * j2 + j] = apply_g(&g[j * 128..(j + 1) * 128], eb); } }
    out
}

/// Dense column-sumcheck reference: messages `(c0, c2)` of every round for dense F rows and dense kernel rows, folding both with the
/// same challenges (the literal stage of SPEC section 5 without masks).  `f`, `k`: `[blk][j]`.  Returns the messages and the final
/// folded F, k rows (`2*B` rows).
#[cfg(test)] pub fn dense_stage(lay: &Layout, f: &[F128], k: &[F128], theta: &[F128]) -> (Vec<(F128, F128)>, Vec<F128>, Vec<F128>) {
    let nb = f.len() / lay.cells();
    let rows = 2 * nb;
    let w = 1usize << lay.mu;
    // rows x w dense tables (dead = 0)
    let mut ft = vec![F128::ZERO; rows * w];
    let mut kt = vec![F128::ZERO; rows * w];
    for b in 0..nb { for h in 0..2 { for c in 0..lay.ncol {
        ft[(2 * b + h) * w + lay.pos[c]] = f[b * lay.cells() + lay.ncol * h + c];
        kt[(2 * b + h) * w + lay.pos[c]] = k[b * lay.cells() + lay.ncol * h + c];
    } } }
    let mut msgs = vec![];
    let mut cur = w;
    for r in 0..lay.mu {
        let half = cur / 2;
        let (mut c0, mut c2) = (F128::ZERO, F128::ZERO);
        for row in 0..rows { for i in 0..half {
            let (a0, a1) = (ft[row * w + i], ft[row * w + i + half]);
            let (k0, k1) = (kt[row * w + i], kt[row * w + i + half]);
            c0 = xor(c0, a0 * k0);
            c2 = xor(c2, xor(a0, a1) * xor(k0, k1));
        } }
        msgs.push((c0, c2));
        if r < theta.len() {
            for row in 0..rows { for i in 0..half {
                let (a0, a1) = (ft[row * w + i], ft[row * w + i + half]);
                let (k0, k1) = (kt[row * w + i], kt[row * w + i + half]);
                ft[row * w + i] = xor(a0, theta[r] * xor(a0, a1));
                kt[row * w + i] = xor(k0, theta[r] * xor(k0, k1));
            } }
        }
        cur = half;
    }
    let ff = (0..rows).map(|r| { let mut a = ft[r * w]; if cur > 1 { a = ft[r * w]; } a }).collect();
    let kk = (0..rows).map(|r| kt[r * w]).collect();
    (msgs, ff, kk)
}

// ---------------------------------------------------------------------------------------------------------------------------
// Bit-slice statistic A[t][j] = sum_blk eps_t(e_blk) F[blk][j]
// ---------------------------------------------------------------------------------------------------------------------------

#[cfg(test)] pub fn stat_a_naive(j2: usize, f: &[F128], e: &[F128]) -> Vec<F128> {
    let mut a = vec![F128::ZERO; 128 * j2];
    for (b, &eb) in e.iter().enumerate() { for j in 0..j2 { for t in 0..128 {
        if bit(eb, t) { a[t * j2 + j] = xor(a[t * j2 + j], f[b * j2 + j]); }
    } } }
    a
}

/// Four-Russians statistic: groups of 4 blocks, 16-entry subset-sum table per (group, cell), 128 nibble lookups per (group, cell).
/// Layout of the result `a[j*128 + t]` (cell-major, accumulators of one cell are contiguous).  Single thread; `stat_a_mfr_par` splits cells... 
#[cfg(test)] pub fn stat_a_mfr(j2: usize, f: &[F128], e: &[F128]) -> Vec<F128> {
    assert!(e.len() % 4 == 0);
    let mut acc = vec![F128::ZERO; j2 * 128];
    let mut nib = [0u8; 128];
    for g in 0..e.len() / 4 {
        // nibble t = bit t of e[4g..4g+4]
        for t in 0..128 {
            nib[t] = (bit(e[4 * g], t) as u8) | ((bit(e[4 * g + 1], t) as u8) << 1) | ((bit(e[4 * g + 2], t) as u8) << 2) | ((bit(e[4 * g + 3], t) as u8) << 3);
        }
        for j in 0..j2 {
            let m = [f[(4 * g) * j2 + j], f[(4 * g + 1) * j2 + j], f[(4 * g + 2) * j2 + j], f[(4 * g + 3) * j2 + j]];
            let mut tbl = [F128::ZERO; 16];
            for i in 1..16usize { let lb = i.trailing_zeros() as usize; tbl[i] = xor(tbl[i & (i - 1)], m[lb]); }
            let a = &mut acc[j * 128..(j + 1) * 128];
            for t in 0..128 { a[t] = xor(a[t], tbl[nib[t] as usize]); }
        }
    }
    acc
}

/// transpose `a[j*128+t]` -> `[t*j2 + j]` (the layout of `stat_a_naive`)
#[cfg(test)] pub fn stat_transpose(j2: usize, a: &[F128]) -> Vec<F128> {
    let mut o = vec![F128::ZERO; a.len()];
    for j in 0..j2 { for t in 0..128 { o[t * j2 + j] = a[j * 128 + t]; } }
    o
}

// ---------------------------------------------------------------------------------------------------------------------------
// Gram matrices and round messages
// ---------------------------------------------------------------------------------------------------------------------------

/// `G[h][c][c'] = sum_t g[ncol h + c'][t] * A[t][ncol h + c]`; `a` in cell-major layout `a[j*128 + t]`.
#[cfg(test)] pub fn gram(lay: &Layout, g: &[F128], a: &[F128]) -> Vec<F128> {
    let n = lay.ncol;
    let mut out = vec![F128::ZERO; 2 * n * n];
    out.par_chunks_mut(n).enumerate().for_each(|(i, row)| {
        let (h, c) = (i / n, i % n);
        let aj = &a[(n * h + c) * 128..(n * h + c + 1) * 128];
        for c2 in 0..n {
            let gj = &g[(n * h + c2) * 128..(n * h + c2 + 1) * 128];
            row[c2] = dot(aj, gj);
        }
    });
    out
}

/// Round messages `(c0, c2)` for rounds `1..=theta.len()+1` (round r uses `theta[0..r-1]`), from the Gram matrices only.
#[cfg(test)] pub fn messages_from_gram(lay: &Layout, gm: &[F128], theta: &[F128], nrounds: usize) -> Vec<(F128, F128)> {
    let n = lay.ncol;
    let mut out = vec![];
    for r in 1..=nrounds {
        // prefix weights from theta[0..r-1]
        let pre: Vec<F128> = (0..n).map(|c| fold_weight(lay.mu, lay.pos[c], &theta[..r - 1])).collect();
        let ybit = |p: usize| (p >> (lay.mu - r)) & 1; // the bit bound in this round
        let low = |p: usize| p & ((1usize << (lay.mu - r)) - 1);
        let (mut c0, mut c2) = (F128::ZERO, F128::ZERO);
        for h in 0..2 { for c in 0..n { for c2i in 0..n {
            let (pc, pd) = (lay.pos[c], lay.pos[c2i]);
            if low(pc) != low(pd) { continue; }
            let term = pre[c] * pre[c2i] * gm[(h * n + c) * n + c2i];
            c2 = xor(c2, term);
            if ybit(pc) == 0 && ybit(pd) == 0 { c0 = xor(c0, term); }
        } } }
        out.push((c0, c2));
    }
    out
}

// ---------------------------------------------------------------------------------------------------------------------------
// S5: stream the witness once with the final fixed weights;  S6: folded kernel by table lookups
// ---------------------------------------------------------------------------------------------------------------------------

/// `out[r] = sum_c w[c] * f[r*ncol + c]` (row fold by the final column weights), single thread.
pub fn fold_rows_fixed(f: &[F128], ncol: usize, w: &[F128], out: &mut [F128]) {
    assert_eq!(f.len(), out.len() * ncol);
    let wp: Vec<Prep> = w.iter().map(|&x| Prep::new(x)).collect();
    for (r, o) in out.iter_mut().enumerate() {
        let row = &f[r * ncol..(r + 1) * ncol];
        let mut acc = DotAcc::zero();
        for c in 0..ncol { acc.mac_prep(&row[c], &wp[c]); }
        *o = acc.finish();
    }
}

pub fn fold_rows_fixed_par(f: &[F128], ncol: usize, w: &[F128], out: &mut [F128]) {
    // x86 port: the x86 tree's sixteen-bank deferred-reduction kernel (`dst[t] = sum_b w[b] src[16 t + b]`). For 32 columns the
    // fold weights are a tensor (w[16 + k] = c w[k], checked here), so a row is `g[2r] + c g[2r + 1]` with g the 16-folds by w[..16].
    #[cfg(target_arch = "x86_64")]
    {
        assert_eq!(f.len(), out.len() * ncol);
        if ncol == 16 {
            let w16: [F128; 16] = std::array::from_fn(|k| w[k]);
            out.par_chunks_mut(2048).zip(f.par_chunks(2048 * 16)).for_each(|(o, ff)| crate::zc::code::kern::fold16(ff, o, &w16));
            return;
        }
        if ncol == 32 && w[0] != F128::ZERO {
            let c = w[16] * w[0].inv();
            if (0..16).all(|k| w[16 + k] == c * w[k]) {
                let w16: [F128; 16] = std::array::from_fn(|k| w[k]);
                out.par_chunks_mut(1024).zip(f.par_chunks(1024 * 32)).for_each(|(o, ff)| {
                    let mut g = [F128::ZERO; 2048];
                    let g = &mut g[..2 * o.len()];
                    crate::zc::code::kern::fold16(ff, g, &w16);
                    for (r, x) in o.iter_mut().enumerate() { *x = g[2 * r] + c * g[2 * r + 1]; }
                });
                return;
            }
        }
    }
    out.par_chunks_mut(4096).zip(f.par_chunks(4096 * ncol)).for_each(|(o, ff)| fold_rows_fixed(ff, ncol, w, o));
}

/// Folded generators `gbar[h][t] = sum_c w[c] g[ncol h + c][t]` for the final weights.
#[cfg(test)] pub fn fold_generators(lay: &Layout, g: &[F128], w: &[F128]) -> Vec<F128> {
    let n = lay.ncol;
    let mut gb = vec![F128::ZERO; 2 * 128];
    for h in 0..2 { for t in 0..128 {
        let mut acc = DotAcc::zero();
        for c in 0..n { acc.mac(&w[c], &g[(n * h + c) * 128 + t]); }
        gb[h * 128 + t] = acc.finish();
    } }
    gb
}

/// Byte tables `[j16][byte][h(2)]` for the folded kernel of one claim.
#[cfg(test)] pub struct FoldedKernel { pub t: Vec<F128> }
#[cfg(test)] impl FoldedKernel {
    #[cfg(test)] pub fn build(gb: &[F128]) -> Self {
        let mut t = vec![F128::ZERO; 16 * 256 * 2];
        for j in 0..16 { for h in 0..2 { for v in 1..256usize {
            let lb = v.trailing_zeros() as usize;
            let prev = t[((j * 256) + (v & (v - 1))) * 2 + h];
            t[(j * 256 + v) * 2 + h] = xor(prev, gb[h * 128 + j * 8 + lb]);
        } } }
        FoldedKernel { t }
    }
    #[cfg(test)] #[inline(always)]
    pub fn eval(&self, e: F128) -> [F128; 2] {
        let (lo, hi) = (e.lo.to_le_bytes(), e.hi.to_le_bytes());
        let mut a = [F128::ZERO; 2];
        for j in 0..16 {
            let byte = if j < 8 { lo[j] } else { hi[j - 8] } as usize;
            let p = &self.t[(j * 256 + byte) * 2..(j * 256 + byte) * 2 + 2];
            a[0] = xor(a[0], p[0]); a[1] = xor(a[1], p[1]);
        }
        a
    }
}

/// folded kernel rows `kbar[2*blk + h] = sum_claims FoldedKernel_claim(e_claim[blk])[h]`
#[cfg(test)] pub fn folded_kernel_rows(ks: &[&FoldedKernel], es: &[&[F128]], out: &mut [F128]) {
    for (b, o) in out.chunks_exact_mut(2).enumerate() {
        let mut a = [F128::ZERO; 2];
        for (k, e) in ks.iter().zip(es) { let r = k.eval(e[b]); a[0] = xor(a[0], r[0]); a[1] = xor(a[1], r[1]); }
        o[0] = a[0]; o[1] = a[1];
    }
}

// ---------------------------------------------------------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    fn toy(lay: &Layout, nb: usize, seed: u64) -> (Vec<F128>, Vec<F128>, Vec<F128>, Vec<F128>) {
        let mut s = seed;
        let e: Vec<F128> = (0..nb).map(|_| rand_f128(&mut s)).collect();
        let g: Vec<F128> = (0..lay.cells() * 128).map(|_| rand_f128(&mut s)).collect();
        let f: Vec<F128> = (0..nb * lay.cells()).map(|_| rand_f128(&mut s)).collect();
        let th: Vec<F128> = (0..lay.mu).map(|i| if i == 1 { F128::ZERO } else { rand_f128(&mut s) }).collect();
        (e, g, f, th)
    }

    fn check(lay: Layout, nb: usize) {
        let (e, g, f, th) = toy(&lay, nb, 99);
        let j2 = lay.cells();
        let k = sigma_dense(&lay, &g, &e);
        let (dm, df, dk) = dense_stage(&lay, &f, &k, &th);
        // statistic: naive and four-russians agree
        let an = stat_a_naive(j2, &f, &e);
        let am = stat_a_mfr(j2, &f, &e);
        assert_eq!(stat_transpose(j2, &am), an);
        // messages from the statistic equal the dense stage, all rounds (including the zero challenge)
        let gm = gram(&lay, &g, &am);
        let sm = messages_from_gram(&lay, &gm, &th, lay.mu);
        assert_eq!(sm, dm);
        // folded witness and kernel (S5, S6)
        let w: Vec<F128> = (0..lay.ncol).map(|c| fold_weight(lay.mu, lay.pos[c], &th)).collect();
        let mut ff = vec![F128::ZERO; 2 * nb];
        fold_rows_fixed(&f, lay.ncol, &w, &mut ff);
        assert_eq!(ff, df);
        let gb = fold_generators(&lay, &g, &w);
        let fk = FoldedKernel::build(&gb);
        let mut kk = vec![F128::ZERO; 2 * nb];
        folded_kernel_rows(&[&fk], &[&e], &mut kk);
        assert_eq!(kk, dk);
    }

    #[test]
    fn statistics_form_equals_dense_stage_aligned() {
        // 6 live columns of 8 positions, aligned pairs
        check(Layout { ncol: 6, mu: 3, pos: vec![0, 1, 2, 4, 5, 6] }, 16);
    }
    #[test]
    fn statistics_form_equals_dense_stage_prefix_and_odd() {
        check(Layout { ncol: 5, mu: 3, pos: vec![0, 1, 2, 3, 4] }, 8);
        check(Layout { ncol: 11, mu: 4, pos: vec![0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12] }, 8);
    }
    #[test]
    fn t44_layout_mult_counts() {
        assert_eq!(Layout::t44_aligned().fold_mults_per_row(), 46);
        assert_eq!(Layout::t44_prefix().fold_mults_per_row(), 63);
    }
    #[test]
    fn dot_matches_scalar() {
        let mut s = 5u64;
        let a: Vec<F128> = (0..37).map(|_| rand_f128(&mut s)).collect();
        let b: Vec<F128> = (0..37).map(|_| rand_f128(&mut s)).collect();
        let mut want = F128::ZERO;
        for i in 0..37 { want = xor(want, a[i] * b[i]); }
        assert_eq!(dot(&a, &b), want);
        let mut acc = DotAcc::zero();
        for i in 0..37 { acc.mac_prep(&a[i], &Prep::new(b[i])); }
        assert_eq!(acc.finish(), want);
    }
}
