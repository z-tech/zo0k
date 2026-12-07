//! qopen_fold: the masked column-fold sumcheck stage of the opening (SPEC section 5) for Design Q.
//! UNPROVED prototype.
//!
//! * `stage_mask`, `mask_coeffs`, `mask_eval`: the fold masks M_s of SPEC section 5 (SM2/SM3 transmitted coefficients, sigma2 update).
//! * `DenseStage`: the literal stage on dense columns (used for levels s >= 1 and for the carried rows of level 0).
//! * `stage0`: level 0 from FRONT-END STATISTICS (route of OPENSIDE_DESIGN.md, as corrected by REVIEW_OPENSIDE.md): the level-0 kernel is
//!   one F2-linear map of the block tensor per committed cell, `sigma1[k][blk][j] = XOR_{t : bit t of e_blk} g[k][j][t]`; with the
//!   bit-slice statistics `A[k][j][t] = sum_blk eps_t(e_blk) Z[k][blk][j]` every round message is a quadratic form in the column
//!   weights with the Gram matrices `G[h][c][c'] = sum_{iota,k,t} g[k][h m + c'][t] A[k][h m + c][t]`; the witness is then streamed ONCE
//!   with the final fixed weights, and the folded kernel is 16 byte-table lookups per (claim, sub-instance, block).
//! * `lay_dp`: SPEC section 3.3 layout of a folded vector (or kernel) as the next level's columns.
use crate::open_stat::{DotAcc, Prep, bit, dot, fold_rows_fixed, fold_rows_fixed_par, fold_weight};
use crate::qopen_code::{F, beta, xor};
use crate::qopen_params::{L0Geom, LevelShape, OpenShape};
use std::time::Instant;

// ---------------------------------------------------------------------------------------------------------------------------
// masks (SPEC section 5)
// ---------------------------------------------------------------------------------------------------------------------------

/// Additions to the transmitted `(c0, c2)` of every round of a stage (SM3): round j (1-based) gets `c0 += s_{j+1}(1)` (`tail` for
/// `j = mu`) and `c2 += m_1` (`j = 1`) or `m_{j,2}`. Coins are `(m_1, m_{2,1}, m_{2,2}, ..., m_{mu,1}, m_{mu,2}, tail)`.
#[derive(Clone, Debug)]
pub struct StageMask { pub c0: Vec<F>, pub c2: Vec<F> }

pub fn stage_mask(mu: usize, coins: &[F]) -> StageMask {
    assert_eq!(coins.len(), 2 * mu);
    let (mut c0, mut c2) = (vec![F::ZERO; mu], vec![F::ZERO; mu]);
    for j in 1..=mu {
        c0[j - 1] = if j < mu { xor(coins[2 * (j + 1) - 3], coins[2 * (j + 1) - 2]) } else { coins[2 * mu - 1] };
        c2[j - 1] = if j == 1 { coins[0] } else { coins[2 * j - 2] };
    }
    StageMask { c0, c2 }
}

/// Coefficient of each coin in `M_s(theta)`: `m_1 -> (th_1^2 + th_1) prod_{l>1} th_l`, `m_{j,1} -> th_j prod_{l>j} th_l`,
/// `m_{j,2} -> th_j^2 prod_{l>j} th_l`, `tail -> 1` (the sigma2 update of SPEC section 5).
pub fn mask_coeffs(mu: usize, theta: &[F]) -> Vec<F> {
    assert_eq!(theta.len(), mu);
    let mut suf = vec![F::ONE; mu + 2]; // suf[j] = prod_{l >= j} theta_l (1-based), suf[mu+1] = 1
    for j in (1..=mu).rev() { suf[j] = suf[j + 1] * theta[j - 1]; }
    let mut out = vec![F::ZERO; 2 * mu];
    out[0] = (theta[0] * theta[0] + theta[0]) * suf[2];
    for j in 2..=mu {
        out[2 * j - 3] = theta[j - 1] * suf[j + 1];
        out[2 * j - 2] = theta[j - 1] * theta[j - 1] * suf[j + 1];
    }
    out[2 * mu - 1] = F::ONE;
    out
}

pub fn mask_eval(mu: usize, coins: &[F], theta: &[F]) -> F { dot(coins, &mask_coeffs(mu, theta)) }

// ---------------------------------------------------------------------------------------------------------------------------
// dense stage
// ---------------------------------------------------------------------------------------------------------------------------

/// Dense columns `f`, `k` (`rows x m`, row-major) folded top bit first (`fold_theta(cols)[i] = cols[i] + theta (cols[i] + cols[i+m/2])`).
pub struct DenseStage { pub rows: usize, pub m: usize, pub f: Vec<F>, pub k: Vec<F>, next: Option<(F, F)> }

/// R8 back end: `sum a[i] b[i]`, four cells per vector with one reduction (AVX-512 + VPCLMULQDQ, length a multiple of 4);
/// the scalar `dot` otherwise. Exact field arithmetic: the same value.
pub fn vdot(a: &[F], b: &[F]) -> F {
    assert_eq!(a.len(), b.len());
    #[cfg(all(target_arch = "x86_64", target_feature = "avx512f", target_feature = "vpclmulqdq"))]
    if a.len() % 4 == 0 && dense_vec_on() {
        use core::arch::x86_64::*;
        // SAFETY: every load reads 4 cells inside `a` / `b`
        unsafe {
            let z = _mm512_setzero_si512();
            let mut acc = [z; 3];
            let mut i = 0;
            while i < a.len() {
                let (x, y) = (_mm512_loadu_si512(a.as_ptr().add(i) as *const _), _mm512_loadu_si512(b.as_ptr().add(i) as *const _));
                acc[0] = _mm512_xor_si512(acc[0], _mm512_clmulepi64_epi128::<0x00>(x, y));
                acc[1] = _mm512_xor_si512(acc[1], _mm512_clmulepi64_epi128::<0x11>(x, y));
                acc[2] = _mm512_ternarylogic_epi64::<0x96>(acc[2], _mm512_clmulepi64_epi128::<0x01>(x, y), _mm512_clmulepi64_epi128::<0x10>(x, y));
                i += 4;
            }
            return vfin(acc);
        }
    }
    dot(a, b)
}

/// The reduced value of an unreduced vector sum `(lo*lo, hi*hi, lo*hi + hi*lo)`: XOR of the four 128-bit lanes of each,
/// then the 256-bit product layout and one reduction.
#[cfg(all(target_arch = "x86_64", target_feature = "avx512f", target_feature = "vpclmulqdq"))]
#[inline(always)]
unsafe fn vfin(acc: [core::arch::x86_64::__m512i; 3]) -> F {
    use core::arch::x86_64::*;
    let mut t = [[0u64; 2]; 3];
    for (x, v) in t.iter_mut().zip(acc.iter()) {
        let mut w = [0u64; 8];
        unsafe { _mm512_storeu_si512(w.as_mut_ptr() as *mut _, *v); }
        *x = [w[0] ^ w[2] ^ w[4] ^ w[6], w[1] ^ w[3] ^ w[5] ^ w[7]];
    }
    flock_core::field::F256Unreduced { r0: t[0][0], r1: t[0][1] ^ t[2][0], r2: t[1][0] ^ t[2][1], r3: t[1][1] }.reduce()
}

fn dense_vec_on() -> bool {
    static ON: std::sync::LazyLock<bool> = std::sync::LazyLock::new(|| crate::envflag("ZC_DENSE_VEC", true));
    *ON
}

/// R8 back end: the two round sums of a row chunk, `(sum F_i K_i, sum (F_i + F_{i+h}) (K_i + K_{i+h}))`, i < h = m / 2.
/// With h a multiple of 4 on AVX-512 + VPCLMULQDQ: four cells per vector, unreduced 256-bit sums, one reduction per chunk.
/// Exact field arithmetic either way, so the values are those of the scalar loop.
pub fn dense_msg_chunk(fc: &[F], kc: &[F], m: usize) -> (F, F) {
    let half = m / 2;
    #[cfg(all(target_arch = "x86_64", target_feature = "avx512f", target_feature = "vpclmulqdq"))]
    if half % 4 == 0 && dense_vec_on() {
        use core::arch::x86_64::*;
        // SAFETY: every load reads 4 cells (64 bytes) inside a row of m cells of `fc` / `kc`
        unsafe {
            let z = _mm512_setzero_si512();
            let (mut a, mut b) = ([z; 3], [z; 3]);
            for (fr, kr) in fc.chunks_exact(m).zip(kc.chunks_exact(m)) {
                let (fp, kp) = (fr.as_ptr(), kr.as_ptr());
                let mut i = 0;
                while i < half {
                    let (f0, f1) = (_mm512_loadu_si512(fp.add(i) as *const _), _mm512_loadu_si512(fp.add(i + half) as *const _));
                    let (k0, k1) = (_mm512_loadu_si512(kp.add(i) as *const _), _mm512_loadu_si512(kp.add(i + half) as *const _));
                    let (fs, ks) = (_mm512_xor_si512(f0, f1), _mm512_xor_si512(k0, k1));
                    a[0] = _mm512_xor_si512(a[0], _mm512_clmulepi64_epi128::<0x00>(f0, k0));
                    a[1] = _mm512_xor_si512(a[1], _mm512_clmulepi64_epi128::<0x11>(f0, k0));
                    a[2] = _mm512_ternarylogic_epi64::<0x96>(a[2], _mm512_clmulepi64_epi128::<0x01>(f0, k0), _mm512_clmulepi64_epi128::<0x10>(f0, k0));
                    b[0] = _mm512_xor_si512(b[0], _mm512_clmulepi64_epi128::<0x00>(fs, ks));
                    b[1] = _mm512_xor_si512(b[1], _mm512_clmulepi64_epi128::<0x11>(fs, ks));
                    b[2] = _mm512_ternarylogic_epi64::<0x96>(b[2], _mm512_clmulepi64_epi128::<0x01>(fs, ks), _mm512_clmulepi64_epi128::<0x10>(fs, ks));
                    i += 4;
                }
            }
            return (vfin(a), vfin(b));
        }
    }
    let (mut a0, mut a2) = (DotAcc::zero(), DotAcc::zero());
    for (fr, kr) in fc.chunks(m).zip(kc.chunks(m)) {
        for i in 0..half {
            a0.mac(&fr[i], &kr[i]);
            a2.mac(&xor(fr[i], fr[i + half]), &xor(kr[i], kr[i + half]));
        }
    }
    (a0.finish(), a2.finish())
}

/// R8 back end: `dst[r][i] = a + theta (a + b)`, `a = src[r][i]`, `b = src[r][i + m/2]`, for the rows of one chunk, through the
/// x86 tree's vector scaled add (`tmp` holds `a + b`). Same value as the scalar loop.
pub fn dense_fold_chunk(src: &[F], dst: &mut [F], tmp: &mut [F], m: usize, theta: F) {
    let half = m / 2;
    for ((d, t), r) in dst.chunks_exact_mut(half).zip(tmp.chunks_exact_mut(half)).zip(src.chunks_exact(m)) {
        let (a, b) = r.split_at(half);
        d.copy_from_slice(a);
        for i in 0..half { t[i] = xor(a[i], b[i]); }
    }
    flock_core::ntt::AdditiveNttF128::zook_add_scaled(dst, &tmp[..dst.len()], theta);
}

impl DenseStage {
    pub fn new(f: Vec<F>, k: Vec<F>, rows: usize, m: usize) -> Self {
        assert!(m.is_power_of_two() && f.len() == rows * m && k.len() == rows * m);
        Self { rows, m, f, k, next: None }
    }
    /// unmasked `(c0, c2)` of the next round: `c0 = sum F_i K_i`, `c2 = sum (F_i + F_{i+m/2}) (K_i + K_{i+m/2})`, i < m/2
    pub fn round_msg(&self) -> (F, F) {
        let (m, half) = (self.m, self.m / 2);
        // R8 back end: the fold of the previous round already took these sums on its cache-resident output chunks
        if let Some(x) = self.next { return x; }
        if self.rows * m >= (1 << 14) {
            // x86 port: rows in parallel; the two sums are additive over row chunks
            use rayon::prelude::*;
            return self.f.par_chunks(m * 512).zip(self.k.par_chunks(m * 512)).map(|(fc, kc)| dense_msg_chunk(fc, kc, m))
                .reduce(|| (F::ZERO, F::ZERO), |x, y| (xor(x.0, y.0), xor(x.1, y.1)));
        }
        let (mut a0, mut a2) = (DotAcc::zero(), DotAcc::zero());
        for r in 0..self.rows {
            let (fr, kr) = (&self.f[r * m..(r + 1) * m], &self.k[r * m..(r + 1) * m]);
            for i in 0..half {
                a0.mac(&fr[i], &kr[i]);
                a2.mac(&xor(fr[i], fr[i + half]), &xor(kr[i], kr[i + half]));
            }
        }
        (a0.finish(), a2.finish())
    }
    pub fn fold(&mut self, theta: F) {
        let (m, half) = (self.m, self.m / 2);
        let tp = Prep::new(theta);
        self.next = None;
        #[cfg(target_arch = "x86_64")]
        if self.rows * m >= (1 << 14) && crate::envflag("ZC_DENSE_FUSE", true) {
            // R8 back end: one pass per round: each chunk of rows is folded (f and k) through the vector scaled add, and the
            // next round's two sums are taken on the folded chunk while it is in cache
            use rayon::prelude::*;
            // rows per chunk: at least 2048 output cells (32 KiB) per chunk and per folded array
            let rr = (2048 / half).max(256);
            let (mut nf, mut nk) = (crate::zc::uninit_cells(self.rows * half), crate::zc::uninit_cells(self.rows * half));
            let want = half >= 2;
            let nx = nf.par_chunks_mut(half * rr).zip(nk.par_chunks_mut(half * rr)).zip(self.f.par_chunks(m * rr).zip(self.k.par_chunks(m * rr))).map(|((df, dk), (sf, sk))| {
                let mut tmp = crate::zc::uninit_cells(df.len());
                dense_fold_chunk(sf, df, &mut tmp, m, theta);
                dense_fold_chunk(sk, dk, &mut tmp, m, theta);
                if want { dense_msg_chunk(df, dk, half) } else { (F::ZERO, F::ZERO) }
            }).reduce(|| (F::ZERO, F::ZERO), |x, y| (xor(x.0, y.0), xor(x.1, y.1)));
            if want { self.next = Some(nx); }
            self.f = nf; self.k = nk; self.m = half;
            return;
        }
        if self.rows * m >= (1 << 14) {
            // x86 port: rows in parallel into fresh (recycled) buffers
            use rayon::prelude::*;
            let one = |src: &[F]| -> Vec<F> {
                let mut dst = crate::zc::uninit_cells(self.rows * half);
                dst.par_chunks_mut(half * 512).zip(src.par_chunks(m * 512)).for_each(|(dc, sc)| {
                    for (d, r) in dc.chunks_mut(half).zip(sc.chunks(m)) {
                        for i in 0..half {
                            let (a, b) = (r[i], r[i + half]);
                            let mut x = DotAcc::zero(); x.mac_prep(&xor(a, b), &tp);
                            d[i] = xor(a, x.finish());
                        }
                    }
                });
                dst
            };
            let (nf, nk) = (one(&self.f), one(&self.k));
            self.f = nf; self.k = nk; self.m = half;
            return;
        }
        for r in 0..self.rows {
            for i in 0..half {
                let (a, b) = (self.f[r * m + i], self.f[r * m + i + half]);
                let (c, d) = (self.k[r * m + i], self.k[r * m + i + half]);
                let mut x = DotAcc::zero(); x.mac_prep(&xor(a, b), &tp);
                let mut y = DotAcc::zero(); y.mac_prep(&xor(c, d), &tp);
                self.f[r * half + i] = xor(a, x.finish());
                self.k[r * half + i] = xor(c, y.finish());
            }
        }
        self.f.truncate(self.rows * half);
        self.k.truncate(self.rows * half);
        self.m = half;
    }
    /// `(v, k')` once the width is 1
    pub fn finish(self) -> (Vec<F>, Vec<F>) { assert_eq!(self.m, 1); (self.f, self.k) }
}

/// Run a full dense stage: `ask(round, c0, c2)` receives the MASKED message and returns the challenge.
pub fn run_dense_stage(mut st: DenseStage, mu: usize, mask: &StageMask, ask: &mut dyn FnMut(usize, F, F) -> F) -> (Vec<F>, Vec<F>, Vec<F>) {
    assert_eq!(st.m, 1 << mu);
    let mut theta = Vec::with_capacity(mu);
    for r in 0..mu {
        let (c0, c2) = st.round_msg();
        crate::zc::um("fold stage: round messages");
        let th = ask(r, xor(c0, mask.c0[r]), xor(c2, mask.c2[r]));
        crate::zc::um("fold stage: transcript");
        st.fold(th);
        theta.push(th);
        crate::zc::um("fold stage: folds (f, k)");
    }
    let (v, k) = st.finish();
    (v, k, theta)
}

// ---------------------------------------------------------------------------------------------------------------------------
// level 0 from lane-bank statistics (INTERFACES.md sections 3 and 7, steps 14 to 17)
// ---------------------------------------------------------------------------------------------------------------------------

/// One link claim `iota` of the level-0 kernel (INTERFACES section 3.1). On the body cell `(c, i, k')` (lane `c mod m0`, `c_hi = c div m0`,
/// row `R = (k' * nblk + i) * hrows + c_hi`) the kernel is `Lambda_iota( eq_lane[lane] * eq_chi[c_hi] * eq_i[i] * eq_k[k'] )`, with
/// `Lambda_iota` the F2-linear map given by its 128 images `lam[b] = Lambda_iota(beta_b)`. `s[lane * 128 + v]` is the prover's lane-bank
/// statistic `S[lane][v] = sum_R eq_chi[c_hi(R)] eq_i[i(R)] eq_k[k'(R)] * bit_v(M0[R][lane])` (from the front end's captures).
#[derive(Clone)]
pub struct L0Claim { pub lam: Vec<F>, pub eq_lane: Vec<F>, pub eq_chi: Vec<F>, pub eq_i: Vec<F>, pub eq_k: Vec<F>, pub s: Vec<F> }

/// The level-0 kernel: claims on the body rows, plus the dense kernel on the carried rows (`C0 x m0`, may be empty). The kernel is zero on pads.
#[derive(Clone)]
pub struct L0Kernel { pub claims: Vec<L0Claim>, pub carried: Vec<F> }

#[inline]
pub fn apply_lam(lam: &[F], y: F) -> F {
    let mut a = F::ZERO;
    let (mut lo, mut hi) = (y.lo, y.hi);
    while lo != 0 { let t = lo.trailing_zeros() as usize; a = xor(a, lam[t]); lo &= lo - 1; }
    while hi != 0 { let t = hi.trailing_zeros() as usize; a = xor(a, lam[64 + t]); hi &= hi - 1; }
    a
}

/// Four-Russians table for an arbitrary F2-linear map on F128. This is only
/// an implementation of `apply_lam`; no assumption on the map is introduced.
struct LinearByteTable { entries: Vec<F> }
impl LinearByteTable {
    fn new(lam: &[F]) -> Self {
        assert_eq!(lam.len(), 128);
        let mut entries = vec![F::ZERO; 16 * 256];
        for j in 0..16 {
            for v in 1usize..256 {
                let bit = v.trailing_zeros() as usize;
                entries[j * 256 + v] = xor(entries[j * 256 + (v & (v - 1))], lam[j * 8 + bit]);
            }
        }
        Self { entries }
    }
    #[inline]
    fn apply(&self, y: F) -> F {
        let lo = y.lo.to_le_bytes();
        let hi = y.hi.to_le_bytes();
        let (mut a, mut b) = (F::ZERO, F::ZERO);
        for j in 0..8 {
            a = xor(a, self.entries[j * 256 + lo[j] as usize]);
            b = xor(b, self.entries[(j + 8) * 256 + hi[j] as usize]);
        }
        xor(a, b)
    }
}

fn map_tables_enabled() -> bool {
    static ON: std::sync::LazyLock<bool> = std::sync::LazyLock::new(||
        std::env::var("ZC_L0_MAP_TABLE").map(|v| v != "0").unwrap_or(false));
    *ON
}

/// `Lambda_iota` images from the coefficient form of INTERFACES section 3.1 are the front end's job; this builds a claim from the
/// cell point `x = (x_c[7], x_i[16], x_k[2])` (c bits low first: lane = bits 0..5, c_hi = bits 5..7) and the 128 images.
/// T12: `eq_table` of many coordinates as the outer product of the tables of the low and of the last six coordinates, rows in
/// parallel. Entry (h, i) is `lo[i] * hi[h]`: the product of the same sixteen factors as `eq_table`'s entry (exact field
/// arithmetic, so the same element). The serial table cost 0.3 ms per claim on one thread. `ZC_EQ_PAR=0`: serial.
pub fn eq_table_par(x: &[F]) -> Vec<F> {
    use crate::open_sigma::eq_table;
    use rayon::prelude::*;
    if x.len() < 12 || !crate::envflag("ZC_EQ_PAR", true) { return eq_table(x); }
    let split = x.len() - 6;
    let (lo, hi) = (eq_table(&x[..split]), eq_table(&x[split..]));
    let n = lo.len();
    let mut out = crate::zc::uninit_cells(n << 6);
    out.par_chunks_mut(n).enumerate().for_each(|(h, c)| { let w = hi[h]; for i in 0..n { c[i] = lo[i] * w; } });
    out
}

pub fn claim_from_point(geom: &L0Geom, m0: usize, x: &[F], lam: Vec<F>, s: Vec<F>) -> L0Claim {
    use crate::open_sigma::eq_table;
    let lane_bits = m0.trailing_zeros() as usize;
    let chi_bits = geom.hrows.trailing_zeros() as usize;
    assert_eq!(x.len(), lane_bits + chi_bits + geom.log_blocks + 2);
    let eq_k = eq_table(&x[lane_bits + chi_bits + geom.log_blocks..])[..geom.nsub].to_vec();
    L0Claim { lam, eq_lane: eq_table(&x[..lane_bits]), eq_chi: eq_table(&x[lane_bits..lane_bits + chi_bits]), eq_i: eq_table_par(&x[lane_bits + chi_bits..lane_bits + chi_bits + geom.log_blocks]), eq_k, s }
}

/// row weight `eq_chi[h] eq_i[i] eq_k[k']` of body row `R`
#[inline]
pub fn l0_row_weight(cl: &L0Claim, geom: &L0Geom, r: usize) -> F {
    let (h, blk, k) = (r % geom.hrows, (r / geom.hrows) % geom.nblk(), r / (geom.hrows * geom.nblk()));
    cl.eq_chi[h] * cl.eq_i[blk] * cl.eq_k[k]
}

/// kernel entry of one body row/lane, naive
pub fn l0_sigma_entry(kernel: &L0Kernel, geom: &L0Geom, m0: usize, r: usize, c: usize) -> F {
    let mut a = F::ZERO;
    for cl in &kernel.claims { a = xor(a, apply_lam(&cl.lam, cl.eq_lane[c] * l0_row_weight(cl, geom, r))); }
    a
}

/// 128x128 bit transpose of a K-vector: `Y[v] = sum_b coord_v(X[b]) beta_b` (an involution). `S[lane] = T(A[.][lane])`.
pub fn bit_transpose(x: &[F]) -> Vec<F> {
    assert_eq!(x.len(), 128);
    // R8 back end: branch-free form of the loop below (bit v of X[b] becomes bit b of Y[v]); same matrix transpose
    if cfg!(target_arch = "x86_64") {
        let (mut yl, mut yh) = ([[0u64; 2]; 64], [[0u64; 2]; 64]);
        for b in 0..128 {
            let (xl, xh, w, s) = (x[b].lo, x[b].hi, b >> 6, b & 63);
            for v in 0..64 { yl[v][w] |= ((xl >> v) & 1) << s; yh[v][w] |= ((xh >> v) & 1) << s; }
        }
        return (0..128).map(|v| if v < 64 { F::new(yl[v][0], yl[v][1]) } else { F::new(yh[v - 64][0], yh[v - 64][1]) }).collect();
    }
    let mut y = vec![F::ZERO; 128];
    for b in 0..128 {
        let bb = beta(b);
        for v in 0..128 { if bit(x[b], v) { y[v] = xor(y[v], bb); } }
    }
    y
}

/// bit-slice statistic `A[lane * 128 + b] = sum_R eps_b(w_R) M0[R][lane]` (four-Russians pass over all body cells; this is the standalone
/// cost the front end avoids when it captures `S`). `S[lane] = T(A[lane])`.
pub fn l0_stat_a_mfr(geom: &L0Geom, m0: usize, msg: &[F], cl_weights: &[F]) -> Vec<F> {
    crate::open_stat::stat_a_mfr(m0, &msg[..geom.body_rows() * m0], cl_weights)
}
pub fn l0_row_weights(cl: &L0Claim, geom: &L0Geom) -> Vec<F> { (0..geom.body_rows()).map(|r| l0_row_weight(cl, geom, r)).collect() }

pub fn l0_s_from_a(m0: usize, a: &[F]) -> Vec<F> {
    let mut s = Vec::with_capacity(m0 * 128);
    for l in 0..m0 { s.extend(bit_transpose(&a[l * 128..(l + 1) * 128])); }
    s
}

/// naive lane-bank statistic from the definition (reduced sizes)
pub fn l0_stats_naive(geom: &L0Geom, m0: usize, msg: &[F], cl: &L0Claim) -> Vec<F> {
    let mut s = vec![F::ZERO; m0 * 128];
    for r in 0..geom.body_rows() {
        let w = l0_row_weight(cl, geom, r);
        for l in 0..m0 { for v in 0..128 { if bit(msg[r * m0 + l], v) { s[l * 128 + v] = xor(s[l * 128 + v], w); } } }
    }
    s
}

/// Gram matrix `G[l * m0 + l'] = sum_R M0[R][l] sigma1[R][l']  = sum_iota sum_b A_iota[b][l] * Lambda_iota(beta_b eq_lane[l'])`
/// (`A = T(S)`; this is `Pi^iota[l][l']` of INTERFACES step 14, summed over claims).
pub fn l0_gram(m0: usize, kernel: &L0Kernel) -> Vec<F> {
    l0_gram_with_lane_maps(m0, kernel).0
}

/// Keep the maps Lambda(beta_t * eq_lane[l]) already needed for the Gram matrix.
/// The folded kernel can compose them with the final lane weights and eq_chi
/// instead of rebuilding a separate map for every (lane, row-within-block).
fn l0_gram_with_lane_maps(m0: usize, kernel: &L0Kernel) -> (Vec<F>, Vec<Vec<F>>) {
    use rayon::prelude::*;
    let mut g = vec![F::ZERO; m0 * m0];
    let lane_maps = l0_lane_maps(m0, kernel);
    for (cl, w) in kernel.claims.iter().zip(&lane_maps) {
        let rows: Vec<Vec<F>> = (0..m0).into_par_iter().map(|l| {
            let a = bit_transpose(&cl.s[l * 128..(l + 1) * 128]);
            (0..m0).map(|l2| vdot(&a, &w[l2 * 128..(l2 + 1) * 128])).collect()
        }).collect();
        for l in 0..m0 { for l2 in 0..m0 { g[l * m0 + l2] = xor(g[l * m0 + l2], rows[l][l2]); } }
    }
    (g, lane_maps)
}

fn l0_lane_maps(m0: usize, kernel: &L0Kernel) -> Vec<Vec<F>> {
    use rayon::prelude::*;
    let mut lane_maps = Vec::with_capacity(kernel.claims.len());
    for cl in &kernel.claims {
        // W[l'][b] = Lambda(beta_b eq_lane[l'])   (x86 port: rows in parallel)
        let table = map_tables_enabled().then(|| LinearByteTable::new(&cl.lam));
        let w: Vec<F> = (0..m0 * 128).into_par_iter().with_min_len(64).map(|i| {
            let y = beta(i % 128) * cl.eq_lane[i / 128];
            match &table { Some(t) => t.apply(y), None => apply_lam(&cl.lam, y) }
        }).collect();
        lane_maps.push(w);
    }
    lane_maps
}

/// G[c,d] = sum_(claim,t) A[claim,c,t] W[claim,d,t]. A lane sumcheck
/// can therefore run directly on these two small factors. It need not form
/// all m0^2 entries of G before folding the same two factors by theta.
fn l0_factored_stage(m0: usize, kernel: &L0Kernel, maps: &[Vec<F>]) -> DenseStage {
    use rayon::prelude::*;
    assert_eq!(maps.len(), kernel.claims.len());
    let rows = 128 * kernel.claims.len();
    let (mut f, mut k) = (vec![F::ZERO; rows * m0], vec![F::ZERO; rows * m0]);
    for (ci, (cl, w)) in kernel.claims.iter().zip(maps).enumerate() {
        assert_eq!(w.len(), m0 * 128);
        let a: Vec<Vec<F>> = (0..m0).into_par_iter().map(|l| bit_transpose(&cl.s[l * 128..(l + 1) * 128])).collect();
        for t in 0..128 { for l in 0..m0 {
            let off = (ci * 128 + t) * m0 + l;
            f[off] = a[l][t];
            k[off] = w[l * 128 + t];
        } }
    }
    DenseStage::new(f, k, rows, m0)
}

/// unmasked `(c0, c2)` of round `theta_pre.len() + 1` from the Gram matrix (`mu = log2 m0`, column `c` sits at fold position `c`)
pub fn l0_round_msg(mu: usize, m0: usize, gm: &[F], theta_pre: &[F]) -> (F, F) {
    let r = theta_pre.len() + 1;
    let pre: Vec<F> = (0..m0).map(|c| fold_weight(mu, c, theta_pre)).collect();
    let ybit = |p: usize| (p >> (mu - r)) & 1;
    let low = |p: usize| p & ((1usize << (mu - r)) - 1);
    let (mut c0, mut c2) = (F::ZERO, F::ZERO);
    for c in 0..m0 { for d in 0..m0 {
        if low(c) != low(d) { continue; }
        let term = pre[c] * pre[d] * gm[c * m0 + d];
        c2 = xor(c2, term);
        if ybit(c) == 0 && ybit(d) == 0 { c0 = xor(c0, term); }
    } }
    (c0, c2)
}

/// Folded kernel of the body rows by the final lane weights `w`: `out[R] = sum_lane w[lane] sigma1[R][lane]`. For each claim and each
/// `c_hi` the map `E -> sum_lane w[lane] Lambda(eq_lane eq_chi E)` is F2-linear (generators `ghat[h][t]`); byte tables
/// `[byte position][byte][h]`, 16 lookups per (claim, row group), with `E = eq_k[k'] eq_i[i]`.
pub fn l0_kernel_fold_body(geom: &L0Geom, m0: usize, kernel: &L0Kernel, w: &[F], out: &mut [F]) {
    l0_kernel_fold_body_with_maps(geom, m0, kernel, w, out, None, None)
}

fn l0_kernel_fold_body_with_maps(geom: &L0Geom, m0: usize, kernel: &L0Kernel, w: &[F], out: &mut [F], lane_maps: Option<&[Vec<F>]>, folded_maps: Option<&[F]>) {
    assert!(out.len() == geom.body_rows());
    if let Some(maps) = lane_maps {
        assert_eq!(maps.len(), kernel.claims.len());
        assert!(maps.iter().all(|m| m.len() == m0 * 128));
    }
    if let Some(maps) = folded_maps { assert_eq!(maps.len(), kernel.claims.len() * 128); }
    match geom.hrows {
        1 => kernel_fold_h::<1>(geom, m0, kernel, w, out, lane_maps, folded_maps),
        2 => kernel_fold_h::<2>(geom, m0, kernel, w, out, lane_maps, folded_maps),
        4 => kernel_fold_h::<4>(geom, m0, kernel, w, out, lane_maps, folded_maps),
        8 => kernel_fold_h::<8>(geom, m0, kernel, w, out, lane_maps, folded_maps),
        h => panic!("hrows = {h} not supported (1, 2, 4 or 8)"),
    }
}

fn kernel_fold_h<const H: usize>(geom: &L0Geom, m0: usize, kernel: &L0Kernel, w: &[F], out: &mut [F], lane_maps: Option<&[Vec<F>]>, folded_maps: Option<&[F]>) {
    let nblk = geom.nblk();
    let ncl = kernel.claims.len();
    // R8 back end: each table starts on a 64-byte boundary (`toff` cells into its buffer), so that with H = 4 one byte's
    // entry (4 cells) is one cache line and one 512-bit load
    let mut tables: Vec<Vec<F>> = (0..ncl).map(|_| vec![F::ZERO; 16 * 256 * H + 4]).collect();
    let toff: Vec<usize> = tables.iter().map(|t| if cfg!(target_arch = "x86_64") { ((64 - (t.as_ptr() as usize & 63)) & 63) / 16 } else { 0 }).collect();
    for (ci, cl) in kernel.claims.iter().enumerate() {
        let table = &mut tables[ci][toff[ci]..];
        let gh: Vec<F> = if lane_maps.is_some() || folded_maps.is_some() {
            use rayon::prelude::*;
            // G(y) = sum_l w[l] Lambda(eq_lane[l] * y) is F2-linear.
            // First form its 128 basis images, then compose with multiplication
            // by eq_chi[h]: ghat[h,t] = G(eq_chi[h] * beta_t).
            let owned;
            let folded: &[F] = if let Some(maps) = folded_maps {
                // The factorized Gram stage has already applied every theta.
                &maps[ci * 128..(ci + 1) * 128]
            } else {
                let map = &lane_maps.unwrap()[ci];
                owned = (0..128).into_par_iter().with_min_len(16).map(|t| {
                    let mut acc = DotAcc::zero();
                    for l in 0..m0 { acc.mac(&w[l], &map[l * 128 + t]); }
                    acc.finish()
                }).collect::<Vec<F>>();
                &owned
            };
            let table = map_tables_enabled().then(|| LinearByteTable::new(folded));
            (0..H * 128).into_par_iter().with_min_len(16).map(|i| {
                let y = beta(i % 128) * cl.eq_chi[i / 128];
                match &table { Some(t) => t.apply(y), None => apply_lam(folded, y) }
            }).collect()
        } else {
            use rayon::prelude::*;
            (0..H * 128).into_par_iter().with_min_len(16).map(|i| {
                let (h, t) = (i / 128, i % 128);
                let mut acc = F::ZERO;
                for l in 0..m0 { acc = xor(acc, w[l] * apply_lam(&cl.lam, beta(t) * (cl.eq_lane[l] * cl.eq_chi[h]))); }
                acc
            }).collect()
        };
        for j in 0..16 { for v in 1..256usize {
            let lb = v.trailing_zeros() as usize;
            let prev = v & (v - 1);
            for h in 0..H { table[(j * 256 + v) * H + h] = xor(table[(j * 256 + prev) * H + h], gh[h * 128 + j * 8 + lb]); }
        } }
        }
    #[cfg(not(target_arch = "aarch64"))]
    {
        use rayon::prelude::*;
        // R8 back end: with H = 4 an entry is 64 bytes: sixteen 512-bit loads per (claim, block) into two XOR chains, instead
        // of 128 scalar cell XORs (measured 2.05 ms -> see BACK_END.md). Same table entries, same XOR sum: identical values.
        #[cfg(all(target_arch = "x86_64", target_feature = "avx512f"))]
        if H == 4 && crate::envflag("ZC_KFOLD_ZMM", true) {
            use core::arch::x86_64::*;
            const _: () = assert!(std::mem::size_of::<F>() == 16);
            let tp: Vec<crate::zc::SendPtr<F>> = (0..ncl).map(|ci| crate::zc::SendPtr(tables[ci][toff[ci]..].as_ptr() as *mut F)).collect();
            let tp = &tp;
            for k in 0..geom.nsub {
                let o = &mut out[k * nblk * H..(k + 1) * nblk * H];
                o.par_chunks_mut(H * 256).enumerate().for_each(|(c, oc)| {
                    for (i, ob) in oc.chunks_exact_mut(H).enumerate() {
                        let blk = c * 256 + i;
                        // SAFETY: every index is below 16 * 256 entries of 4 cells (64 bytes) inside the table; `ob` is 4 cells
                        unsafe {
                            let (mut a0, mut a1) = (_mm512_setzero_si512(), _mm512_setzero_si512());
                            for (ci, cl) in kernel.claims.iter().enumerate() {
                                let e = cl.eq_k[k] * cl.eq_i[blk];
                                let tb = tp[ci].0 as *const u8;
                                for j in 0..8 {
                                    let b0 = ((e.lo >> (8 * j)) & 255) as usize;
                                    let b1 = ((e.hi >> (8 * j)) & 255) as usize;
                                    a0 = _mm512_xor_si512(a0, _mm512_loadu_si512(tb.add((j * 256 + b0) * 64) as *const _));
                                    a1 = _mm512_xor_si512(a1, _mm512_loadu_si512(tb.add(((j + 8) * 256 + b1) * 64) as *const _));
                                }
                            }
                            _mm512_storeu_si512(ob.as_mut_ptr() as *mut _, _mm512_xor_si512(a0, a1));
                        }
                    }
                });
            }
            return;
        }
        for k in 0..geom.nsub {
            let o = &mut out[k * nblk * H..(k + 1) * nblk * H];
            o.par_chunks_mut(H).enumerate().with_min_len(256).for_each(|(blk, ob)| {
                let mut acc = [F::ZERO; H];
                for (ci, cl) in kernel.claims.iter().enumerate() {
                    let e = cl.eq_k[k] * cl.eq_i[blk];
                    let (lo, hi) = (e.lo.to_le_bytes(), e.hi.to_le_bytes());
                    for j in 0..16 {
                        let byte = if j < 8 { lo[j] } else { hi[j - 8] } as usize;
                        for h in 0..H { acc[h] = xor(acc[h], tables[ci][toff[ci] + (j * 256 + byte) * H + h]); }
                    }
                }
                ob.copy_from_slice(&acc);
            });
        }
        return;
    }
    #[allow(unreachable_code)]
    let mut es = vec![F::ZERO; ncl];
    for k in 0..geom.nsub {
        let o = &mut out[k * nblk * H..(k + 1) * nblk * H];
        for blk in 0..nblk {
            for (ci, cl) in kernel.claims.iter().enumerate() { es[ci] = cl.eq_k[k] * cl.eq_i[blk]; }
            #[cfg(target_arch = "aarch64")]
            {
                use core::arch::aarch64::*;
                // SAFETY: table indices are < 16 * 256 * H cells; `o` holds H cells per block; F128 is two u64.
                unsafe {
                    let mut acc = [vdupq_n_u64(0); H];
                    for ci in 0..ncl {
                        let e = es[ci];
                        let (lo, hi) = (e.lo.to_le_bytes(), e.hi.to_le_bytes());
                        let tp = tables[ci].as_ptr() as *const u64;
                        for j in 0..16 {
                            let byte = if j < 8 { lo[j] } else { hi[j - 8] } as usize;
                            let base = tp.add((j * 256 + byte) * H * 2);
                            for h in 0..H { acc[h] = veorq_u64(acc[h], vld1q_u64(base.add(2 * h))); }
                        }
                    }
                    let op = o.as_mut_ptr().add(blk * H) as *mut u64;
                    for h in 0..H { vst1q_u64(op.add(2 * h), acc[h]); }
                }
            }
            #[cfg(not(target_arch = "aarch64"))]
            {
                let mut acc = [F::ZERO; H];
                for ci in 0..ncl {
                    let e = es[ci];
                    let (lo, hi) = (e.lo.to_le_bytes(), e.hi.to_le_bytes());
                    for j in 0..16 {
                        let byte = if j < 8 { lo[j] } else { hi[j - 8] } as usize;
                        for h in 0..H { acc[h] = xor(acc[h], tables[ci][(j * 256 + byte) * H + h]); }
                    }
                }
                for h in 0..H { o[blk * H + h] = acc[h]; }
            }
        }
    }
}

pub struct Stage0Out {
    /// folded witness `v` (`K0` entries: body, pad images, carried)
    pub v: Vec<F>,
    /// folded kernel `k'` (`K0` entries, zero on pads)
    pub kfold: Vec<F>,
    pub theta: Vec<F>,
}

/// Level-0 stage. `msg` is the level-0 message (`K0 x m0`, row-major: body rows, then pad rows, then carried rows). `ask(round, c0, c2)`
/// receives the masked message of round `round` (0-based) and returns the challenge. Phase timings are appended to `tm`.
pub fn stage0(shape: &OpenShape, msg: &[F], msg_tail: &[F], kernel: &L0Kernel, mask: &StageMask, ask: &mut dyn FnMut(usize, F, F) -> F, tm: &mut Vec<(String, f64)>) -> Stage0Out {
    let l0 = &shape.levels[0];
    let (m0, mu, geom) = (l0.m(), l0.mu, shape.geom);
    let k0 = l0.k();
    // the level-0 message is `msg || msg_tail`; the carried rows (and everything from row `split`) may live in the tail
    assert_eq!(msg.len() + msg_tail.len(), k0 * m0);
    assert!(msg.len() % m0 == 0);
    let split = msg.len() / m0;
    assert!(kernel.carried.len() == l0.c * m0);
    let t = Instant::now();
    let reuse_maps = std::env::var("ZC_L0_MAP_REUSE").map(|v| v != "0").unwrap_or(false);
    let factored = std::env::var("ZC_L0_FACTORED").map(|v| v != "0").unwrap_or(false);
    let (gm, lane_maps, mut stats_stage) = if factored {
        let maps = l0_lane_maps(m0, kernel);
        let stats = l0_factored_stage(m0, kernel, &maps);
        (Vec::new(), None, Some(stats))
    } else if reuse_maps {
        let (gm, maps) = l0_gram_with_lane_maps(m0, kernel);
        (gm, Some(maps), None)
    } else { (l0_gram(m0, kernel), None, None) };
    tm.push(((if factored { "L0 factored Gram setup" } else { "L0 Gram matrices" }).to_string(), t.elapsed().as_secs_f64()));
    crate::zc::um("Gram matrices (lane maps + 32 x 32 Gram per claim)");

    let t = Instant::now();
    let car0 = l0.carried_at();
    let carried_rows: Vec<F> = if msg_tail.is_empty() { msg[car0 * m0..k0 * m0].to_vec() } else { assert!(car0 >= split); msg_tail[(car0 - split) * m0..(k0 - split) * m0].to_vec() };
    let mut dense = if l0.c > 0 { Some(DenseStage::new(carried_rows, kernel.carried.clone(), l0.c, m0)) } else { None };
    let mut theta: Vec<F> = Vec::with_capacity(mu);
    for r in 0..mu {
        let (mut c0, mut c2) = match &stats_stage {
            Some(s) => s.round_msg(), None => l0_round_msg(mu, m0, &gm, &theta),
        };
        if let Some(d) = &dense { let (a, b) = d.round_msg(); c0 = xor(c0, a); c2 = xor(c2, b); }
        let th = ask(r, xor(c0, mask.c0[r]), xor(c2, mask.c2[r]));
        if let Some(d) = &mut dense { d.fold(th); }
        if let Some(s) = &mut stats_stage { s.fold(th); }
        theta.push(th);
    }
    tm.push(("L0 round messages + challenges".to_string(), t.elapsed().as_secs_f64()));
    crate::zc::um("round messages + challenges (5 rounds, from Gram)");

    let w: Vec<F> = (0..m0).map(|c| fold_weight(mu, c, &theta)).collect();
    let mut v = crate::zc::uninit_cells(k0);
    let mut kfold = crate::zc::uninit_cells(k0);
    let folded_maps = if reuse_maps { stats_stage.as_ref().map(|s| s.k.as_slice()) } else { None };
    // x86: the witness fold streams the whole level-0 message (memory-bound); the kernel fold is table work (compute-bound).
    // Run them side by side (ZC_L0_OVERLAP=0 restores the sequential order). Same values either way.
    let overlap = std::env::var("ZC_L0_OVERLAP").map(|x| x != "0").unwrap_or(true);
    let wit = |v: &mut [F]| {
        let (v_a, v_b) = v.split_at_mut(split);
        fold_rows_fixed_par(msg, m0, &w, v_a);
        fold_rows_fixed(msg_tail, m0, &w, v_b);
    };
    let ker = |kfold: &mut [F], dense: Option<DenseStage>| {
        kfold[l0.b..].fill(F::ZERO);
        l0_kernel_fold_body_with_maps(&geom, m0, kernel, &w, &mut kfold[..l0.b], lane_maps.as_deref(), folded_maps);
        if let Some(d) = dense { let (_, kc) = d.finish(); kfold[car0..].copy_from_slice(&kc); }
    };
    if overlap {
        let t = Instant::now();
        rayon::join(|| wit(&mut v), || ker(&mut kfold, dense));
        tm.push(("L0 witness fold (v) || folded kernel, overlapped".to_string(), t.elapsed().as_secs_f64()));
        crate::zc::um("witness fold || folded kernel (join)");
    } else {
        let t = Instant::now();
        wit(&mut v);
        tm.push(("L0 witness fold (v), K0 x m0 mul-adds".to_string(), t.elapsed().as_secs_f64()));
        let t = Instant::now();
        ker(&mut kfold, dense);
        tm.push(("L0 folded kernel (byte tables)".to_string(), t.elapsed().as_secs_f64()));
    }
    Stage0Out { v, kfold, theta }
}

// ---------------------------------------------------------------------------------------------------------------------------
// LAY-DP
// ---------------------------------------------------------------------------------------------------------------------------

/// Columns of level `nx` from the folded vector `v` of the previous level `pv` (INTERFACES section 6, reshape map). With
/// `B_(s-1) = top * 2^x` (`top` 3 or 1), body index `i = top_digit 2^x + col 2^(x-mu) + low` goes to column `col`, row
/// `top_digit 2^(x-mu) + low`; `rest[e] = v[B_(s-1) + e]` goes to column `e div C`, row `carried_at + e mod C`; fresh pads at `pad_at`
/// (`pads` is `kappa x m` row-major, `None` = zeros: the kernel); everything else zero. Returns `K x m`, row-major.
pub fn lay_dp(v: &[F], pv: &LevelShape, nx: &LevelShape, pads: Option<&[F]>) -> Vec<F> { lay_dp_add(v, None, pv, nx, pads) }

/// R8 back end: `lay_dp` of `v + add` (cellwise; `add` covers `v`), without first writing the sum: the kernel update's
/// `kvec += kp` pass and its layout pass become one.
pub fn lay_dp_add(v: &[F], add: Option<&[F]>, pv: &LevelShape, nx: &LevelShape, pads: Option<&[F]>) -> Vec<F> {
    if let Some(a) = add { assert!(a.len() >= v.len()); }
    let m = nx.m();
    let (b_prev, b, c, kappa) = (pv.b, nx.b, nx.c, nx.kappa);
    assert_eq!(b_prev, m * b);
    let top = if b_prev % 3 == 0 && (b_prev / 3).is_power_of_two() { 3 } else { 1 };
    let x2 = b_prev / top; // 2^x
    let sub = x2 / m; // 2^(x - mu)
    let k = nx.k();
    // x86 port: body rows [0, b) gathered in parallel (row R = td * sub + low holds v[td 2^x + col * sub + low] at column col);
    // the remaining rows (pads, carried) are zeroed, then filled below
    let mut out = crate::zc::uninit_cells(k * m);
    {
        use rayon::prelude::*;
        assert_eq!(top * sub, b);
        let (body, rest_rows) = out.split_at_mut(b * m);
        body.par_chunks_mut(m).enumerate().with_min_len(256).for_each(|(r, row)| {
            let base = (r / sub) * x2 + r % sub;
            match add {
                Some(a) => for col in 0..m { row[col] = xor(v[base + col * sub], a[base + col * sub]); },
                None => for col in 0..m { row[col] = v[base + col * sub]; },
            }
        });
        rest_rows.fill(F::ZERO);
    }
    if let Some(p) = pads {
        assert_eq!(p.len() * 1, kappa * m);
        let pa = nx.pad_at();
        out[pa * m..(pa + kappa) * m].copy_from_slice(p);
    }
    let rest = &v[b_prev..];
    let ca = nx.carried_at();
    for e in 0..rest.len().min(m * c) { out[(ca + e % c) * m + e / c] = match add { Some(a) => xor(rest[e], a[b_prev + e]), None => rest[e] }; }
    out
}

/// Standalone differential oracle, callable by the benchmark executable without
/// compiling unrelated historical test-only modules.
pub fn l0_map_reuse_selfcheck() {
    let mut rng = crate::qopen_code::QRand::from_seed([149; 32]);
    // Direct byte-table oracle independent of the optimized Gram/fold routing.
    // Every input basis bit plus dense random values exercises both u64 halves.
    let mut table_cases = 0;
    for lam in [vec![F::ZERO; 128], (0..128).map(beta).collect(), rng.vec(128)] {
        let table = LinearByteTable::new(&lam);
        let mut args: Vec<F> = (0..128).map(beta).collect();
        args.push(F::ZERO);
        args.push(F { lo: u64::MAX, hi: u64::MAX });
        args.extend(rng.vec(256));
        for y in args {
            assert_eq!(table.apply(y), apply_lam(&lam, y), "byte table vs scalar map");
            table_cases += 1;
        }
    }
    println!("L0 byte-map differential oracle: {table_cases} cases PASS (zero, identity and random maps)");
    let mut cases = 0;
    for hrows in [1usize, 2, 4, 8] {
        for m0 in [4usize, 32] {
            let geom = L0Geom { nsub: 3, log_blocks: 2, hrows };
            let claims: Vec<L0Claim> = (0..2).map(|_| {
                let mut cl = L0Claim {
                    lam: rng.vec(128), eq_lane: rng.vec(m0), eq_chi: rng.vec(hrows),
                    eq_i: rng.vec(geom.nblk()), eq_k: rng.vec(geom.nsub), s: rng.vec(m0 * 128),
                };
                // Include zero and unit map arguments, as well as general field values.
                cl.eq_i[0] = F::ZERO;
                cl.eq_i[1] = F::ONE;
                cl
            }).collect();
            let kernel = L0Kernel { claims, carried: Vec::new() };
            let (gm, maps) = l0_gram_with_lane_maps(m0, &kernel);
            let mu = m0.trailing_zeros() as usize;
            let mut stats = l0_factored_stage(m0, &kernel, &maps);
            let mut theta = Vec::new();
            for round in 0..mu {
                assert_eq!(stats.round_msg(), l0_round_msg(mu, m0, &gm, &theta),
                    "factorized message: hrows={hrows}, m0={m0}, round={round}");
                let th = if hrows == 1 && round == 0 { F::ZERO }
                    else if hrows == 2 && round == 0 { F::ONE } else { rng.f128() };
                theta.push(th);
                stats.fold(th);
            }
            let fw: Vec<F> = (0..m0).map(|l| fold_weight(mu, l, &theta)).collect();
            for (ci, map) in maps.iter().enumerate() { for t in 0..128 {
                let mut want = F::ZERO;
                for l in 0..m0 { want += fw[l] * map[l * 128 + t]; }
                assert_eq!(stats.k[ci * 128 + t], want, "factorized final map");
            } }
            let mut factored = vec![F::ZERO; geom.body_rows()];
            let mut factor_old = vec![F::ZERO; geom.body_rows()];
            l0_kernel_fold_body_with_maps(&geom, m0, &kernel, &fw, &mut factored, None, Some(&stats.k));
            l0_kernel_fold_body(&geom, m0, &kernel, &fw, &mut factor_old);
            assert_eq!(factored, factor_old, "factorized map reuse vs legacy");
            let mut w = rng.vec(m0);
            w[0] = F::ZERO;
            w[1] = F::ONE;
            let mut got = vec![F::ZERO; geom.body_rows()];
            let mut old = vec![F::ZERO; geom.body_rows()];
            l0_kernel_fold_body_with_maps(&geom, m0, &kernel, &w, &mut got, Some(&maps), None);
            l0_kernel_fold_body(&geom, m0, &kernel, &w, &mut old);
            assert_eq!(got, old, "map reuse vs legacy: hrows={hrows}, m0={m0}");
            let want: Vec<F> = (0..geom.body_rows()).map(|r| {
                let mut acc = F::ZERO;
                for l in 0..m0 {
                    acc += w[l] * l0_sigma_entry(&kernel, &geom, m0, r, l);
                }
                acc
            }).collect();
            assert_eq!(got, want, "map reuse vs scalar definition: hrows={hrows}, m0={m0}");
            cases += 1;
        }
    }
    println!("L0 map reuse differential oracle: {cases} shapes PASS (legacy and scalar definition; factorized round messages and final maps)");
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::qopen_code::QRand;
    use crate::qopen_params::OpenShape;

    #[test]
    fn mask_sums_to_zero_over_the_cube_and_coeffs_match_direct_formula() {
        // SM1: sum over {0,1}^mu of M_s(b) = 0 for every coin value; mask_eval == tail + sum_j s_j(th_j) prod_{l>j} th_l
        let mut r = QRand::from_seed([4; 32]);
        for mu in 1..=5usize {
            let coins = r.vec(2 * mu);
            let m = |x: &[F]| -> F {
                let mut tot = coins[2 * mu - 1];
                for j in 1..=mu {
                    let xj = x[j - 1];
                    let sj = if j == 1 { coins[0] * (xj * xj + xj) } else { coins[2 * j - 3] * xj + coins[2 * j - 2] * xj * xj };
                    let mut p = F::ONE;
                    for l in j + 1..=mu { p = p * x[l - 1]; }
                    tot += sj * p;
                }
                tot
            };
            let mut s = F::ZERO;
            for b in 0..1usize << mu { let x: Vec<F> = (0..mu).map(|j| if (b >> j) & 1 == 1 { F::ONE } else { F::ZERO }).collect(); s += m(&x); }
            assert_eq!(s, F::ZERO, "SM1 mu={mu}");
            let th = r.vec(mu);
            assert_eq!(mask_eval(mu, &coins, &th), m(&th), "mu={mu}");
        }
    }

    /// SM2/SM3: the masked round message (c0, c2) equals the coefficients of sum_{b} M_s(theta_{<j}, Y, b) + the unmasked polynomial,
    /// i.e. the sumcheck chain run on (c0, c2) with c1 := run + c2 ends at the stage polynomial's value M(theta) + <F_theta, K_theta>.
    #[test]
    fn dense_stage_chain_ends_at_stage_polynomial() {
        let mut r = QRand::from_seed([5; 32]);
        for &(rows, mu) in &[(7usize, 1usize), (10, 2), (5, 3), (9, 4)] {
            let m = 1usize << mu;
            let f = r.vec(rows * m);
            let k = r.vec(rows * m);
            let coins = r.vec(2 * mu);
            let mask = stage_mask(mu, &coins);
            let c = r.f128(); // hidden constant: enters the claim and the final value only through c * prod theta
            let st = DenseStage::new(f.clone(), k.clone(), rows, m);
            let claim = xor(dot(&f, &k), c); // sum over the cube of G = <F,K> + M + c X_1..X_mu
            let mut run = claim;
            let mut chain = |_: usize, c0: F, c2: F| -> F {
                let th = F { lo: 0x9e37_79b9_7f4a_7c15 ^ (c0.lo >> 3), hi: c2.hi ^ 0x1234_5678_9abc_def1 };
                let c1 = run + c2;
                run = c0 + c1 * th + c2 * th * th;
                th
            };
            let (v, kp, theta) = run_dense_stage(st, mu, &mask, &mut chain);
            let want = dot(&v, &kp) + mask_eval(mu, &coins, &theta) + c * theta.iter().fold(F::ONE, |a, &b| a * b);
            assert_eq!(run, want, "rows={rows} mu={mu}");
        }
    }

    pub fn toy_claim(shape: &OpenShape, r: &mut QRand, msg: &[F]) -> L0Claim {
        let g = shape.geom; let m0 = shape.m0();
        let mut cl = L0Claim { lam: r.vec(128), eq_lane: r.vec(m0), eq_chi: r.vec(g.hrows), eq_i: r.vec(g.nblk()), eq_k: r.vec(g.nsub), s: vec![] };
        cl.s = l0_stats_naive(&g, m0, msg, &cl);
        cl
    }

    fn toy_kernel(shape: &OpenShape, r: &mut QRand, msg: &[F], nclaims: usize) -> L0Kernel {
        let claims = (0..nclaims).map(|_| toy_claim(shape, r, msg)).collect();
        L0Kernel { claims, carried: r.vec(shape.levels[0].c * shape.m0()) }
    }

    /// Statistics route == dense route: messages, folded witness, folded kernel, for both reduced shapes (with and without carried rows).
    #[test]
    fn stage0_from_statistics_equals_dense_stage() {
        for shape in [OpenShape::reduced_a(), OpenShape::reduced_b()] {
            let mut r = QRand::from_seed([6; 32]);
            let l0 = &shape.levels[0]; let m0 = l0.m();
            let msg = r.vec(l0.k() * m0);
            let kernel = toy_kernel(&shape, &mut r, &msg, 2);
            // lane-bank statistic: definition == bit transpose of the four-Russians bit-slice pass
            for cl in &kernel.claims {
                let a = l0_stat_a_mfr(&shape.geom, m0, &msg, &l0_row_weights(cl, &shape.geom));
                assert_eq!(l0_s_from_a(m0, &a), cl.s);
            }
            // Gram matrix == sum_R M[R][l] sigma[R][l'] by the definition
            {
                let gm = l0_gram(m0, &kernel);
                for l in 0..m0 { for l2 in 0..m0 {
                    let mut want = F::ZERO;
                    for rr in 0..l0.b { want = xor(want, msg[rr * m0 + l] * l0_sigma_entry(&kernel, &shape.geom, m0, rr, l2)); }
                    assert_eq!(gm[l * m0 + l2], want, "Gram {l} {l2}");
                } }
            }
            let coins = r.vec(2 * l0.mu);
            let mask = stage_mask(l0.mu, &coins);
            let mut th_seq = vec![];
            let mut ask = |round: usize, c0: F, c2: F| -> F {
                let th = if round == 1 { F::ZERO } else { F { lo: c0.lo.rotate_left(7) ^ 0x55, hi: c2.hi.rotate_left(11) ^ round as u64 } };
                th_seq.push(th);
                th
            };
            let mut tm = vec![];
            let fast = stage0(&shape, &msg, &[], &kernel, &mask, &mut ask, &mut tm);
            // dense reference: dense kernel from the naive entries, same masks, same challenges (replayed)
            let k0 = l0.k();
            let mut kd = vec![F::ZERO; k0 * m0];
            for rr in 0..l0.b { for c in 0..m0 { kd[rr * m0 + c] = l0_sigma_entry(&kernel, &shape.geom, m0, rr, c); } }
            kd[(l0.b + l0.kappa) * m0..].copy_from_slice(&kernel.carried);
            let mut msgs_fast = vec![]; let mut msgs_dense = vec![];
            // record the fast messages by re-running with a recorder
            {
                let mut tm2 = vec![]; let mut i = 0usize;
                let mut rec = |round: usize, c0: F, c2: F| -> F { msgs_fast.push((c0, c2)); let th = th_seq[i]; i += 1; let _ = round; th };
                let again = stage0(&shape, &msg, &[], &kernel, &mask, &mut rec, &mut tm2);
                assert_eq!(again.v, fast.v);
            }
            let mut i = 0usize;
            let mut rec2 = |_: usize, c0: F, c2: F| -> F { msgs_dense.push((c0, c2)); let th = th_seq[i]; i += 1; th };
            let (v, kp, theta) = run_dense_stage(DenseStage::new(msg.clone(), kd, k0, m0), l0.mu, &mask, &mut rec2);
            assert_eq!(msgs_fast, msgs_dense, "{}: round messages", shape.name);
            assert_eq!(fast.theta, theta);
            assert_eq!(fast.v, v, "{}: folded witness", shape.name);
            assert_eq!(fast.kfold, kp, "{}: folded kernel", shape.name);
        }
    }

    #[test]
    fn bit_transpose_is_an_involution_and_matches_definition() {
        let mut r = QRand::from_seed([3; 32]);
        let x = r.vec(128);
        let y = bit_transpose(&x);
        assert_eq!(bit_transpose(&y), x);
        for v in 0..128 { let mut a = F::ZERO; for b in 0..128 { if bit(x[b], v) { a = xor(a, beta(b)); } } assert_eq!(a, y[v]); }
    }

    #[test]
    fn lay_dp_reshape_map_rule1_and_rule2() {
        let mut r = QRand::from_seed([7; 32]);
        for shape in [OpenShape::reduced_a(), OpenShape::reduced_c()] {
            for s in 1..shape.s() {
                let (pv, nx) = (&shape.levels[s - 1], &shape.levels[s]);
                let v = r.vec(pv.k());
                let pads = r.vec(nx.kappa * nx.m());
                let out = lay_dp(&v, pv, nx, Some(&pads));
                let m = nx.m();
                assert_eq!(out.len(), nx.k() * m);
                // every body entry appears exactly once; top digit stays in the row index, the column is the next mu bits
                let top = 3; let x2 = pv.b / top; let sub = x2 / m;
                for i in 0..pv.b { let (td, rem) = (i / x2, i % x2); assert_eq!(out[(td * sub + rem % sub) * m + rem / sub], v[i]); }
                for i in 0..nx.kappa { for c in 0..m { assert_eq!(out[(nx.pad_at() + i) * m + c], pads[i * m + c]); } }
                let rest = &v[pv.b..];
                for e in 0..rest.len() { assert_eq!(out[(nx.carried_at() + e % nx.c) * m + e / nx.c], rest[e]); }
                // rows outside body, carried and pads are zero (rule 2 gap rows)
                for row in 0..nx.k() {
                    let used = row < nx.b || (row >= nx.carried_at() && row < nx.carried_at() + nx.c) || (row >= nx.pad_at() && row < nx.pad_at() + nx.kappa);
                    if !used { assert!(out[row * m..(row + 1) * m].iter().all(|x| x.is_zero())); }
                }
                let z = lay_dp(&v, pv, nx, None);
                for i in 0..nx.kappa * m { assert_eq!(z[nx.pad_at() * m + i], F::ZERO); }
            }
        }
    }
}
