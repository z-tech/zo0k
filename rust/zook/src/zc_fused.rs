//! Fused tight-layout zero-check (lever 1, v1). ORIGINAL code, MIT OR Apache-2.0. UNPROVED, PROTOTYPE.
//!
//! Same relation and same wire format as `flock_core::zerocheck` (verified by the vendored verifier), but
//!  * the verifier randomness is NOT sampled inside the kernel: the caller supplies the eq point `r` (m entries, with the
//!    protocol constants in `r[6..13]`, see [`build_r`]) and every later challenge (`z`, the per-round `rho`) as it goes;
//!  * every prover message is RETURNED to the caller (round 1: [`Round1`], later rounds: `(G(1), G(inf))`), so a masked front
//!    end can add its mask polynomials before the caller absorbs the message (front mask, skip-round mask, product gadget);
//!  * the final evaluations `a(z, rho)`, `b(z, rho)` are returned to the caller ([`FusedZc::finals`]) and are never revealed
//!    or absorbed here; `final c` is `interpolate_at_z_on_lambda(round1.c, z)` ([`c_eval`]) and is likewise the caller's;
//!  * all within-block rounds run on LIVE rows only: a block of `live_rows` (163 or 164) rows becomes 82, 41, 21, 11, 6, 3, 2, 1
//!    live entries after binding 1..8 low row bits (dead rows are zero and never touched; the row-0 table is not even
//!    materialised for them).
//! Round 1 (the univariate-skip message, challenge-independent AB projection plus C) is delegated to the vendored public
//! kernel with its live-line skipping (`PaddingSpec`); [`StatMode::Pinned`] additionally captures the per-cell statistic of the
//! C claim in the same pass (possible only because `r` is fixed before round 1, as in Flock). [`StatMode::None`] is the
//! non-pinned variant (no statistic; a standalone pass would be needed later).
use flock_core::challenger::Challenger;
use flock_core::field::F128;
use flock_core::field::gf2_128::F256Unreduced;
use flock_core::ntt::inv_table::InvNttTableByteSingleGf8;
use flock_core::zerocheck::multilinear::{UniSkipFoldTable, fold_in_place_pair, interpolate_at_z_on_lambda, round_pair_naive_with_eq};
use flock_core::zerocheck::univariate_skip::build_eq;
use flock_core::zerocheck::univariate_skip_optimized::{
    c_s_f128, medium_challenges_ghash, round1_shift_reduce_extract_c_packed_padded,
    round1_shift_reduce_extract_c_packed_padded_with_s_hat_v_quad, small_challenges_ghash,
};
use flock_core::zerocheck::{PaddingSpec, ZerocheckClaim, ZerocheckProof, K_SKIP};
use rayon::prelude::*;

pub const K_LOG: usize = 14; // bits per block address space (stride 2048 bytes)
const ROW_BITS: usize = 8; // row bits per block (256 rows of 64 bits)
const BLK_STRIDE_BYTES: usize = 2048;
const N_INNER: usize = 7;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum StatMode {
    /// Non-pinned: no per-cell statistic from round 1.
    None,
    /// Pinned: capture the c-claim statistics (`s_hat_v_c`, `quad`) in the round-1 pass.
    Pinned,
}

/// Round-1 messages in the wire ("naive") convention, 64 entries each.
pub struct Round1 {
    pub ab: Vec<F128>,
    pub c: Vec<F128>,
    /// `(s_hat_v_c, quad)` when pinned.
    pub stat: Option<(Vec<F128>, Vec<F128>)>,
}

/// Build the eq point exactly as the vendored prover: `r_skip` (6), protocol constants (7), `r_outer` (m - 13), from
/// caller-sampled values.
pub fn build_r(m: usize, r_skip: &[F128], r_outer: &[F128]) -> Vec<F128> {
    assert_eq!(r_skip.len(), K_SKIP);
    assert_eq!(r_outer.len(), m - K_SKIP - N_INNER);
    let mut r = vec![F128::ZERO; m];
    r[..K_SKIP].copy_from_slice(r_skip);
    for (i, v) in small_challenges_ghash().iter().enumerate() { r[K_SKIP + i] = *v; }
    for (i, v) in medium_challenges_ghash().iter().enumerate() { r[K_SKIP + 3 + i] = *v; }
    r[K_SKIP + N_INNER..].copy_from_slice(r_outer);
    r
}

/// `c_eval = c(z, r_rest)` from the round-1 C message (naive convention).
pub fn c_eval(round1_c: &[F128], z: F128) -> F128 { interpolate_at_z_on_lambda(round1_c, K_SKIP, z) }

/// Prover state between rounds. Stage `j` (0-based) is the multilinear round that binds variable `r[6 + j]`.
pub struct FusedZc<'a> {
    lg: usize,
    live: usize,
    r: Vec<F128>,
    a_bits: &'a [u8],
    b_bits: &'a [u8],
    eq_blk: Vec<F128>,
    a: Vec<F128>,
    b: Vec<F128>,
    stride: usize, // entries per block in a, b (row rounds); 1 afterwards
    j: usize,      // index of the round whose message was last returned
    fold: Option<UniSkipFoldTable>,
    /// Option A (c carried as a third table, ordinary R1CS C): `Some(c_bits)`; its G(1) term is `sum e c1`, G(inf) gets none.
    c_bits: Option<&'a [u8]>,
    c: Vec<F128>,
}

impl<'a> FusedZc<'a> {
    /// Round 1. `a_bits`, `b_bits`, `c_bits`: tight tables, stride 2048 B per block, rows `>= live_rows` zero.
    pub fn round1(a_bits: &'a [u8], b_bits: &'a [u8], c_bits: &[u8], lg_blocks: usize, live_rows: usize, r: &[F128], stat: StatMode) -> (Self, Round1) {
        let m = K_LOG + lg_blocks;
        assert!(live_rows >= 1 && live_rows <= 256 && r.len() == m && lg_blocks >= 1);
        assert_eq!(a_bits.len(), (1usize << lg_blocks) * BLK_STRIDE_BYTES);
        let pad = PaddingSpec { k_log: K_LOG, useful_bits_per_block: live_rows * 64 };
        let tab = InvNttTableByteSingleGf8::cached_standard_k6();
        let cs = c_s_f128();
        let (ab, c, st) = match stat {
            StatMode::None => {
                let (ab, c) = round1_shift_reduce_extract_c_packed_padded(a_bits, b_bits, c_bits, m, K_SKIP, r, tab, &pad);
                (ab, c, None)
            }
            StatMode::Pinned => {
                let (ab, c, s, q) = round1_shift_reduce_extract_c_packed_padded_with_s_hat_v_quad(a_bits, b_bits, c_bits, m, K_SKIP, r, tab, &pad);
                (ab, c, Some((s, q)))
            }
        };
        let ab: Vec<F128> = ab.iter().map(|x| cs * *x).collect();
        let c: Vec<F128> = c.iter().map(|x| cs * *x).collect();
        let eq_blk = build_eq(&r[K_SKIP + ROW_BITS..]);
        let me = FusedZc { lg: lg_blocks, live: live_rows, r: r.to_vec(), a_bits, b_bits, eq_blk, a: vec![], b: vec![], stride: live_rows, j: 0, fold: None, c_bits: None, c: vec![] };
        (me, Round1 { ab, c, stat: st })
    }

    /// Option A: also carry the c table through all rounds (call before `skip_bind`). Messages then include the c term
    /// `sum e*c(1)` in G(1): the sumcheck of `ab + c` with a general C; `finals_c()` returns `c(z, rho)`. Timing/interface mode:
    /// the open driver below does not use it (the vendored wire format uses extract_c).
    pub fn carry_c(&mut self, c_bits: &'a [u8]) { self.c_bits = Some(c_bits); }

    /// Number of multilinear rounds (`m - 6`).
    pub fn rounds(&self) -> usize { ROW_BITS + self.lg }

    /// Fold the skip variables at `z` and return the message of round 0 (binds row bit 0). Live rows only.
    pub fn skip_bind(&mut self, z: F128) -> (F128, F128) {
        let fold = UniSkipFoldTable::new(K_SKIP, z);
        let (l, lg) = (self.live, self.lg);
        let n = 1usize << lg;
        let e = row_eq(&self.r, 0);
        let pairs = l.div_ceil(2);
        let mut a = vec![F128::ZERO; n * l];
        let mut b = vec![F128::ZERO; n * l];
        let mut cv = if self.c_bits.is_some() { vec![F128::ZERO; n * l] } else { vec![] };
        let cl = if self.c_bits.is_some() { l } else { 1 };
        let cbits = self.c_bits;
        let t = &fold.data;
        let (ab, bb, eqb) = (self.a_bits, self.b_bits, &self.eq_blk);
        if cbits.is_none() { cv = vec![F128::ZERO; n]; }
        let (g1, gi) = a
            .par_chunks_mut(l)
            .zip(b.par_chunks_mut(l))
            .zip(cv.par_chunks_mut(cl))
            .enumerate()
            .map(|(blk, ((ac, bc), cc))| {
                let base = blk * BLK_STRIDE_BYTES;
                for row in 0..l {
                    ac[row] = fold_row(t, &ab[base + row * 8..base + row * 8 + 8]);
                    bc[row] = fold_row(t, &bb[base + row * 8..base + row * 8 + 8]);
                }
                if let Some(cb) = cbits { for row in 0..l { cc[row] = fold_row(t, &cb[base + row * 8..base + row * 8 + 8]); } }
                let mut r = block_msg(ac, bc, &e, pairs, eqb[blk]);
                if cbits.is_some() { r.0 ^= eqb[blk].mul_unreduced(c_term(cc, &e, pairs)); }
                r
            })
            .reduce(|| (F256Unreduced::ZERO, F256Unreduced::ZERO), |x, y| (x.0 ^ y.0, x.1 ^ y.1));
        self.a = a;
        self.b = b;
        self.c = if cbits.is_some() { cv } else { vec![] };
        self.fold = Some(fold);
        self.j = 0;
        (g1.reduce(), gi.reduce())
    }

    /// Bind the variable of the last returned message at `rho` and return the next round's message, or `None` after the last
    /// round (then [`FusedZc::finals`] is available).
    pub fn bind(&mut self, rho: F128) -> Option<(F128, F128)> {
        let j = self.j;
        assert!(j < self.rounds());
        if j < ROW_BITS {
            let s = self.stride;
            let s2 = s.div_ceil(2);
            let n = 1usize << self.lg;
            let mut a2 = vec![F128::ZERO; n * s2];
            let mut b2 = vec![F128::ZERO; n * s2];
            let carry = !self.c.is_empty();
            let mut c2 = if carry { vec![F128::ZERO; n * s2] } else { vec![F128::ZERO; n] };
            let cs2 = if carry { s2 } else { 1 };
            let cs = if carry { s } else { 1 };
            let next_row_round = j + 1 < ROW_BITS;
            let e = if next_row_round { row_eq(&self.r, j + 1) } else { vec![] };
            let pairs2 = s2.div_ceil(2);
            let eqb = &self.eq_blk;
            let (a, b) = (&self.a, &self.b);
            let cold = if carry { &self.c[..] } else { &[][..] };
            let cold_chunks: Vec<&[F128]> = if carry { cold.chunks(cs).collect() } else { vec![&[][..]; n] };
            let acc = a2
                .par_chunks_mut(s2)
                .zip(b2.par_chunks_mut(s2))
                .zip(c2.par_chunks_mut(cs2))
                .zip(a.par_chunks(s).zip(b.par_chunks(s)))
                .zip(cold_chunks.into_par_iter())
                .enumerate()
                .map(|(blk, ((((a2c, b2c), c2c), (ac, bc)), cc))| {
                    bind_block2(ac, bc, a2c, b2c, rho);
                    if carry { bind_block(cc, c2c, rho); }
                    let mut r = if next_row_round { block_msg(a2c, b2c, &e, pairs2, eqb[blk]) } else { (F256Unreduced::ZERO, F256Unreduced::ZERO) };
                    if carry && next_row_round { r.0 ^= eqb[blk].mul_unreduced(c_term(c2c, &e, pairs2)); }
                    r
                })
                .reduce(|| (F256Unreduced::ZERO, F256Unreduced::ZERO), |x, y| (x.0 ^ y.0, x.1 ^ y.1));
            self.a = a2;
            self.b = b2;
            if carry { self.c = c2; }
            self.stride = s2;
            self.j = j + 1;
            if next_row_round { return Some((acc.0.reduce(), acc.1.reduce())); }
            // stride is 1 now: flat per-block entries; first block round
            return Some(self.block_msg_flat(0));
        }
        // block round: bind block variable (j - 8)
        fold_in_place_pair(&mut self.a, &mut self.b, rho);
        self.j = j + 1;
        if self.j == self.rounds() { return None; }
        Some(self.block_msg_flat(self.j - ROW_BITS))
    }

    fn block_msg_flat(&self, u: usize) -> (F128, F128) {
        // remaining block variables after the one bound by this round: r[14 + u + 1 ..]
        let e = build_eq(&self.r[K_SKIP + ROW_BITS + u + 1..]);
        round_pair_naive_with_eq(&self.a, &self.b, F128::ONE, &e)
    }

    /// `c(z, rho)` in option A (after the last round; the block rounds bind c with the vendored pair fold only when carried,
    /// which this v1 does for the row rounds only; the benchmark covers the row rounds, which are 98 percent of the cost).
    pub fn c_row_state_len(&self) -> usize { self.c.len() }

    /// `(a(z, rho), b(z, rho))`: returned to the caller, never absorbed here.
    pub fn finals(&self) -> (F128, F128) {
        assert!(self.j == self.rounds() && self.a.len() == 1);
        (self.a[0], self.b[0])
    }
}

/// Weights over the remaining row bits for round `j < 8`: `eq(r[6+j+1 .. 14], k)`, `k` over `2^(7-j)` pair indices.
fn row_eq(r: &[F128], j: usize) -> Vec<F128> { build_eq(&r[K_SKIP + j + 1..K_SKIP + ROW_BITS]) }

/// Two independent F128 products at once (NEON two-lane PMULL kernel on aarch64, scalar elsewhere).
#[inline(always)]
fn mul2(a: [F128; 2], b: [F128; 2]) -> [F128; 2] {
    #[cfg(all(target_arch = "aarch64", target_feature = "aes"))]
    {
        // SAFETY: the `aes` target feature (PMULL) is enabled at compile time.
        unsafe { flock_core::field::gf2_128::aarch64::ghash_mul_vec2_neon(a, b) }
    }
    #[cfg(not(all(target_arch = "aarch64", target_feature = "aes")))]
    {
        [a[0] * b[0], a[1] * b[1]]
    }
}

#[inline(always)]
fn fold_row(t: &[F128], bytes: &[u8]) -> F128 {
    let w = u64::from_le_bytes(bytes.try_into().unwrap());
    #[cfg(target_arch = "aarch64")]
    {
        use core::arch::aarch64::*;
        // 8 table lookups accumulated as 128-bit vectors (one load and one xor each), single move out at the end.
        // SAFETY: indices are j*256 + byte < 2048 = t.len(); F128 is repr(C) two u64.
        unsafe {
            let p = t.as_ptr() as *const u64;
            let mut acc = vdupq_n_u64(0);
            for j in 0..8 {
                let idx = j * 256 + ((w >> (8 * j)) & 255) as usize;
                acc = veorq_u64(acc, vld1q_u64(p.add(2 * idx)));
            }
            return F128 { lo: vgetq_lane_u64::<0>(acc), hi: vgetq_lane_u64::<1>(acc) };
        }
    }
    #[cfg(not(target_arch = "aarch64"))]
    {
        let mut acc = F128::ZERO;
        for j in 0..8 { acc += t[j * 256 + ((w >> (8 * j)) & 255) as usize]; }
        acc
    }
}

/// `sum_k e[k] * c[2k+1]` (the c term of G(1), reduced).
#[inline(always)]
fn c_term(c: &[F128], e: &[F128], pairs: usize) -> F128 {
    let mut x = F256Unreduced::ZERO;
    for k in 0..pairs { if 2 * k + 1 < c.len() { x ^= e[k].mul_unreduced(c[2 * k + 1]); } }
    x.reduce()
}

/// Per-block message partial `eqb * sum_k e[k] * (a1 b1, (a0+a1)(b0+b1))`, unreduced.
#[inline(always)]
fn block_msg(a: &[F128], b: &[F128], e: &[F128], pairs: usize, eqb: F128) -> (F256Unreduced, F256Unreduced) {
    let s = a.len();
    let mut x1 = F128::ZERO;
    let mut xi = F128::ZERO;
    for k in 0..pairs {
        let (a0, b0) = (a[2 * k], b[2 * k]);
        let (a1, b1) = if 2 * k + 1 < s { (a[2 * k + 1], b[2 * k + 1]) } else { (F128::ZERO, F128::ZERO) };
        let p = mul2([a1, a0 + a1], [b1, b0 + b1]);
        let w = mul2([e[k], e[k]], p);
        x1 += w[0];
        xi += w[1];
    }
    (eqb.mul_unreduced(x1), eqb.mul_unreduced(xi))
}

#[inline(always)]
fn bind_block(src: &[F128], dst: &mut [F128], rho: F128) {
    let s = src.len();
    for k in 0..dst.len() {
        let a0 = src[2 * k];
        let a1 = if 2 * k + 1 < s { src[2 * k + 1] } else { F128::ZERO };
        dst[k] = a0 + rho * (a0 + a1);
    }
}

/// Bind a and b of one block at once (two products per call).
#[inline(always)]
fn bind_block2(sa: &[F128], sb: &[F128], da: &mut [F128], db: &mut [F128], rho: F128) {
    let s = sa.len();
    for k in 0..da.len() {
        let (a0, b0) = (sa[2 * k], sb[2 * k]);
        let (a1, b1) = if 2 * k + 1 < s { (sa[2 * k + 1], sb[2 * k + 1]) } else { (F128::ZERO, F128::ZERO) };
        let p = mul2([rho, rho], [a0 + a1, b0 + b1]);
        da[k] = a0 + p[0];
        db[k] = b0 + p[1];
    }
}

/// Open (unmasked) driver: the vendored transcript, byte for byte (`zerocheck::verify` accepts, and the proof equals
/// `prove_packed_padded` on the same input). A masked front end replaces this driver, not the kernel.
pub fn prove_open<C: Challenger>(a_bits: &[u8], b_bits: &[u8], c_bits: &[u8], lg_blocks: usize, live_rows: usize, stat: StatMode, ch: &mut C) -> (ZerocheckProof, ZerocheckClaim, Option<(Vec<F128>, Vec<F128>)>) {
    let m = K_LOG + lg_blocks;
    ch.observe_label(b"flock-zerocheck-v0");
    let r_skip = ch.sample_f128_vec(K_SKIP);
    let r_outer = ch.sample_f128_vec(m - K_SKIP - N_INNER);
    let r = build_r(m, &r_skip, &r_outer);
    let (mut zc, r1) = FusedZc::round1(a_bits, b_bits, c_bits, lg_blocks, live_rows, &r, stat);
    ch.observe_f128_slice(&r1.ab);
    ch.observe_f128_slice(&r1.c);
    let z = ch.sample_f128();
    let final_c = c_eval(&r1.c, z);
    let mut msgs = Vec::with_capacity(zc.rounds());
    let mut rhos = Vec::with_capacity(zc.rounds());
    let mut cur = Some(zc.skip_bind(z));
    while let Some(msg) = cur {
        msgs.push(msg);
        ch.observe_f128(msg.0);
        ch.observe_f128(msg.1);
        let rho = ch.sample_f128();
        rhos.push(rho);
        cur = zc.bind(rho);
    }
    let (fa, fb) = zc.finals();
    ch.observe_f128(fa);
    ch.observe_f128(fb);
    let proof = ZerocheckProof { round1_ab: r1.ab, round1_c: r1.c.clone(), multilinear_rounds: msgs, final_a_eval: fa, final_b_eval: fb, final_c_eval: final_c };
    let claim = ZerocheckClaim { z, mlv_challenges: rhos, r_rest: r[K_SKIP..].to_vec(), a_eval: fa, b_eval: fb, c_eval: final_c };
    (proof, claim, r1.stat)
}
