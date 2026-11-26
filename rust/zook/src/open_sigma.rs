//! Lever 2, row "sigma1 + trace-dual link + masked-C": the level-0 kernel (operand) of the packed opening as a per-position
//! table kernel.  ORIGINAL code.  PROTOTYPE, UNPROVED (the packed protocol, the tight layout and the masked-C claim have no proof).
//!
//! Algebra (derived here from PACKING_STUDY section 2 and STEP1B section 2 item 3; [D] not proved): every claim that reaches the
//! level-0 oracle is K-linear on the committed cells with an operand that is an F2-linear map of the block tensor
//! `e_b = eq(r_blk, b)` (K = GF(2^128), b = block index): for the cell at position `p` (0..88) of block `b`
//!
//! ```text
//!   sigma1[b][p] = Phi1(x_p * e_b) + mu * Phi2(v_p * e_b)          (main bit-linear claim + masked-C claim, one batch)
//! ```
//!
//! with `x_p` the (public) position weight of cell p at the lincheck point, `v_p` the masked-C position weight (zero for p >= 82,
//! bit-level mask inside cell 81), `Phi1`, `Phi2` public F2-linear maps (trace-dual / ring-switch operands, 128 generators each).
//! For fixed p the whole right side is one F2-linear map of `e_b`, so it is given by 128 generators `g[p][t]` and
//! `sigma1[b][p] = XOR_{t : bit t of e_b} g[p][t]` -- no field multiplication per cell.  The dense generic route (what the
//! step-1c estimate charges) is 5 mul-adds per cell for sigma1+link and 1 for masked-C.
//!
//! The kernel is evaluated with byte tables laid out `[j][byte][p]` (16 byte positions x 256 values x P positions x 16 B = 5.8 MB
//! for P = 88): one block = 16 contiguous 1,408-byte table rows XORed together (16 loads + 8 EOR3 per cell, no multiplication).

use flock_core::field::F128;
use rayon::prelude::*;

/// Cells per tight block (T44: 2 rows of 44 columns).
pub const P: usize = 88;

#[inline]
pub fn f_xor(a: F128, b: F128) -> F128 { F128 { lo: a.lo ^ b.lo, hi: a.hi ^ b.hi } }

/// Apply an F2-linear map given by its 128 images of the polynomial-basis bits: `Phi(y) = XOR_{t set in y} gens[t]`.
pub fn apply_gens(gens: &[F128], y: F128) -> F128 {
    debug_assert_eq!(gens.len(), 128);
    let mut acc = F128::ZERO;
    for t in 0..64 { if (y.lo >> t) & 1 == 1 { acc = f_xor(acc, gens[t]); } }
    for t in 0..64 { if (y.hi >> t) & 1 == 1 { acc = f_xor(acc, gens[64 + t]); } }
    acc
}

/// Generators `g[p*128 + t] = Phi1(x_p * beta_t) + mu * Phi2(v_p * beta_t)` of the per-position map `e -> Phi1(x_p e) + mu Phi2(v_p e)`.
/// `phi1`, `phi2`: 128 generator images each; `x`, `v`: P position weights.  Cost: P * 128 * (2 mul + 2 table applications) = 0.7M mul-adds.
pub fn build_generators(phi1: &[F128], phi2: &[F128], x: &[F128], v: &[F128], mu: F128) -> Vec<F128> {
    assert!(phi1.len() == 128 && phi2.len() == 128 && x.len() == P && v.len() == P);
    let mut g = vec![F128::ZERO; P * 128];
    for p in 0..P {
        for t in 0..128 {
            let beta = if t < 64 { F128::new(1u64 << t, 0) } else { F128::new(0, 1u64 << (t - 64)) };
            g[p * 128 + t] = f_xor(apply_gens(phi1, x[p] * beta), mu * apply_gens(phi2, v[p] * beta));
        }
    }
    g
}

/// Byte tables `[j][byte][p]`.
pub struct SigmaTables {
    pub t: Vec<F128>,
}

impl SigmaTables {
    pub fn build(gens: &[F128]) -> Self {
        assert_eq!(gens.len(), P * 128);
        let mut t = vec![F128::ZERO; 16 * 256 * P];
        t.par_chunks_mut(256 * P).enumerate().for_each(|(j, tj)| {
            // tj[v * P + p]
            for bit in 0..8 {
                let half = 1usize << bit;
                for v in 0..half {
                    for p in 0..P {
                        let a = tj[v * P + p];
                        tj[(v + half) * P + p] = f_xor(a, gens[p * 128 + j * 8 + bit]);
                    }
                }
            }
        });
        SigmaTables { t }
    }
}

/// Reference: `sigma1[b][p]` for one block by the definition (bit loop over the generators).
pub fn sigma_block_naive(gens: &[F128], e: F128, out: &mut [F128]) {
    for p in 0..P { out[p] = apply_gens(&gens[p * 128..(p + 1) * 128], e); }
}

#[cfg(all(target_arch = "aarch64", target_feature = "neon"))]
#[inline(always)]
pub fn sigma_block(tab: &SigmaTables, e: F128, out: &mut [F128]) {
    use core::arch::aarch64::*;
    debug_assert!(out.len() >= P);
    let lo = e.lo.to_le_bytes();
    let hi = e.hi.to_le_bytes();
    let base = tab.t.as_ptr() as *const u8;
    let mut ptr = [core::ptr::null::<u8>(); 16];
    for j in 0..16 {
        let byte = if j < 8 { lo[j] } else { hi[j - 8] } as usize;
        // SAFETY: (j*256+byte)*P*16 + P*16 <= 16*256*P*16 bytes
        ptr[j] = unsafe { base.add((j * 256 + byte) * P * 16) };
    }
    let o = out.as_mut_ptr() as *mut u8;
    unsafe {
        for p in 0..P {
            let off = p * 16;
            let mut r = [vdupq_n_u64(0); 16];
            for j in 0..16 { r[j] = vld1q_u64(ptr[j].add(off) as *const u64); }
            #[cfg(target_feature = "sha3")]
            let acc = {
                let a0 = veor3q_u64(r[0], r[1], r[2]);
                let a1 = veor3q_u64(r[3], r[4], r[5]);
                let a2 = veor3q_u64(r[6], r[7], r[8]);
                let a3 = veor3q_u64(r[9], r[10], r[11]);
                let a4 = veor3q_u64(r[12], r[13], r[14]);
                let b0 = veor3q_u64(a0, a1, a2);
                let b1 = veor3q_u64(a3, a4, r[15]);
                veorq_u64(b0, b1)
            };
            #[cfg(not(target_feature = "sha3"))]
            let acc = {
                let mut a = r[0];
                for j in 1..16 { a = veorq_u64(a, r[j]); }
                a
            };
            vst1q_u64(o.add(off) as *mut u64, acc);
        }
    }
}

#[cfg(not(all(target_arch = "aarch64", target_feature = "neon")))]
#[inline(always)]
pub fn sigma_block(tab: &SigmaTables, e: F128, out: &mut [F128]) {
    let lo = e.lo.to_le_bytes();
    let hi = e.hi.to_le_bytes();
    for p in 0..P {
        let mut acc = F128::ZERO;
        for j in 0..16 {
            let byte = if j < 8 { lo[j] } else { hi[j - 8] } as usize;
            acc = f_xor(acc, tab.t[(j * 256 + byte) * P + p]);
        }
        out[p] = acc;
    }
}

/// L1-resident variant: 6-bit chunk tables for groups of 4 positions (one 64-byte output line).  Tables `[q][j][v][4]`,
/// `q < P/4 = 22`, `j < 22` chunks (11 per 64-bit half: ten 6-bit chunks and one 4-bit chunk), `v < 64`: 22 x 64 x 64 B = 90 KB per q.
pub const GQ: usize = P / 4;
pub const NCH: usize = 22;
pub struct SigmaTablesQ { pub t: Vec<F128> }

#[inline(always)]
fn chunk_of(e: F128, j: usize) -> usize {
    let (w, k) = if j < 11 { (e.lo, j) } else { (e.hi, j - 11) };
    ((w >> (6 * k)) & 63) as usize
}

impl SigmaTablesQ {
    pub fn build(gens: &[F128]) -> Self {
        assert_eq!(gens.len(), P * 128);
        let mut t = vec![F128::ZERO; GQ * NCH * 64 * 4];
        for q in 0..GQ { for j in 0..NCH {
            let nb = if j % 11 == 10 { 4 } else { 6 };
            let bit0 = if j < 11 { 6 * j } else { 64 + 6 * (j - 11) };
            for v in 0..(1usize << nb) {
                for c in 0..4 {
                    let mut acc = F128::ZERO;
                    for b in 0..nb { if (v >> b) & 1 == 1 { acc = f_xor(acc, gens[(4 * q + c) * 128 + bit0 + b]); } }
                    t[((q * NCH + j) * 64 + v) * 4 + c] = acc;
                }
            }
        } }
        SigmaTablesQ { t }
    }
}

/// Evaluate `out[b*P + 4q .. +4]` for one position group q and a range of blocks (L1-resident tables).
#[cfg(all(target_arch = "aarch64", target_feature = "neon"))]
pub fn sigma_group_q(tab: &SigmaTablesQ, q: usize, e: &[F128], out: &mut [F128], out_stride: usize) {
    use core::arch::aarch64::*;
    let tq = unsafe { (tab.t.as_ptr() as *const u8).add(q * NCH * 64 * 64) };
    for (b, &eb) in e.iter().enumerate() {
        unsafe {
            let z = vdupq_n_u64(0);
            let (mut s0, mut s1, mut s2) = ([z; 4], [z; 4], [z; 4]);
            macro_rules! ld { ($s:ident, $j:expr) => {{
                let p = tq.add(($j * 64 + chunk_of(eb, $j)) * 64) as *const u64;
                $s[0] = veorq_u64($s[0], vld1q_u64(p)); $s[1] = veorq_u64($s[1], vld1q_u64(p.add(2)));
                $s[2] = veorq_u64($s[2], vld1q_u64(p.add(4))); $s[3] = veorq_u64($s[3], vld1q_u64(p.add(6)));
            }}; }
            ld!(s0, 0); ld!(s1, 1); ld!(s2, 2); ld!(s0, 3); ld!(s1, 4); ld!(s2, 5); ld!(s0, 6); ld!(s1, 7); ld!(s2, 8);
            ld!(s0, 9); ld!(s1, 10); ld!(s2, 11); ld!(s0, 12); ld!(s1, 13); ld!(s2, 14); ld!(s0, 15); ld!(s1, 16); ld!(s2, 17);
            ld!(s0, 18); ld!(s1, 19); ld!(s2, 20); ld!(s0, 21);
            let a = [s0, s1, s2];
            let o = out.as_mut_ptr().add(b * out_stride + 4 * q) as *mut u64;
            for c in 0..4 { vst1q_u64(o.add(2 * c), veorq_u64(veorq_u64(a[0][c], a[1][c]), a[2][c])); }
        }
    }
}

#[cfg(not(all(target_arch = "aarch64", target_feature = "neon")))]
pub fn sigma_group_q(tab: &SigmaTablesQ, q: usize, e: &[F128], out: &mut [F128], out_stride: usize) {
    for (b, &eb) in e.iter().enumerate() {
        for c in 0..4 {
            let mut acc = F128::ZERO;
            for j in 0..NCH { acc = f_xor(acc, tab.t[((q * NCH + j) * 64 + chunk_of(eb, j)) * 4 + c]); }
            out[b * out_stride + 4 * q + c] = acc;
        }
    }
}

/// All blocks, position-group outer (tables stay in L1 for a whole pass).
pub fn sigma_all_q(tab: &SigmaTablesQ, e: &[F128], out: &mut [F128]) {
    assert_eq!(out.len(), e.len() * P);
    for q in 0..GQ { sigma_group_q(tab, q, e, out, P); }
}

/// Prefetch the 16 table rows block `e` will read (22 cache lines each) into L1/L2.
#[cfg(all(target_arch = "aarch64", target_feature = "neon"))]
#[inline(always)]
pub fn prefetch_rows(tab: &SigmaTables, e: F128) {
    let lo = e.lo.to_le_bytes();
    let hi = e.hi.to_le_bytes();
    let base = tab.t.as_ptr() as *const u8;
    for j in 0..16 {
        let byte = if j < 8 { lo[j] } else { hi[j - 8] } as usize;
        let r = unsafe { base.add((j * 256 + byte) * P * 16) };
        let mut off = 0;
        while off < P * 16 {
            unsafe { core::arch::asm!("prfm pldl1keep, [{0}]", in(reg) r.add(off), options(nostack, preserves_flags)); }
            off += 64;
        }
    }
}

/// All blocks with software prefetch of the rows of block b+D.
pub fn sigma_all_pf(tab: &SigmaTables, e: &[F128], out: &mut [F128], dist: usize) {
    assert_eq!(out.len(), e.len() * P);
    let n = e.len();
    for (b, o) in out.chunks_exact_mut(P).enumerate() {
        #[cfg(all(target_arch = "aarch64", target_feature = "neon"))]
        if b + dist < n { prefetch_rows(tab, e[b + dist]); }
        sigma_block(tab, e[b], o);
    }
}

/// All blocks, single thread: `out[b*P + p]`.
pub fn sigma_all(tab: &SigmaTables, e: &[F128], out: &mut [F128]) {
    assert_eq!(out.len(), e.len() * P);
    for (b, o) in out.chunks_exact_mut(P).enumerate() { sigma_block(tab, e[b], o); }
}

/// All blocks, rayon over block chunks (x86 / multi-thread structure; same output).
pub fn sigma_all_par(tab: &SigmaTables, e: &[F128], out: &mut [F128]) {
    assert_eq!(out.len(), e.len() * P);
    out.par_chunks_mut(P * 256).zip(e.par_chunks(256)).for_each(|(o, es)| {
        for (b, ob) in o.chunks_exact_mut(P).enumerate() { sigma_block(tab, es[b], ob); }
    });
}

/// Block tensor `e_b = eq(r, b)` for `b < 2^r.len()` (`r[0]` is the lowest bit), as the product table: `e[b] = prod_j (r_j if bit_j else 1+r_j)`.
pub fn eq_table(r: &[F128]) -> Vec<F128> {
    let mut e = vec![F128::ONE];
    for &rj in r {
        let one_minus = f_xor(F128::ONE, rj);
        let n = e.len();
        let mut ne = vec![F128::ZERO; 2 * n];
        for i in 0..n { ne[i] = e[i] * one_minus; ne[n + i] = e[i] * rj; }
        e = ne;
    }
    e
}

pub fn rand_f128(s: &mut u64) -> F128 {
    *s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
    let lo = *s ^ (*s >> 29);
    *s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
    F128 { lo, hi: *s ^ (*s >> 31) }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sigma_tables_equal_definition() {
        let mut s = 7u64;
        let phi1: Vec<F128> = (0..128).map(|_| rand_f128(&mut s)).collect();
        let phi2: Vec<F128> = (0..128).map(|_| rand_f128(&mut s)).collect();
        let x: Vec<F128> = (0..P).map(|_| rand_f128(&mut s)).collect();
        let mut v: Vec<F128> = (0..P).map(|_| rand_f128(&mut s)).collect();
        for p in 82..P { v[p] = F128::ZERO; } // masked-C weights vanish on the input rows
        let mu = rand_f128(&mut s);
        let gens = build_generators(&phi1, &phi2, &x, &v, mu);
        let tab = SigmaTables::build(&gens);
        for _ in 0..20 {
            let e = rand_f128(&mut s);
            let mut got = vec![F128::ZERO; P];
            sigma_block(&tab, e, &mut got);
            for p in 0..P {
                // the definition, with field multiplications
                let want = f_xor(apply_gens(&phi1, x[p] * e), mu * apply_gens(&phi2, v[p] * e));
                assert_eq!(got[p], want, "p={p}");
            }
            let mut naive = vec![F128::ZERO; P];
            sigma_block_naive(&gens, e, &mut naive);
            assert_eq!(naive, got);
        }
    }

    #[test]
    fn sigma_q_equals_byte_tables() {
        let mut s = 21u64;
        let gens: Vec<F128> = (0..P * 128).map(|_| rand_f128(&mut s)).collect();
        let tab = SigmaTables::build(&gens);
        let tq = SigmaTablesQ::build(&gens);
        let e = eq_table(&(0..9).map(|_| rand_f128(&mut s)).collect::<Vec<_>>());
        let mut a = vec![F128::ZERO; e.len() * P];
        let mut b = vec![F128::ZERO; e.len() * P];
        sigma_all(&tab, &e, &mut a);
        sigma_all_q(&tq, &e, &mut b);
        assert_eq!(a, b);
    }

    #[test]
    fn sigma_all_and_par_agree() {
        let mut s = 11u64;
        let gens: Vec<F128> = (0..P * 128).map(|_| rand_f128(&mut s)).collect();
        let tab = SigmaTables::build(&gens);
        let e = eq_table(&(0..10).map(|_| rand_f128(&mut s)).collect::<Vec<_>>());
        let mut a = vec![F128::ZERO; e.len() * P];
        let mut b = vec![F128::ZERO; e.len() * P];
        sigma_all(&tab, &e, &mut a);
        sigma_all_par(&tab, &e, &mut b);
        assert_eq!(a, b);
        let mut one = vec![F128::ZERO; P];
        sigma_block_naive(&gens, e[777], &mut one);
        assert_eq!(&a[777 * P..778 * P], &one[..]);
    }
}
