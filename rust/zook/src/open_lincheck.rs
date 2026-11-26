//! Lever 2: the tight lincheck on the XOR DAG (58,922 gates, 10,416 carry rows; exported from `step1_circuit.py` by
//! `evidence/FLOCK_COMPARE/PROTO/lever2_export_dag.py`).  ORIGINAL code.  PROTOTYPE, UNPROVED (tight layout, packed protocol).
//!
//! Two parts, both prover side:
//!  * `fold_stripes`: the z-fold `z_vec[i] = sum_blk eq(x_outer, blk) * bit_i(z_blk)` on the lincheck stripe layout (8 blocks per byte:
//!    byte `i` of stripe `s` holds bit `i` of blocks `8s..8s+8`), one table lookup + XOR per (stripe, bit): `kb` = 11,264 bits per tight block.
//!    This is the same statistic the AB claim needs as bit-slice statistic A (OPENSIDE_DESIGN S0), so it is "free" for the open side.
//!  * `XorDag::adjoint`: the batched adjoint `comb[leaf] = sum_rows e_row (alpha dA_row/dleaf + dB_row/dleaf)` through the DAG
//!    (the `LincheckCircuit` fold semantics), the leaf of the constant column carries the public-offset coefficient.
use flock_core::field::F128;
use rayon::prelude::*;

#[inline]
fn xor(a: F128, b: F128) -> F128 { F128 { lo: a.lo ^ b.lo, hi: a.hi ^ b.hi } }

pub const NONE: u32 = u32::MAX;
pub const LEAVES: usize = 16384;
pub const CONST_LEAF: usize = 512;

pub struct XorDag {
    /// gate i has node id LEAVES + i
    pub gates: Vec<(u32, u32)>,
    /// (carry column, A wire node, B wire node)
    pub rows: Vec<(u32, u32, u32)>,
}

impl XorDag {
    pub fn parse(b: &[u8]) -> Self {
        let rd = |i: usize| u32::from_le_bytes(b[4 * i..4 * i + 4].try_into().unwrap());
        let (n, r) = (rd(0) as usize, rd(1) as usize);
        let gates = (0..n).map(|i| (rd(2 + 2 * i), rd(3 + 2 * i))).collect();
        let o = 2 + 2 * n;
        let rows = (0..r).map(|i| (rd(o + 3 * i), rd(o + 3 * i + 1), rd(o + 3 * i + 2))).collect();
        XorDag { gates, rows }
    }
    /// batched adjoint: `eq_row[i]` is the K weight of row i; returns the gradient on the 16384 leaves (const leaf = offset coefficient)
    pub fn adjoint(&self, eq_row: &[F128], alpha: F128, grad: &mut Vec<F128>) {
        assert_eq!(eq_row.len(), self.rows.len());
        grad.clear();
        grad.resize(LEAVES + self.gates.len(), F128::ZERO);
        for (&(_, a, b), &e) in self.rows.iter().zip(eq_row) {
            if a != NONE { grad[a as usize] = xor(grad[a as usize], alpha * e); }
            if b != NONE { grad[b as usize] = xor(grad[b as usize], e); }
        }
        for i in (0..self.gates.len()).rev() {
            let g = grad[LEAVES + i];
            if g.lo | g.hi != 0 {
                let (c1, c2) = self.gates[i];
                grad[c1 as usize] = xor(grad[c1 as usize], g);
                grad[c2 as usize] = xor(grad[c2 as usize], g);
            }
        }
        grad.truncate(LEAVES);
    }
    /// forward evaluation of all A and B wires on leaf bits (`leaf[col]` in {0,1})
    pub fn forward(&self, leaf: &[u8]) -> Vec<(u8, u8)> {
        let mut v = vec![0u8; LEAVES + self.gates.len()];
        v[..LEAVES].copy_from_slice(&leaf[..LEAVES]);
        for (i, &(c1, c2)) in self.gates.iter().enumerate() { v[LEAVES + i] = v[c1 as usize] ^ v[c2 as usize]; }
        self.rows.iter().map(|&(_, a, b)| (if a == NONE { 0 } else { v[a as usize] }, if b == NONE { 0 } else { v[b as usize] })).collect()
    }
}

/// `out[i] = sum_s table_s[z[s*kb + i]]`, table_s[b] = sum_{r in b} eq[8 s + r]; 8 stripes per accumulator touch (tiled).
pub fn fold_stripes(z: &[u8], kb: usize, eq: &[F128], out: &mut [F128]) { fold_stripes_t::<16>(z, kb, eq, out) }

/// tile of `T` stripes per accumulator touch
pub fn fold_stripes_t<const T: usize>(z: &[u8], kb: usize, eq: &[F128], out: &mut [F128]) {
    let ns = z.len() / kb;
    assert_eq!(z.len(), ns * kb); assert_eq!(eq.len(), 8 * ns); assert_eq!(out.len(), kb); assert!(ns % T == 0);
    let mut tabs = vec![F128::ZERO; T * 256];
    for s0 in (0..ns).step_by(T) {
        for t in 0..T {
            let e = &eq[8 * (s0 + t)..8 * (s0 + t) + 8];
            let tb = &mut tabs[t * 256..(t + 1) * 256];
            for v in 1..256usize { let lb = v.trailing_zeros() as usize; tb[v] = xor(tb[v & (v - 1)], e[lb]); }
        }
        let zs: Vec<&[u8]> = (0..T).map(|t| &z[(s0 + t) * kb..(s0 + t + 1) * kb]).collect();
        #[cfg(all(target_arch = "aarch64", target_feature = "neon"))]
        unsafe {
            use core::arch::aarch64::*;
            let tp = tabs.as_ptr() as *const u64;
            for i in 0..kb {
                let o = out.as_mut_ptr().add(i) as *mut u64;
                let mut a = vld1q_u64(o);
                let mut l = [vdupq_n_u64(0); T];
                for t in 0..T { l[t] = vld1q_u64(tp.add(2 * (t * 256 + *zs[t].get_unchecked(i) as usize))); }
                #[cfg(target_feature = "sha3")]
                { let mut t = 0; while t + 1 < T { a = veor3q_u64(a, l[t], l[t + 1]); t += 2; } if t < T { a = veorq_u64(a, l[t]); } }
                #[cfg(not(target_feature = "sha3"))]
                { for t in 0..T { a = veorq_u64(a, l[t]); } }
                vst1q_u64(o, a);
            }
        }
        #[cfg(not(all(target_arch = "aarch64", target_feature = "neon")))]
        for i in 0..kb {
            let mut a = out[i];
            for t in 0..T { a = xor(a, tabs[t * 256 + zs[t][i] as usize]); }
            out[i] = a;
        }
    }
}

/// rayon wrapper: contiguous stripe ranges per task with private accumulators, XOR-reduced (multi-thread structure).
pub fn fold_stripes_par(z: &[u8], kb: usize, eq: &[F128]) -> Vec<F128> {
    let ns = z.len() / kb;
    let per = (ns / rayon::current_num_threads().max(1) / 16).max(1) * 16;
    z.par_chunks(per * kb).zip(eq.par_chunks(8 * per)).map(|(zc, ec)| { let mut o = vec![F128::ZERO; kb]; fold_stripes(zc, kb, ec, &mut o); o })
        .reduce(|| vec![F128::ZERO; kb], |mut a, b| { for (x, y) in a.iter_mut().zip(b) { *x = xor(*x, y); } a })
}

#[inline(always)]
fn t8x8(mut x: u64) -> u64 {
    let t = (x ^ (x >> 7)) & 0x00AA00AA00AA00AA; x ^= t ^ (t << 7);
    let t = (x ^ (x >> 14)) & 0x0000CCCC0000CCCC; x ^= t ^ (t << 14);
    let t = (x ^ (x >> 28)) & 0x00000000F0F0F0F0; x ^= t ^ (t << 28);
    x
}

/// block-major bytes (`nb` blocks x `bb` bytes) -> stripe layout (`nb/8` stripes x `8*bb` bytes): scalar reference transposition.
pub fn pack_stripes(blocks: &[u8], bb: usize, out: &mut [u8]) {
    let nb = blocks.len() / bb;
    assert!(nb % 8 == 0 && out.len() == blocks.len());
    out.par_chunks_mut(8 * bb).zip(blocks.par_chunks(8 * bb)).for_each(|(o, b8)| {
        for q in 0..bb {
            let mut x = 0u64;
            for r in 0..8 { x |= (b8[r * bb + q] as u64) << (8 * r); }
            o[8 * q..8 * q + 8].copy_from_slice(&t8x8(x).to_le_bytes());
        }
    });
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::open_stat::rand_f128;

    #[test]
    fn stripes_fold_equals_definition_and_pack_roundtrip() {
        let (bb, nb) = (11usize, 128usize);
        let mut s = 3u64;
        let blocks: Vec<u8> = (0..nb * bb).map(|_| { s = s.wrapping_mul(6364136223846793005).wrapping_add(1); (s >> 33) as u8 }).collect();
        let eq: Vec<F128> = (0..nb).map(|_| rand_f128(&mut s)).collect();
        let mut st = vec![0u8; blocks.len()];
        pack_stripes(&blocks, bb, &mut st);
        let mut got = vec![F128::ZERO; 8 * bb];
        fold_stripes(&st, 8 * bb, &eq, &mut got);
        for p in 0..8 * bb {
            let mut want = F128::ZERO;
            for b in 0..nb { if (blocks[b * bb + p / 8] >> (p % 8)) & 1 == 1 { want = xor(want, eq[b]); } }
            assert_eq!(got[p], want, "bit {p}");
        }
        assert_eq!(fold_stripes_par(&st, 8 * bb, &eq), got);
    }

    #[test]
    fn dag_adjoint_identity_and_counts() {
        let p = concat!(env!("CARGO_MANIFEST_DIR"), "/../../evidence/FLOCK_COMPARE/PROTO/lever2_tight_dag.bin");
        let Ok(b) = std::fs::read(p) else { eprintln!("dag file missing, skipped"); return };
        let d = XorDag::parse(&b);
        assert_eq!(d.gates.len(), 58_922);
        assert_eq!(d.rows.len(), 10_416);
        let mut s = 9u64;
        let eq: Vec<F128> = (0..d.rows.len()).map(|_| rand_f128(&mut s)).collect();
        let alpha = rand_f128(&mut s);
        let mut grad = vec![];
        d.adjoint(&eq, alpha, &mut grad);
        for _ in 0..3 {
            let leaf: Vec<u8> = (0..LEAVES).map(|_| { s = s.wrapping_mul(6364136223846793005).wrapping_add(1); ((s >> 40) & 1) as u8 }).collect();
            let ab = d.forward(&leaf);
            let mut lhs = F128::ZERO;
            for (i, &(a, bb)) in ab.iter().enumerate() {
                if a == 1 { lhs = xor(lhs, alpha * eq[i]); }
                if bb == 1 { lhs = xor(lhs, eq[i]); }
            }
            let mut rhs = F128::ZERO;
            for c in 0..LEAVES { if leaf[c] == 1 { rhs = xor(rhs, grad[c]); } }
            assert_eq!(lhs, rhs);
        }
    }
}
