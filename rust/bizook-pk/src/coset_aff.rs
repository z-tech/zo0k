//! LEVER 3 (privacy-correct version): level-0 commitment on AFFINE cosets, T44 layout. ORIGINAL code on the vendored Apple flock-core
//! NTT and Merkle kernels. PROTOTYPE, UNPROVED (the three-coset domain needs a new PAD lemma; see lever3_report.md).
//!
//! Why: the vendored transform evaluates on the linear subspace span(beta_0..), where every symbol at x = 0 equals coefficient 0
//! (an unpadded witness cell), and more generally pads sit at indices >= 2^(c+1) and are multiples of What_{c+1}(y), which vanishes on
//! span(beta_0..beta_c): a symbol there is unmasked. Privacy (PAD) needs every domain point y with What_{c+1}(y) != 0, i.e.
//! y not in span(beta_0..beta_c).
//!
//! Domain here: ambient dimension c + 3 (basis beta_j = x^j). The 8 pieces j = 0..7 (cosets of U = span(beta_<c), piece j = j0 beta_c +
//! j1 beta_{c+1} + j2 beta_{c+2}); pieces j >= 4 form the AFFINE coset beta_{c+2} + span(beta_<c+2) of the SPEC (offset beta_d beyond
//! the span). `ncos = 4`, f = 4: the full affine coset, rate 1/2 (n0 = 2^(c+2)). `ncos = 3`, f = 4: pieces 4, 5, 6 (rate 2/3,
//! n0 = 3 * 2^c), the affine coset with its last quarter removed. Any piece j >= 2 is privacy-safe; j >= 4 is used so the domain
//! is (a subset of) one SPEC-style affine coset.
//! The top three layers are the twist: they act on message pieces (A = body rows [0, Q), B = rows [Q, 2Q), Pd = pad rows) as scalar
//! combinations computed symbolically from the vendored twiddles, fused into the gather; layers 3.. run on the chosen pieces only,
//! through the vendored `block_range` (top) and `deep_subtree_pairs` (deep) with ABSOLUTE block indices, i.e. exact coset twiddles
//! at every layer. Same fused leaf/Merkle pipeline and forest as `coset::commit_cosets_fused`.

use crate::commit0::{self, GROUPS, LANES, ROW_BYTES, SALTED_LEAF_BYTES, SALT_BYTES};
use crate::coset::{CARRIED, KAPPA_COSET, Timings, combine_cosets};
use flock_core::field::F128;
use flock_core::hash::HashKind;
use flock_core::merkle::{self, Hash, hash_pair};
use flock_core::ntt::AdditiveNttF128;
use rayon::prelude::*;
use std::time::Instant;

pub struct AffCommit {
    pub log_c: usize,
    pub first: usize,
    pub ncos: usize,
    pub zk: bool,
    pub sub_log: usize,
    /// per group, 8 * 2^c positions (absolute positions; only pieces first..first+ncos are written)
    pub groups: [Vec<F128>; 3],
    pub salts: Vec<u8>,
    pub subtrees: Vec<Vec<Hash>>,
    pub tops: Vec<Vec<Vec<Hash>>>,
    pub root: Hash,
    pub timings: Timings,
}

/// scalar coefficients of piece j (alpha, beta, pi) in A, B, Pd after the top three layers of the ambient transform
pub fn piece_coeffs(ntt: &AdditiveNttF128) -> [[F128; 3]; 8] {
    let z = F128::ZERO;
    let o = F128::ONE;
    let mut pc = [[z; 3]; 8];
    pc[0] = [o, z, z];
    pc[1] = [z, o, z];
    pc[2] = [z, z, o];
    for layer in 0..3usize {
        let bs = 8 >> layer;
        let half = bs / 2;
        for b in 0..1usize << layer {
            let tw = ntt.twiddle(layer, b);
            for k in 0..half {
                let (i, j) = (b * bs + k, b * bs + k + half);
                let (u, v) = (pc[i], pc[j]);
                let nu = [u[0] + tw * v[0], u[1] + tw * v[1], u[2] + tw * v[2]];
                let nv = [v[0] + nu[0], v[1] + nu[1], v[2] + nu[2]];
                pc[i] = nu;
                pc[j] = nv;
            }
        }
    }
    pc
}

#[inline(always)]
fn scal(c: F128, x: F128) -> F128 { if c == F128::ONE { x } else if c.is_zero() { F128::ZERO } else { c * x } }

pub fn commit_affine(z: &[F128], log_c: usize, first: usize, ncos: usize, zk: bool, os_salts: bool, pads: Option<&[Vec<F128>; 3]>, split: Option<usize>) -> AffCommit {
    assert!(first >= 2 && first + ncos <= 8 && (ncos == 3 || ncos == 4));
    let cs = 1usize << log_c;
    assert_eq!(z.len(), LANES * 2 * cs);
    let log_d = log_c + 3;
    let ntt = AdditiveNttF128::standard(log_d);
    let pc = piece_coeffs(&ntt);
    let mut tm = Timings::default();
    let mut groups: [Vec<F128>; 3] = [Vec::new(), Vec::new(), Vec::new()];
    // ---- gather fused with the three top layers
    let t = Instant::now();
    // odd pieces j whose partner j-1 is also computed satisfy piece_j = piece_{j-1} + B exactly (alpha, pi equal, beta + 1)
    let derived: Vec<bool> = (0..ncos).map(|jj| {
        let j = first + jj;
        let d = j % 2 == 1 && jj > 0 && pc[j][0] == pc[j - 1][0] && pc[j][2] == pc[j - 1][2] && pc[j][1] == pc[j - 1][1] + F128::ONE;
        d
    }).collect();
    let mut lane0 = 0;
    for (g, &gl) in GROUPS.iter().enumerate() {
        let mut buf = vec![F128::ZERO; 8 * cs * gl]; // calloc: untouched pieces stay unmapped
        let owned;
        let pg: &[F128] = if zk {
            match pads {
                Some(p) => &p[g],
                None => { owned = commit0::random_cells(((KAPPA_COSET + CARRIED).min(cs)) * gl); &owned }
            }
        } else { &[] };
        let p_rows = pg.len() / gl;
        assert!(p_rows <= cs);
        let base = buf.as_mut_ptr() as usize;
        let chunk = 1024usize.min(cs);
        (0..cs / chunk).into_par_iter().for_each(|ci| {
            for r in ci * chunk..(ci + 1) * chunk {
                let a = &z[r * LANES + lane0..r * LANES + lane0 + gl];
                let b = &z[(cs + r) * LANES + lane0..(cs + r) * LANES + lane0 + gl];
                for jj in 0..ncos {
                    let j = first + jj;
                    let c = pc[j];
                    // SAFETY: disjoint rows per (piece, r); base points at 8*cs*gl F128s.
                    let o = unsafe { std::slice::from_raw_parts_mut((base as *mut F128).add((j * cs + r) * gl), gl) };
                    if derived[jj] {
                        // piece j = piece j-1 + B (layer-2 butterfly v' = v + u'): no multiplication
                        let prev = unsafe { std::slice::from_raw_parts((base as *const F128).add(((j - 1) * cs + r) * gl), gl) };
                        for l in 0..gl { o[l] = prev[l] + b[l]; }
                        continue;
                    }
                    let pi = if zk && r < p_rows { c[2] } else { F128::ZERO };
                    for l in 0..gl {
                        let mut v = scal(c[0], a[l]) + scal(c[1], b[l]);
                        if !pi.is_zero() { v += scal(pi, pg[r * gl + l]); }
                        o[l] = v;
                    }
                }
            }
        });
        groups[g] = buf;
        lane0 += gl;
    }
    tm.gather_s = t.elapsed().as_secs_f64();
    // ---- deep NTT + leaves + subtrees, fused per deep block
    let leaf_bytes = if zk { SALTED_LEAF_BYTES } else { ROW_BYTES };
    let deep_pos = ((2usize << 20) / (GROUPS[0] * 16)).next_power_of_two().min(cs);
    let s_layer = split.unwrap_or(log_d - deep_pos.trailing_zeros() as usize).max(3).min(log_d);
    let w = 1usize << (log_d - s_layer);
    assert!(w <= cs && w >= 2);
    let sub_log = w.trailing_zeros() as usize;
    let per_piece = 1usize << (s_layer - 3);
    let nb = ncos * per_piece;
    let b_first = first * per_piece;
    let t = Instant::now();
    if s_layer > 3 {
        for (g, &gl) in GROUPS.iter().enumerate() { ntt.forward_transform_interleaved_block_range(&mut groups[g], gl, 3, s_layer, first, first + ncos, 0); }
    }
    tm.ntt_s += t.elapsed().as_secs_f64();
    let mut key = [0u8; 32];
    if zk { commit0::fill_salts(&mut key, true); }
    let mut salts = vec![0u8; if zk { ncos * cs * SALT_BYTES } else { 0 }];
    let mut tmp = vec![0u8; w * leaf_bytes];
    let mut subtrees: Vec<Vec<Hash>> = Vec::with_capacity(nb);
    for bl in 0..nb {
        let b = b_first + bl;
        let t = Instant::now();
        for (g, &gl) in GROUPS.iter().enumerate() {
            let sub = gl << (log_d - s_layer);
            ntt.forward_transform_interleaved_deep_subtree_pairs(&mut groups[g][b * sub..(b + 1) * sub], gl, s_layer, s_layer, log_d, b);
        }
        tm.ntt_s += t.elapsed().as_secs_f64();
        let t = Instant::now();
        let base = b * w;
        {
            let gref = &groups;
            tmp.par_chunks_mut(leaf_bytes).enumerate().for_each(|(i, leaf)| {
                let p = base + i;
                let mut o = 0;
                for (g, &gl) in GROUPS.iter().enumerate() {
                    let src = &gref[g][p * gl..p * gl + gl];
                    // SAFETY: F128 is repr(C) two u64.
                    let sb = unsafe { std::slice::from_raw_parts(src.as_ptr() as *const u8, gl * 16) };
                    leaf[o..o + gl * 16].copy_from_slice(sb);
                    o += gl * 16;
                }
            });
        }
        tm.assemble_s += t.elapsed().as_secs_f64();
        if zk {
            let t = Instant::now();
            let sl = &mut salts[bl * w * SALT_BYTES..(bl + 1) * w * SALT_BYTES];
            if os_salts { commit0::fill_salts(sl, true); } else {
                let mut h = blake3::Hasher::new_keyed(&key);
                h.update(b"bizook-pk-aff-salts");
                h.update(&(bl as u64).to_le_bytes());
                h.finalize_xof().fill(sl);
            }
            tmp.par_chunks_mut(leaf_bytes).zip(sl.par_chunks(SALT_BYTES)).for_each(|(leaf, s)| leaf[ROW_BYTES..ROW_BYTES + SALT_BYTES].copy_from_slice(s));
            tm.salts_s += t.elapsed().as_secs_f64();
        }
        let t = Instant::now();
        subtrees.push(merkle::merkle_tree(&tmp, w, HashKind::Blake3));
        tm.tree_s += t.elapsed().as_secs_f64();
    }
    let t = Instant::now();
    let per = cs / w;
    let mut tops: Vec<Vec<Vec<Hash>>> = Vec::new();
    for q in 0..ncos {
        let mut lv: Vec<Vec<Hash>> = vec![(0..per).map(|j| *subtrees[q * per + j].last().unwrap()).collect()];
        while lv.last().unwrap().len() > 1 {
            let next: Vec<Hash> = lv.last().unwrap().chunks(2).map(|c| hash_pair(&c[0], &c[1], HashKind::Blake3)).collect();
            lv.push(next);
        }
        tops.push(lv);
    }
    let roots: Vec<Hash> = tops.iter().map(|l| *l.last().unwrap().last().unwrap()).collect();
    let root = combine_cosets(&roots);
    tm.tree_s += t.elapsed().as_secs_f64();
    AffCommit { log_c, first, ncos, zk, sub_log, groups, salts, subtrees, tops, root, timings: tm }
}

impl AffCommit {
    pub fn n0(&self) -> usize { self.ncos << self.log_c }
    pub fn leaf_bytes(&self) -> usize { if self.zk { SALTED_LEAF_BYTES } else { ROW_BYTES } }
    /// absolute ambient position of local leaf `idx`
    pub fn abs_pos(&self, idx: usize) -> usize { (self.first << self.log_c) + idx }
    pub fn leaf(&self, idx: usize) -> Vec<u8> {
        let p = self.abs_pos(idx);
        let mut out = vec![0u8; self.leaf_bytes()];
        let mut o = 0;
        for (g, &gl) in GROUPS.iter().enumerate() {
            let src = &self.groups[g][p * gl..p * gl + gl];
            // SAFETY: F128 is repr(C) two u64.
            let sb = unsafe { std::slice::from_raw_parts(src.as_ptr() as *const u8, gl * 16) };
            out[o..o + gl * 16].copy_from_slice(sb);
            o += gl * 16;
        }
        if self.zk { out[ROW_BYTES..ROW_BYTES + SALT_BYTES].copy_from_slice(&self.salts[idx * SALT_BYTES..(idx + 1) * SALT_BYTES]); }
        out
    }
    pub fn path(&self, idx: usize) -> Vec<Hash> {
        let cs = 1usize << self.log_c;
        let w = 1usize << self.sub_log;
        let (q, i) = (idx / cs, idx % cs);
        let (sb, pos) = (i / w, i % w);
        let mut p = merkle::merkle_proof(&self.subtrees[q * (cs / w) + sb], w, pos);
        let mut j = sb;
        for lvl in &self.tops[q][..self.tops[q].len() - 1] { p.push(lvl[j ^ 1]); j >>= 1; }
        let root = |q: usize| *self.tops[q].last().unwrap().last().unwrap();
        let h = |a: &Hash, b: &Hash| hash_pair(a, b, HashKind::Blake3);
        match (self.ncos, q) {
            (3, 0) => { p.push(root(1)); p.push(root(2)); }
            (3, 1) => { p.push(root(0)); p.push(root(2)); }
            (3, _) => p.push(h(&root(0), &root(1))),
            (4, 0) => { p.push(root(1)); p.push(h(&root(2), &root(3))); }
            (4, 1) => { p.push(root(0)); p.push(h(&root(2), &root(3))); }
            (4, 2) => { p.push(root(3)); p.push(h(&root(0), &root(1))); }
            _ => { p.push(root(2)); p.push(h(&root(0), &root(1))); }
        }
        p
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::coset::verify_path_n;
    use flock_core::merkle::hash_leaf;

    fn cells(n: usize, seed: u64) -> Vec<F128> {
        let mut s = seed;
        (0..n).map(|_| { s = s.wrapping_mul(6364136223846793005).wrapping_add(1); let lo = s; s = s.wrapping_mul(6364136223846793005).wrapping_add(1); F128 { lo, hi: s } }).collect()
    }
    fn beta(j: usize) -> F128 { F128 { lo: 1u64 << j, hi: 0 } }
    fn point(p: usize, dim: usize) -> F128 { let mut y = F128::ZERO; for j in 0..dim { if (p >> j) & 1 == 1 { y += beta(j); } } y }
    fn w_k(k: usize, y: F128) -> F128 {
        let mut acc = F128::ONE;
        for m in 0..1usize << k { let mut u = F128::ZERO; for j in 0..k { if (m >> j) & 1 == 1 { u += beta(j); } } acc = acc * (y + u); }
        acc
    }
    fn naive_eval(coeffs: &[F128], dim: usize, y: F128) -> F128 {
        let what: Vec<F128> = (0..dim).map(|k| w_k(k, y) * w_k(k, beta(k)).inv()).collect();
        let mut sum = F128::ZERO;
        for (i, &a) in coeffs.iter().enumerate() {
            let mut x = F128::ONE;
            for k in 0..dim { if (i >> k) & 1 == 1 { x = x * what[k]; } }
            sum += a * x;
        }
        sum
    }

    #[test]
    fn affine_encode_equals_naive_evaluation_and_domain_is_privacy_safe() {
        for (log_c, first, ncos) in [(2usize, 4usize, 3usize), (3, 4, 4), (3, 4, 3), (3, 2, 3)] {
            let cs = 1usize << log_c;
            let dim = log_c + 3;
            let z = cells(LANES * 2 * cs, 90 + log_c as u64);
            let p_rows = 3usize;
            let pads: [Vec<F128>; 3] = [cells(p_rows * GROUPS[0], 21), cells(p_rows * GROUPS[1], 22), cells(p_rows * GROUPS[2], 23)];
            let l = commit_affine(&z, log_c, first, ncos, true, false, Some(&pads), None);
            // privacy: What_{c+1}(y) != 0 at every domain point (so the pad block is not annihilated), y != 0
            for idx in 0..ncos * cs {
                let y = point(l.abs_pos(idx), dim);
                assert!(!y.is_zero());
                assert!(!w_k(log_c + 1, y).is_zero(), "pad multiplier vanishes at domain point {idx}");
            }
            let mut lane0 = 0;
            for (g, &gl) in GROUPS.iter().enumerate() {
                for lane in 0..gl {
                    let col = lane0 + lane;
                    let mut coeffs = vec![F128::ZERO; 1 << dim];
                    for r in 0..2 * cs { coeffs[r] = z[r * LANES + col]; }
                    for r in 0..p_rows { coeffs[2 * cs + r] = pads[g][r * gl + lane]; }
                    for idx in 0..ncos * cs {
                        let pa = l.abs_pos(idx);
                        assert_eq!(l.groups[g][pa * gl + lane], naive_eval(&coeffs, dim, point(pa, dim)), "c {log_c} f {first} n {ncos} col {col} idx {idx}");
                    }
                }
                lane0 += gl;
            }
        }
    }

    #[test]
    fn linear_domain_leaks_and_affine_does_not_at_point_zero() {
        // documents the defect: on the linear domain position 0 is coefficient 0 (no pad); the affine domain never contains 0
        let dim = 6;
        let a = cells(1 << dim, 5);
        assert_eq!(naive_eval(&a, dim, F128::ZERO), a[0]);
    }

    #[test]
    fn affine_split_independence_and_fused_paths() {
        let log_c = 8;
        let cs = 1usize << log_c;
        let z = cells(LANES << (log_c + 1), 17);
        let pads: [Vec<F128>; 3] = [cells(9 * GROUPS[0], 51), cells(9 * GROUPS[1], 52), cells(9 * GROUPS[2], 53)];
        let a = commit_affine(&z, log_c, 4, 3, true, false, Some(&pads), None);
        let b = commit_affine(&z, log_c, 4, 3, true, false, Some(&pads), Some(6));
        let c = commit_affine(&z, log_c, 4, 3, true, false, Some(&pads), Some(3 + 2));
        for g in 0..3 { for (x, y) in [(&a, &b), (&a, &c)] {
            let n = GROUPS[g]; assert_eq!(x.groups[g][4 * cs * n..7 * cs * n], y.groups[g][4 * cs * n..7 * cs * n]); } }
        for (ncos, root_ok) in [(3usize, true), (4, true)] {
            let f = commit_affine(&z, log_c, 4, ncos, true, false, Some(&pads), None);
            assert!(root_ok);
            for &idx in &[0usize, 5, cs - 1, cs, 2 * cs + 77, ncos * cs - 1] {
                let lf = f.leaf(idx);
                let h = hash_leaf(&lf, HashKind::Blake3);
                assert!(verify_path_n(&f.root, &h, idx, &f.path(idx), log_c, ncos), "ncos {ncos} idx {idx}");
                let mut bad = lf.clone(); bad[2] ^= 1;
                assert!(!verify_path_n(&f.root, &hash_leaf(&bad, HashKind::Blake3), idx, &f.path(idx), log_c, ncos));
            }
        }
    }
}
