//! LEVER 3 (SUBSPACE VERSION, NOT PRIVACY-CORRECT: it evaluates on span(beta_0..), so the symbol at x = 0 and every point of
//! span(beta_0..beta_c) is an unpadded coefficient combination; use `coset_aff` for the affine-coset version). Level-0 commitment on a union of three cosets (rate 2/3), T44 layout. ORIGINAL code on top of the vendored Apple flock-core
//! NTT and Merkle kernels. PROTOTYPE, UNPROVED (the code, the three-coset domain and its use in the packed protocol have no proof).
//!
//! Domain: the vendored additive NTT of size 2^(c+2) (c = log of the coset size, 18 for T44) evaluates on span(beta_0..beta_{c+1}),
//! which splits into four cosets Q0..Q3 of U = span(beta_0..beta_{c-1}), each of size 2^c (the four size-2^c blocks after the two top
//! NTT layers). The code is the restriction of the full RS code of length 4 * 2^c to Q0 u Q1 u Q2: length n0 = 3 * 2^c, message
//! length K0 = 2^(c+1) + pads (rate 2/3 + pads). The top two layers are the "twist": layer 0 only touches the pad rows (the message is
//! zero above the body), layer 1 is one vendored butterfly layer; then layers 2..c+2 run on blocks 0,1,2 only through the vendored
//! `forward_transform_interleaved_block_range` (made `pub`, the only vendor edit of this lever: `pub(crate)` -> `pub`).
//! Leaves: the 44 cells at one evaluation point (704 B) + 16 B salt + 48 B zero padding = 768 B, position p = coset * 2^c + index.
//! Merkle tree over the 3 * 2^c leaves: a forest of three perfect subtrees (one per coset) joined as root = H(H(r0, r1), r2)
//! (odd-node rule: the odd subtree root is promoted unchanged; paths have c + 2 siblings for cosets 0 and 1, c + 1 for coset 2).

use crate::commit0::{self, GROUPS, LANES, ROW_BYTES, SALTED_LEAF_BYTES, SALT_BYTES};
use flock_core::field::F128;
use flock_core::hash::HashKind;
use flock_core::merkle::{self, Hash, hash_pair};
use flock_core::ntt::AdditiveNttF128;
use rayon::prelude::*;
use std::time::Instant;

pub const KAPPA_COSET: usize = 393; // pad coefficients per column at rate 2/3 (lever3_profile.py: t0 = kappa0 = 393, lambda_q 103)
pub const CARRIED: usize = 1;

#[derive(Default, Clone, Copy, Debug)]
pub struct Timings {
    pub gather_s: f64,
    pub ntt_s: f64,
    pub assemble_s: f64,
    pub salts_s: f64,
    pub tree_s: f64,
}
impl Timings { pub fn total(&self) -> f64 { self.gather_s + self.ntt_s + self.assemble_s + self.salts_s + self.tree_s } }

pub struct CosetLevel0 {
    pub log_c: usize,
    pub zk: bool,
    /// per lane group, position-major, 4 * 2^c positions (positions of the 4th coset hold unused data)
    pub groups: [Vec<F128>; 3],
    /// leaf bytes for the 3 * 2^c live positions
    pub leaves: Vec<u8>,
    pub leaf_bytes: usize,
    pub trees: [Vec<Hash>; 3],
    pub root: Hash,
    pub timings: Timings,
}

pub fn combine_roots(r: &[Hash; 3]) -> Hash { hash_pair(&hash_pair(&r[0], &r[1], HashKind::Blake3), &r[2], HashKind::Blake3) }

impl CosetLevel0 {
    pub fn coset_size(&self) -> usize { 1 << self.log_c }
    pub fn n0(&self) -> usize { 3 << self.log_c }
    /// authentication path of leaf `idx` (< 3 * 2^c): subtree siblings then top siblings
    pub fn path(&self, idx: usize) -> Vec<Hash> {
        let cs = self.coset_size();
        let (q, i) = (idx / cs, idx % cs);
        let mut p = merkle::merkle_proof(&self.trees[q], cs, i);
        let roots = [*self.trees[0].last().unwrap(), *self.trees[1].last().unwrap(), *self.trees[2].last().unwrap()];
        match q {
            0 => { p.push(roots[1]); p.push(roots[2]); }
            1 => { p.push(roots[0]); p.push(roots[2]); }
            _ => p.push(hash_pair(&roots[0], &roots[1], HashKind::Blake3)),
        }
        p
    }
    pub fn leaf(&self, idx: usize) -> &[u8] { &self.leaves[idx * self.leaf_bytes..(idx + 1) * self.leaf_bytes] }
}

/// Verify a path of the three-coset forest: `log_c` subtree siblings, then 2 (cosets 0, 1) or 1 (coset 2) top siblings.
pub fn verify_path(root: &Hash, leaf_hash: &Hash, idx: usize, path: &[Hash], log_c: usize) -> bool {
    let cs = 1usize << log_c;
    if idx >= 3 * cs { return false; }
    let q = idx / cs;
    if path.len() != log_c + if q == 2 { 1 } else { 2 } { return false; }
    let mut acc = *leaf_hash;
    let mut i = idx % cs;
    for s in &path[..log_c] {
        acc = if i & 1 == 0 { hash_pair(&acc, s, HashKind::Blake3) } else { hash_pair(s, &acc, HashKind::Blake3) };
        i >>= 1;
    }
    let top = &path[log_c..];
    let r = match q {
        0 => hash_pair(&hash_pair(&acc, &top[0], HashKind::Blake3), &top[1], HashKind::Blake3),
        1 => hash_pair(&hash_pair(&top[0], &acc, HashKind::Blake3), &top[1], HashKind::Blake3),
        _ => hash_pair(&top[0], &acc, HashKind::Blake3),
    };
    &r == root
}

/// Transform one lane group: `buf` holds 2^(c+2) positions x gl lanes; positions [0, 2^(c+1)) hold the message body and
/// [2^(c+1), 2^(c+2)) a copy of it (layer 0 already applied, pad rows included). Applies layer 1 and layers 2.. on cosets 0..2.
/// Layers 2.. of one lane group on cosets 0..2 (layer 0 and layer 1 are fused into the gather, see `commit_cosets_with`).
pub fn transform_group(ntt: &AdditiveNttF128, buf: &mut [F128], gl: usize, log_c: usize, split: Option<usize>) {
    let log_d = log_c + 2;
    debug_assert_eq!(buf.len(), gl << log_d);
    // cache-blocking layer: deep blocks of about 2 MiB
    let pos_bytes = gl * 16;
    let deep_pos = ((2usize << 20) / pos_bytes).next_power_of_two().min(1 << log_c);
    let s = split.unwrap_or(log_d - deep_pos.trailing_zeros() as usize).max(2).min(log_d);
    if s > 2 {
        ntt.forward_transform_interleaved_block_range(buf, gl, 2, s, 0, 3, 0);
    }
    let nb = 3usize << (s - 2); // layer-s blocks inside cosets 0..2
    let sub = gl << (log_d - s);
    for b in 0..nb {
        ntt.forward_transform_interleaved_deep_subtree_pairs(&mut buf[b * sub..(b + 1) * sub], gl, s, s, log_d, b);
    }
}

/// Commit to the 44 live columns of `z` (`44 * 2^(c+1)` cells, row-major rows of 44) at rate 2/3 on three cosets.
/// `pads`: per lane group, `p * gl` uniform pad cells (row-major), used as message coefficients 2^(c+1) .. 2^(c+1)+p (zk only).
pub fn commit_cosets_with(z: &[F128], log_c: usize, zk: bool, os_salts: bool, pads: Option<&[Vec<F128>; 3]>, split: Option<usize>) -> CosetLevel0 {
    let cs = 1usize << log_c;
    let b0 = 2 * cs;
    assert_eq!(z.len(), LANES * b0);
    let log_d = log_c + 2;
    let ntt = AdditiveNttF128::standard(log_d);
    let mut tm = Timings::default();
    let mut groups: [Vec<F128>; 3] = [Vec::new(), Vec::new(), Vec::new()];
    // ---- gather fused with layers 0 and 1 (twist). With the standard basis twiddle(0,0) = twiddle(1,0) = 0, so with message
    // halves A = rows [0, Q), B = rows [Q, 2Q) (Q = 2^c) and pad rows p_r added to A in the upper layer-0 half:
    //   coset 0: A     coset 1: A + B     coset 2: A + pad + t * B  (t = twiddle(1,1)); the 4th coset is never computed or touched.
    let t = Instant::now();
    assert!(ntt.twiddle(0, 0).is_zero() && ntt.twiddle(1, 0).is_zero());
    let t1 = ntt.twiddle(1, 1);
    let mut lane0 = 0;
    for (g, &gl) in GROUPS.iter().enumerate() {
        let mut buf = vec![F128::ZERO; 4 * cs * gl]; // calloc: the 4th quarter stays untouched
        {
            let (q0, rest) = buf.split_at_mut(cs * gl);
            let (q1, rest) = rest.split_at_mut(cs * gl);
            let q2 = &mut rest[..cs * gl];
            q0.par_chunks_mut(gl).zip(q1.par_chunks_mut(gl)).zip(q2.par_chunks_mut(gl)).enumerate().for_each(|(r, ((o0, o1), o2))| {
                let a = &z[r * LANES + lane0..r * LANES + lane0 + gl];
                let b = &z[(cs + r) * LANES + lane0..(cs + r) * LANES + lane0 + gl];
                for l in 0..gl {
                    o0[l] = a[l];
                    o1[l] = a[l] + b[l];
                    o2[l] = a[l] + t1 * b[l];
                }
            });
            if zk {
                let owned;
                let pg: &[F128] = match pads {
                    Some(p) => &p[g],
                    None => { owned = commit0::random_cells(((KAPPA_COSET + CARRIED).min(cs)) * gl); &owned }
                };
                let p_rows = pg.len() / gl;
                assert!(p_rows <= cs, "pad rows must fit in one coset block");
                for (o, v) in q2[..p_rows * gl].iter_mut().zip(pg) { *o += *v; }
            }
        }
        groups[g] = buf;
        lane0 += gl;
    }
    tm.gather_s = t.elapsed().as_secs_f64();
    // ---- transform
    let t = Instant::now();
    for (g, &gl) in GROUPS.iter().enumerate() {
        transform_group(&ntt, &mut groups[g], gl, log_c, split);
    }
    tm.ntt_s = t.elapsed().as_secs_f64();
    // ---- leaves for the 3 live cosets
    let n0 = 3 * cs;
    let leaf_bytes = if zk { SALTED_LEAF_BYTES } else { ROW_BYTES };
    let t = Instant::now();
    let mut leaves = vec![0u8; n0 * leaf_bytes];
    leaves.par_chunks_mut(leaf_bytes).enumerate().for_each(|(p, leaf)| {
        let mut o = 0;
        for (g, &gl) in GROUPS.iter().enumerate() {
            let src = &groups[g][p * gl..p * gl + gl];
            // SAFETY: F128 is repr(C) two u64.
            let sb = unsafe { std::slice::from_raw_parts(src.as_ptr() as *const u8, gl * 16) };
            leaf[o..o + gl * 16].copy_from_slice(sb);
            o += gl * 16;
        }
    });
    tm.assemble_s = t.elapsed().as_secs_f64();
    if zk {
        let t = Instant::now();
        let mut salts = vec![0u8; n0 * SALT_BYTES];
        commit0::fill_salts(&mut salts, os_salts);
        leaves.par_chunks_mut(leaf_bytes).zip(salts.par_chunks(SALT_BYTES)).for_each(|(leaf, s)| leaf[ROW_BYTES..ROW_BYTES + SALT_BYTES].copy_from_slice(s));
        tm.salts_s = t.elapsed().as_secs_f64();
    }
    // ---- Merkle forest
    let t = Instant::now();
    let tr = |q: usize| merkle::merkle_tree(&leaves[q * cs * leaf_bytes..(q + 1) * cs * leaf_bytes], cs, HashKind::Blake3);
    let trees = [tr(0), tr(1), tr(2)];
    let root = combine_roots(&[*trees[0].last().unwrap(), *trees[1].last().unwrap(), *trees[2].last().unwrap()]);
    tm.tree_s = t.elapsed().as_secs_f64();
    CosetLevel0 { log_c, zk, groups, leaves, leaf_bytes, trees, root, timings: tm }
}

pub fn commit_cosets(z: &[F128], log_c: usize, zk: bool, os_salts: bool) -> CosetLevel0 { commit_cosets_with(z, log_c, zk, os_salts, None, None) }

// ----------------------------------------------------------------------------------------------------------------------------
// Fused pipeline: the deep NTT layers of all three lane groups run per cache-resident deep block (positions [b W, (b+1) W)); the
// 768-byte leaves of that block are assembled into a small reused buffer and hashed into a depth-log2(W) subtree right away. The
// 604 MB leaf array is never materialized; leaves are regenerated from the codeword groups and the stored salts when opened.
// `ncos` = 3 (rate 2/3) or 4 (rate 1/2, the same pipeline for an apples-to-apples comparison, root = perfect tree).
// ----------------------------------------------------------------------------------------------------------------------------

pub struct CosetFused {
    pub log_c: usize,
    pub ncos: usize,
    pub zk: bool,
    pub sub_log: usize,
    pub groups: [Vec<F128>; 3],
    pub salts: Vec<u8>,
    /// one flat subtree (2W - 1 nodes) per deep block, in position order
    pub subtrees: Vec<Vec<Hash>>,
    /// per coset: levels over its subtree roots, levels[0] = roots (2^(c - sub_log) nodes), last level = 1 node
    pub tops: Vec<Vec<Vec<Hash>>>,
    pub root: Hash,
    pub timings: Timings,
}

pub fn combine_cosets(r: &[Hash]) -> Hash {
    let h = |a: &Hash, b: &Hash| hash_pair(a, b, HashKind::Blake3);
    match r.len() { 3 => h(&h(&r[0], &r[1]), &r[2]), 4 => h(&h(&r[0], &r[1]), &h(&r[2], &r[3])), _ => panic!("3 or 4 cosets") }
}

impl CosetFused {
    pub fn n0(&self) -> usize { self.ncos << self.log_c }
    pub fn leaf_bytes(&self) -> usize { if self.zk { SALTED_LEAF_BYTES } else { ROW_BYTES } }
    /// regenerate the leaf bytes of position `idx` from the codeword groups and the salts
    pub fn leaf(&self, idx: usize) -> Vec<u8> {
        let mut out = vec![0u8; self.leaf_bytes()];
        let mut o = 0;
        for (g, &gl) in GROUPS.iter().enumerate() {
            let src = &self.groups[g][idx * gl..idx * gl + gl];
            // SAFETY: F128 is repr(C) two u64.
            let sb = unsafe { std::slice::from_raw_parts(src.as_ptr() as *const u8, gl * 16) };
            out[o..o + gl * 16].copy_from_slice(sb);
            o += gl * 16;
        }
        if self.zk { out[ROW_BYTES..ROW_BYTES + SALT_BYTES].copy_from_slice(&self.salts[idx * SALT_BYTES..(idx + 1) * SALT_BYTES]); }
        out
    }
    /// authentication path: log_c perfect-tree siblings inside the coset, then the coset-level siblings (2 each for 4 cosets and
    /// for cosets 0, 1 of 3; 1 for coset 2 of 3), compatible with `verify_path_n`
    pub fn path(&self, idx: usize) -> Vec<Hash> {
        let cs = 1usize << self.log_c;
        let w = 1usize << self.sub_log;
        let (q, i) = (idx / cs, idx % cs);
        let (sb, pos) = (i / w, i % w);
        let sub = &self.subtrees[q * (cs / w) + sb];
        let mut p = merkle::merkle_proof(sub, w, pos);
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

/// verification for 3 or 4 cosets (`ncos`)
pub fn verify_path_n(root: &Hash, leaf_hash: &Hash, idx: usize, path: &[Hash], log_c: usize, ncos: usize) -> bool {
    let cs = 1usize << log_c;
    if idx >= ncos * cs { return false; }
    let q = idx / cs;
    let top_len = if ncos == 3 && q == 2 { 1 } else { 2 };
    if path.len() != log_c + top_len { return false; }
    let h = |a: &Hash, b: &Hash| hash_pair(a, b, HashKind::Blake3);
    let mut acc = *leaf_hash;
    let mut i = idx % cs;
    for s in &path[..log_c] { acc = if i & 1 == 0 { h(&acc, s) } else { h(s, &acc) }; i >>= 1; }
    let t = &path[log_c..];
    let r = match (ncos, q) {
        (3, 0) => h(&h(&acc, &t[0]), &t[1]),
        (3, 1) => h(&h(&t[0], &acc), &t[1]),
        (3, _) => h(&t[0], &acc),
        (4, 0) => h(&h(&acc, &t[0]), &t[1]),
        (4, 1) => h(&h(&t[0], &acc), &t[1]),
        (4, 2) => h(&t[1], &h(&acc, &t[0])),
        _ => h(&t[1], &h(&t[0], &acc)),
    };
    &r == root
}

pub fn commit_cosets_fused(z: &[F128], log_c: usize, ncos: usize, zk: bool, os_salts: bool, pads: Option<&[Vec<F128>; 3]>, split: Option<usize>) -> CosetFused {
    assert!(ncos == 3 || ncos == 4);
    let cs = 1usize << log_c;
    let b0 = 2 * cs;
    assert_eq!(z.len(), LANES * b0);
    let log_d = log_c + 2;
    let ntt = AdditiveNttF128::standard(log_d);
    let mut tm = Timings::default();
    let mut groups: [Vec<F128>; 3] = [Vec::new(), Vec::new(), Vec::new()];
    // ---- gather fused with layers 0, 1
    let t = Instant::now();
    assert!(ntt.twiddle(0, 0).is_zero() && ntt.twiddle(1, 0).is_zero());
    let t1 = ntt.twiddle(1, 1);
    let mut lane0 = 0;
    for (g, &gl) in GROUPS.iter().enumerate() {
        let mut buf = vec![F128::ZERO; 4 * cs * gl];
        {
            let (q0, rest) = buf.split_at_mut(cs * gl);
            let (q1, rest) = rest.split_at_mut(cs * gl);
            let (q2, q3) = rest.split_at_mut(cs * gl);
            if ncos == 3 {
                q0.par_chunks_mut(gl).zip(q1.par_chunks_mut(gl)).zip(q2.par_chunks_mut(gl)).enumerate().for_each(|(r, ((o0, o1), o2))| {
                    let a = &z[r * LANES + lane0..r * LANES + lane0 + gl];
                    let b = &z[(cs + r) * LANES + lane0..(cs + r) * LANES + lane0 + gl];
                    for l in 0..gl { o0[l] = a[l]; o1[l] = a[l] + b[l]; o2[l] = a[l] + t1 * b[l]; }
                });
            } else {
                q0.par_chunks_mut(gl).zip(q1.par_chunks_mut(gl)).zip(q2.par_chunks_mut(gl)).zip(q3.par_chunks_mut(gl)).enumerate().for_each(|(r, (((o0, o1), o2), o3))| {
                    let a = &z[r * LANES + lane0..r * LANES + lane0 + gl];
                    let b = &z[(cs + r) * LANES + lane0..(cs + r) * LANES + lane0 + gl];
                    for l in 0..gl { o0[l] = a[l]; o1[l] = a[l] + b[l]; o2[l] = a[l] + t1 * b[l]; o3[l] = b[l] + o2[l]; }
                });
            }
            if zk {
                let owned;
                let pg: &[F128] = match pads {
                    Some(p) => &p[g],
                    None => { owned = commit0::random_cells(((KAPPA_COSET + CARRIED).min(cs)) * gl); &owned }
                };
                let p_rows = pg.len() / gl;
                assert!(p_rows <= cs);
                // pad rows enter the upper layer-0 half at rows [0, p): A' = A + pad; coset 3 = B + coset 2 also gets it
                for (o, v) in q2[..p_rows * gl].iter_mut().zip(pg) { *o += *v; }
                if ncos == 4 { for (o, v) in q3[..p_rows * gl].iter_mut().zip(pg) { *o += *v; } }
            }
        }
        groups[g] = buf;
        lane0 += gl;
    }
    tm.gather_s = t.elapsed().as_secs_f64();
    // ---- fused deep NTT + leaves + subtrees
    let leaf_bytes = if zk { SALTED_LEAF_BYTES } else { ROW_BYTES };
    // deep block: <= 2 MiB for the 32-lane group
    let deep_pos = ((2usize << 20) / (GROUPS[0] * 16)).next_power_of_two().min(cs);
    let s_layer = split.unwrap_or(log_d - deep_pos.trailing_zeros() as usize).max(2).min(log_d);
    let w = 1usize << (log_d - s_layer);
    assert!(w <= cs && w >= 2);
    let sub_log = w.trailing_zeros() as usize;
    let nb = ncos << (s_layer - 2);
    let t = Instant::now();
    for (g, &gl) in GROUPS.iter().enumerate() {
        if s_layer > 2 { ntt.forward_transform_interleaved_block_range(&mut groups[g], gl, 2, s_layer, 0, ncos, 0); }
    }
    tm.ntt_s += t.elapsed().as_secs_f64();
    let mut key = [0u8; 32];
    if zk { commit0::fill_salts(&mut key, true); }
    let mut salts = vec![0u8; if zk { ncos * cs * SALT_BYTES } else { 0 }];
    let mut tmp = vec![0u8; w * leaf_bytes];
    let mut subtrees: Vec<Vec<Hash>> = Vec::with_capacity(nb);
    for b in 0..nb {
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
            let sl = &mut salts[b * w * SALT_BYTES..(b + 1) * w * SALT_BYTES];
            if os_salts { commit0::fill_salts(sl, true); } else {
                let mut h = blake3::Hasher::new_keyed(&key);
                h.update(b"bizook-pk-coset-salts");
                h.update(&(b as u64).to_le_bytes());
                h.finalize_xof().fill(sl);
            }
            tmp.par_chunks_mut(leaf_bytes).zip(sl.par_chunks(SALT_BYTES)).for_each(|(leaf, s)| leaf[ROW_BYTES..ROW_BYTES + SALT_BYTES].copy_from_slice(s));
            tm.salts_s += t.elapsed().as_secs_f64();
        }
        let t = Instant::now();
        subtrees.push(merkle::merkle_tree(&tmp, w, HashKind::Blake3));
        tm.tree_s += t.elapsed().as_secs_f64();
    }
    // ---- tops
    let t = Instant::now();
    let per = cs / w;
    let mut tops: Vec<Vec<Vec<Hash>>> = Vec::new();
    for q in 0..ncos {
        let mut lv: Vec<Vec<Hash>> = vec![(0..per).map(|j| *subtrees[q * per + j].last().unwrap()).collect()];
        while lv.last().unwrap().len() > 1 {
            let prev = lv.last().unwrap();
            let next: Vec<Hash> = prev.chunks(2).map(|c| hash_pair(&c[0], &c[1], HashKind::Blake3)).collect();
            lv.push(next);
        }
        tops.push(lv);
    }
    let roots: Vec<Hash> = tops.iter().map(|l| *l.last().unwrap().last().unwrap()).collect();
    let root = combine_cosets(&roots);
    tm.tree_s += t.elapsed().as_secs_f64();
    CosetFused { log_c, ncos, zk, sub_log, groups, salts, subtrees, tops, root, timings: tm }
}

#[cfg(test)]
mod tests {
    use super::*;
    use flock_core::merkle::hash_leaf;

    fn cells(n: usize, seed: u64) -> Vec<F128> {
        let mut s = seed;
        (0..n).map(|_| { s = s.wrapping_mul(6364136223846793005).wrapping_add(1); let lo = s; s = s.wrapping_mul(6364136223846793005).wrapping_add(1); F128 { lo, hi: s } }).collect()
    }

    /// naive evaluation of sum_i a_i X_i(y) in the novel basis X_i = prod_{k in bits(i)} What_k, What_k = W_k / W_k(beta_k),
    /// W_k = prod_{u in span(beta_0..beta_{k-1})} (y + u); beta_j = x^j (low 64 bits), as `AdditiveNttF128::standard`.
    fn naive_eval(coeffs: &[F128], dim: usize, y: F128) -> F128 {
        let beta = |j: usize| F128 { lo: 1u64 << j, hi: 0 };
        let w = |k: usize, y: F128| -> F128 {
            let mut acc = F128::ONE;
            for m in 0..1usize << k {
                let mut u = F128::ZERO;
                for j in 0..k { if (m >> j) & 1 == 1 { u += beta(j); } }
                acc = acc * (y + u);
            }
            acc
        };
        let what: Vec<F128> = (0..dim).map(|k| w(k, y) * w(k, beta(k)).inv()).collect();
        let mut sum = F128::ZERO;
        for (i, &a) in coeffs.iter().enumerate() {
            let mut x = F128::ONE;
            for k in 0..dim { if (i >> k) & 1 == 1 { x = x * what[k]; } }
            sum += a * x;
        }
        sum
    }

    fn point(p: usize, dim: usize) -> F128 {
        let mut y = F128::ZERO;
        for j in 0..dim { if (p >> j) & 1 == 1 { y += F128 { lo: 1u64 << j, hi: 0 }; } }
        y
    }

    /// vendored full transform sanity: it equals the naive evaluation at the natural domain points (fixes the position mapping).
    #[test]
    fn vendored_transform_is_naive_evaluation_on_natural_points() {
        let dim = 5;
        let ntt = AdditiveNttF128::standard(dim);
        let a = cells(1 << dim, 5);
        let mut v = a.clone();
        ntt.forward_transform(&mut v);
        for p in 0..1 << dim { assert_eq!(v[p], naive_eval(&a, dim, point(p, dim)), "pos {p}"); }
    }

    #[test]
    fn coset_encode_equals_naive_evaluation_all_lanes_zk_with_pads() {
        for log_c in [3usize, 4] {
            let cs = 1usize << log_c;
            let b0 = 2 * cs;
            let z = cells(LANES * b0, 11 + log_c as u64);
            let p_rows = 5usize; // pads
            let pads: [Vec<F128>; 3] = [cells(p_rows * GROUPS[0], 21), cells(p_rows * GROUPS[1], 22), cells(p_rows * GROUPS[2], 23)];
            let l = commit_cosets_with(&z, log_c, true, false, Some(&pads), None);
            let dim = log_c + 2;
            // columns checked: all 44
            let mut lane0 = 0;
            for (g, &gl) in GROUPS.iter().enumerate() {
                for lane in 0..gl {
                    let col = lane0 + lane;
                    let mut coeffs = vec![F128::ZERO; 1 << dim];
                    for r in 0..b0 { coeffs[r] = z[r * LANES + col]; }
                    for r in 0..p_rows { coeffs[b0 + r] = pads[g][r * gl + lane]; }
                    for p in 0..3 * cs {
                        assert_eq!(l.groups[g][p * gl + lane], naive_eval(&coeffs, dim, point(p, dim)), "log_c {log_c} col {col} pos {p}");
                    }
                }
                lane0 += gl;
            }
        }
    }

    #[test]
    fn coset_code_is_restriction_of_the_full_rate_half_code_zk_off() {
        // no pads: the message has degree < 2^(c+1); the three cosets equal positions [0, 3*2^c) of the vendored length-2^(c+2) transform
        let log_c = 6;
        let cs = 1usize << log_c;
        let b0 = 2 * cs;
        let z = cells(LANES * b0, 31);
        let l = commit_cosets(&z, log_c, false, false);
        let full = AdditiveNttF128::standard(log_c + 2);
        for col in [0usize, 7, 31, 32, 39, 40, 43] {
            let mut one: Vec<F128> = (0..4 * cs).map(|p| if p < b0 { z[p * LANES + col] } else { F128::ZERO }).collect();
            full.forward_transform_interleaved(&mut one, 1);
            let (g, lane) = if col < 32 { (0, col) } else if col < 40 { (1, col - 32) } else { (2, col - 40) };
            for p in 0..3 * cs { assert_eq!(l.groups[g][p * GROUPS[g] + lane], one[p], "col {col} pos {p}"); }
        }
    }

    #[test]
    fn split_layer_choice_does_not_change_the_codeword() {
        let log_c = 7;
        let z = cells(LANES << (log_c + 1), 41);
        let pads: [Vec<F128>; 3] = [cells(9 * GROUPS[0], 51), cells(9 * GROUPS[1], 52), cells(9 * GROUPS[2], 53)];
        let a = commit_cosets_with(&z, log_c, true, false, Some(&pads), None);
        let b = commit_cosets_with(&z, log_c, true, false, Some(&pads), Some(5));
        let c = commit_cosets_with(&z, log_c, true, false, Some(&pads), Some(2));
        for g in 0..3 {
            let n = 3 * (1usize << log_c) * GROUPS[g];
            assert_eq!(a.groups[g][..n], b.groups[g][..n]);
            assert_eq!(a.groups[g][..n], c.groups[g][..n]);
        }
    }

    #[test]
    fn merkle_paths_verify_for_every_coset_and_reject_tampering() {
        let log_c = 6;
        let cs = 1usize << log_c;
        let z = cells(LANES * 2 * cs, 61);
        for zk in [false, true] {
            let l = commit_cosets(&z, log_c, zk, false);
            assert_eq!(l.n0(), 3 * cs);
            for &idx in &[0usize, 1, cs - 1, cs, cs + 17, 2 * cs - 1, 2 * cs, 2 * cs + 5, 3 * cs - 1] {
                let path = l.path(idx);
                let lh = hash_leaf(l.leaf(idx), HashKind::Blake3);
                assert!(verify_path(&l.root, &lh, idx, &path, log_c), "idx {idx} zk {zk}");
                assert_eq!(path.len(), log_c + if idx >= 2 * cs { 1 } else { 2 });
                // wrong index, wrong leaf, wrong sibling, wrong length
                assert!(!verify_path(&l.root, &lh, (idx + 1) % (3 * cs), &path, log_c) || (idx + 1) % (3 * cs) == idx);
                let mut bad = path.clone();
                bad[0][0] ^= 1;
                assert!(!verify_path(&l.root, &lh, idx, &bad, log_c));
                let mut other = l.leaf(idx).to_vec();
                other[3] ^= 1;
                assert!(!verify_path(&l.root, &hash_leaf(&other, HashKind::Blake3), idx, &path, log_c));
                assert!(!verify_path(&l.root, &lh, idx, &path[1..], log_c));
            }
        }
    }

    #[test]
    fn zk_salts_fresh_and_pads_random() {
        let z = cells(LANES * 2 * 64, 3);
        let a = commit_cosets(&z, 6, true, false);
        let b = commit_cosets(&z, 6, true, false);
        assert_ne!(a.root, b.root);
    }

    #[test]
    fn fused_pipeline_matches_unfused_root_codeword_and_paths() {
        let log_c = 9;
        let cs = 1usize << log_c;
        let z = cells(LANES << (log_c + 1), 71);
        let pads: [Vec<F128>; 3] = [cells(11 * GROUPS[0], 81), cells(11 * GROUPS[1], 82), cells(11 * GROUPS[2], 83)];
        for zk in [false, true] {
            let a = commit_cosets_with(&z, log_c, zk, false, Some(&pads), None);
            let f = commit_cosets_fused(&z, log_c, 3, zk, false, Some(&pads), Some(log_c + 2 - 5));
            for g in 0..3 { let n = 3 * cs * GROUPS[g]; assert_eq!(a.groups[g][..n], f.groups[g][..n]); }
            if !zk {
                assert_eq!(a.root, f.root, "perfect-tree identity: fused forest root equals the unfused root without salts");
            }
            for &idx in &[0usize, 31, cs - 1, cs, cs + 100, 2 * cs - 1, 2 * cs, 3 * cs - 1] {
                let lf = f.leaf(idx);
                let path = f.path(idx);
                assert!(verify_path_n(&f.root, &hash_leaf(&lf, HashKind::Blake3), idx, &path, log_c, 3), "idx {idx} zk {zk}");
                let mut bad = lf.clone(); bad[1] ^= 4;
                assert!(!verify_path_n(&f.root, &hash_leaf(&bad, HashKind::Blake3), idx, &path, log_c, 3));
            }
        }
        // four cosets: the code is the full rate-1/2 code (positions [0, 4 * 2^c) of the length-2^(c+2) transform)
        let f4 = commit_cosets_fused(&z, log_c, 4, false, false, None, None);
        let full = AdditiveNttF128::standard(log_c + 2);
        for col in [0usize, 5, 33, 43] {
            let mut one: Vec<F128> = (0..4 * cs).map(|p| if p < 2 * cs { z[p * LANES + col] } else { F128::ZERO }).collect();
            full.forward_transform_interleaved(&mut one, 1);
            let (g, lane) = if col < 32 { (0, col) } else if col < 40 { (1, col - 32) } else { (2, col - 40) };
            for p in 0..4 * cs { assert_eq!(f4.groups[g][p * GROUPS[g] + lane], one[p], "4-coset col {col} pos {p}"); }
        }
        for &idx in &[0usize, cs, 2 * cs + 9, 4 * cs - 1] {
            let lf = f4.leaf(idx);
            assert!(verify_path_n(&f4.root, &hash_leaf(&lf, HashKind::Blake3), idx, &f4.path(idx), log_c, 4));
        }
        // 4 cosets without salts is the plain perfect tree over 2^(c+2) leaves
        let plain = merkle::merkle_tree(&(0..4 * cs).flat_map(|p| f4.leaf(p)).collect::<Vec<u8>>(), 4 * cs, HashKind::Blake3);
        assert_eq!(*plain.last().unwrap(), f4.root);
    }
}
