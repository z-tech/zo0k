//! qverify: salted leaves, Merkle forests and multiproof checking for Design Q's oracles.
//!
//! LEAF-HASH SEMANTIC (must agree with `DESIGN_Q/q_commit2.rs` / the `zook_blake3_leafn` kernel, `leafn_reference` in
//! `apple_tree_scratch.patch`): the leaf is the BLAKE3 chaining value (non-root) of the single chunk `row || salt`, the salt a final
//! 16-byte block (block length 16, zero padded) carrying CHUNK_END. For a row of `64 nb` bytes this is exactly what the kernel computes;
//! for any other row length (the 16-byte cells of W2, G2, G_a: `cell || salt` is one 32-byte block) it is the same standard BLAKE3
//! single-chunk rule, which the kernel does not cover (the prover must use the generic path there). Rows up to 1008 bytes + salt fit
//! in one chunk. Internal nodes are `flock_core::merkle::hash_pair` (BLAKE3 parent chaining value), the flat tree layout and the
//! multiproof order are Flock's (`merkle_multi_proof_sorted` / `verify_merkle_multi_proof`), reused unchanged.
use crate::qverify_code::{Domain, F};
use flock_core::hash::HashKind;
use flock_core::merkle::Hash; use crate::zc::merkle_multi_proof_sorted;
/// HASH_GEOM: internal nodes are `crate::zc::parent28` (28-byte keyed nodes), leaves `crate::zc::leaf28`.
pub fn hash_pair(l: &Hash, r: &Hash, _k: HashKind) -> Hash { crate::zc::parent28(l, r) }
#[cfg(test)]
use flock_core::merkle::verify_merkle_multi_proof;

pub const SALT_BYTES: usize = 16;
pub const KIND: HashKind = HashKind::Blake3;

pub fn cells_to_bytes(cells: &[F]) -> Vec<u8> {
    let mut v = Vec::with_capacity(cells.len() * 16);
    for c in cells {
        v.extend_from_slice(&c.lo.to_le_bytes());
        v.extend_from_slice(&c.hi.to_le_bytes());
    }
    v
}

/// BLAKE3 chaining value of `row || salt` as one chunk (non-root).
pub fn leaf_hash(row: &[u8], salt: Option<&[u8; SALT_BYTES]>) -> Hash {
    let mut buf = Vec::with_capacity(row.len() + SALT_BYTES);
    buf.extend_from_slice(row);
    if let Some(s) = salt {
        buf.extend_from_slice(s);
    }
    crate::zc::leaf28(&buf)
}

pub fn leaf_of_cells(cells: &[F], salt: &[u8; SALT_BYTES]) -> Hash {
    leaf_hash(&cells_to_bytes(cells), Some(salt))
}

/// Flat tree (leaves, then each level up, root last), as `flock_core::merkle::merkle_tree` lays it out.
pub fn build_tree(leaves: &[Hash]) -> Vec<Hash> {
    let n = leaves.len();
    assert!(n.is_power_of_two());
    let mut t = Vec::with_capacity(2 * n - 1);
    t.extend_from_slice(leaves);
    let (mut start, mut len) = (0usize, n);
    while len > 1 {
        for i in 0..len / 2 {
            let h = hash_pair(&t[start + 2 * i], &t[start + 2 * i + 1], KIND);
            t.push(h);
        }
        start += len;
        len /= 2;
    }
    t
}

/// Number of sibling hashes `merkle_multi_proof_sorted` emits for sorted unique `positions` in a tree of `n` leaves.
pub fn multiproof_len(n: usize, positions: &[usize]) -> usize {
    assert!(n.is_power_of_two());
    if positions.is_empty() || n == 1 {
        return 0;
    }
    let mut active = positions.to_vec();
    let mut cnt = 0usize;
    let mut len = n;
    while len > 1 {
        let mut next = Vec::with_capacity(active.len());
        let mut i = 0;
        while i < active.len() {
            let p = active[i];
            if i + 1 < active.len() && active[i + 1] == (p ^ 1) {
                i += 2;
            } else {
                cnt += 1;
                i += 1;
            }
            next.push(p >> 1);
        }
        active = next;
        len >>= 1;
    }
    cnt
}

/// Split sorted unique global positions into per-tree local positions.
pub fn split_positions(dom: &Domain, sorted: &[usize]) -> Vec<Vec<usize>> {
    let offs = dom.tree_offsets();
    let mut out = vec![Vec::new(); dom.trees.len()];
    for &p in sorted {
        let (t, i) = dom.locate(p);
        debug_assert!(p >= offs[t]);
        out[t].push(i);
    }
    out
}

/// Total siblings for a forest opening.
pub fn forest_proof_len(dom: &Domain, sorted: &[usize]) -> usize {
    split_positions(dom, sorted).iter().zip(&dom.trees).map(|(p, t)| multiproof_len(t.1, p)).sum()
}

// ---------------------------------------------------------------------------------------------------------------------------
// Batched BLAKE3 for the verifier: four independent compressions per NEON call (aarch64), scalar elsewhere. The hashes are exactly
// `hash_pair` (parent chaining value) and `leaf_hash` (single-chunk chaining value); tests compare them with the scalar functions.
// ---------------------------------------------------------------------------------------------------------------------------
const IV: [u32; 8] = [0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19];
const SCHED: [[usize; 16]; 7] = [
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
    [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8],
    [3, 4, 10, 12, 13, 2, 7, 14, 6, 5, 9, 0, 11, 15, 8, 1],
    [10, 7, 12, 9, 14, 3, 13, 15, 4, 0, 11, 2, 5, 8, 1, 6],
    [12, 13, 9, 11, 15, 10, 14, 8, 7, 2, 5, 3, 0, 1, 6, 4],
    [9, 14, 11, 5, 8, 12, 15, 1, 13, 3, 0, 10, 2, 6, 4, 7],
    [11, 15, 5, 0, 1, 9, 8, 6, 14, 10, 2, 12, 3, 4, 7, 13],
];
const F_START: u32 = 1;
const F_END: u32 = 2;
const F_PARENT: u32 = 4;
const F_KEYED: u32 = 16;
fn key_cv() -> [[u32; 4]; 8] { let k = crate::zc::node_key_words(); std::array::from_fn(|i| [k[i]; 4]) }

#[cfg(target_arch = "aarch64")]
mod lanes4 {
    use super::{IV, SCHED};
    use core::arch::aarch64::*;
    #[inline(always)]
    unsafe fn rotr(x: uint32x4_t, n: u32) -> uint32x4_t {
        unsafe {
            match n {
                16 => vreinterpretq_u32_u16(vrev32q_u16(vreinterpretq_u16_u32(x))),
                12 => vsriq_n_u32::<12>(vshlq_n_u32::<20>(x), x),
                8 => vsriq_n_u32::<8>(vshlq_n_u32::<24>(x), x),
                _ => vsriq_n_u32::<7>(vshlq_n_u32::<25>(x), x),
            }
        }
    }
    #[inline(always)]
    unsafe fn g(s: &mut [uint32x4_t; 16], a: usize, b: usize, c: usize, d: usize, x: uint32x4_t, y: uint32x4_t) {
        unsafe {
            s[a] = vaddq_u32(vaddq_u32(s[a], s[b]), x);
            s[d] = rotr(veorq_u32(s[d], s[a]), 16);
            s[c] = vaddq_u32(s[c], s[d]);
            s[b] = rotr(veorq_u32(s[b], s[c]), 12);
            s[a] = vaddq_u32(vaddq_u32(s[a], s[b]), y);
            s[d] = rotr(veorq_u32(s[d], s[a]), 8);
            s[c] = vaddq_u32(s[c], s[d]);
            s[b] = rotr(veorq_u32(s[b], s[c]), 7);
        }
    }
    /// One compression on four lanes. `cv[i][lane]`, `m[i][lane]`: word i of the lane. Counter 0.
    pub fn compress4(cv: &mut [[u32; 4]; 8], m: &[[u32; 4]; 16], blen: u32, flags: u32) {
        unsafe {
            let mut s = [vdupq_n_u32(0); 16];
            for i in 0..8 {
                s[i] = vld1q_u32(cv[i].as_ptr());
            }
            for i in 0..4 {
                s[8 + i] = vdupq_n_u32(IV[i]);
            }
            s[12] = vdupq_n_u32(0);
            s[13] = vdupq_n_u32(0);
            s[14] = vdupq_n_u32(blen);
            s[15] = vdupq_n_u32(flags);
            let mut mv = [vdupq_n_u32(0); 16];
            for i in 0..16 {
                mv[i] = vld1q_u32(m[i].as_ptr());
            }
            for sch in SCHED.iter() {
                g(&mut s, 0, 4, 8, 12, mv[sch[0]], mv[sch[1]]);
                g(&mut s, 1, 5, 9, 13, mv[sch[2]], mv[sch[3]]);
                g(&mut s, 2, 6, 10, 14, mv[sch[4]], mv[sch[5]]);
                g(&mut s, 3, 7, 11, 15, mv[sch[6]], mv[sch[7]]);
                g(&mut s, 0, 5, 10, 15, mv[sch[8]], mv[sch[9]]);
                g(&mut s, 1, 6, 11, 12, mv[sch[10]], mv[sch[11]]);
                g(&mut s, 2, 7, 8, 13, mv[sch[12]], mv[sch[13]]);
                g(&mut s, 3, 4, 9, 14, mv[sch[14]], mv[sch[15]]);
            }
            for i in 0..8 {
                vst1q_u32(cv[i].as_mut_ptr(), veorq_u32(s[i], s[i + 8]));
            }
        }
    }
}

#[cfg(not(target_arch = "aarch64"))]
mod lanes4 {
    use super::{IV, SCHED};
    pub fn compress4(cv: &mut [[u32; 4]; 8], m: &[[u32; 4]; 16], blen: u32, flags: u32) {
        fn g(s: &mut [u32; 16], a: usize, b: usize, c: usize, d: usize, x: u32, y: u32) {
            s[a] = s[a].wrapping_add(s[b]).wrapping_add(x);
            s[d] = (s[d] ^ s[a]).rotate_right(16);
            s[c] = s[c].wrapping_add(s[d]);
            s[b] = (s[b] ^ s[c]).rotate_right(12);
            s[a] = s[a].wrapping_add(s[b]).wrapping_add(y);
            s[d] = (s[d] ^ s[a]).rotate_right(8);
            s[c] = s[c].wrapping_add(s[d]);
            s[b] = (s[b] ^ s[c]).rotate_right(7);
        }
        for l in 0..4 {
            let mut s = [0u32; 16];
            for i in 0..8 { s[i] = cv[i][l]; }
            s[8..12].copy_from_slice(&IV[..4]);
            s[14] = blen;
            s[15] = flags;
            let mw: [u32; 16] = std::array::from_fn(|i| m[i][l]);
            for sch in SCHED.iter() {
                g(&mut s, 0, 4, 8, 12, mw[sch[0]], mw[sch[1]]);
                g(&mut s, 1, 5, 9, 13, mw[sch[2]], mw[sch[3]]);
                g(&mut s, 2, 6, 10, 14, mw[sch[4]], mw[sch[5]]);
                g(&mut s, 3, 7, 11, 15, mw[sch[6]], mw[sch[7]]);
                g(&mut s, 0, 5, 10, 15, mw[sch[8]], mw[sch[9]]);
                g(&mut s, 1, 6, 11, 12, mw[sch[10]], mw[sch[11]]);
                g(&mut s, 2, 7, 8, 13, mw[sch[12]], mw[sch[13]]);
                g(&mut s, 3, 4, 9, 14, mw[sch[14]], mw[sch[15]]);
            }
            for i in 0..8 { cv[i][l] = s[i] ^ s[i + 8]; }
        }
    }
}

fn words_of(block: &[u8]) -> [u32; 16] {
    let mut w = [0u32; 16];
    for (i, c) in block.chunks(4).enumerate() {
        let mut b = [0u8; 4];
        b[..c.len()].copy_from_slice(c);
        w[i] = u32::from_le_bytes(b);
    }
    w
}
fn cv_to_hash(cv: &[[u32; 4]; 8], lane: usize) -> Hash {
    let mut h = [0u8; 32];
    for i in 0..7 {
        h[4 * i..4 * i + 4].copy_from_slice(&cv[i][lane].to_le_bytes());
    }
    h // 28-byte node: word 7 is truncated (zero)
}

/// Parent chaining values of `(left, right)` pairs, four at a time; equals `hash_pair` for each pair.
pub fn hash_pairs_batched(pairs: &[(Hash, Hash)]) -> Vec<Hash> {
    let mut out = Vec::with_capacity(pairs.len());
    let mut i = 0;
    while i + 4 <= pairs.len() {
        let mut cv = key_cv();
        let mut m = [[0u32; 4]; 16];
        for l in 0..4 {
            let (a, b) = &pairs[i + l];
            for k in 0..8 {
                m[k][l] = u32::from_le_bytes(a[4 * k..4 * k + 4].try_into().unwrap());
                m[8 + k][l] = u32::from_le_bytes(b[4 * k..4 * k + 4].try_into().unwrap());
            }
        }
        lanes4::compress4(&mut cv, &m, 64, F_PARENT | F_KEYED);
        for l in 0..4 {
            out.push(cv_to_hash(&cv, l));
        }
        i += 4;
    }
    for (a, b) in &pairs[i..] {
        out.push(hash_pair(a, b, KIND));
    }
    out
}

/// Salted leaf hashes of equal-length rows (`rows[i]` cells, `salts[i]`), four leaves per NEON call; equals `leaf_of_cells` for each.
pub fn leaf_hashes_batched(rows: &[&[F]], salts: &[[u8; SALT_BYTES]]) -> Vec<Hash> {
    // ZK_OFF >= 1: unsalted leaves (`salts` empty); the leaf is the chunk CV of the row alone
    let unsalted = !crate::zc::salted();
    assert_eq!(salts.len(), if unsalted { 0 } else { rows.len() });
    let sb = if unsalted { 0 } else { SALT_BYTES };
    let mut out = Vec::with_capacity(rows.len());
    let mut i = 0;
    while i + 4 <= rows.len() && rows[i].len() == rows[i + 1].len() && rows[i].len() == rows[i + 2].len() && rows[i].len() == rows[i + 3].len() {
        let cells = rows[i].len();
        // T11 SALT_IV: the salt is XORed into the first four key words (the first compression's chaining value), not hashed
        let len = cells * 16 + if crate::zc::SALT_IV { 0 } else { sb };
        assert!(len <= 1024 && len > 0);
        let nblk = len.div_ceil(64);
        let mut cv = key_cv();
        if !unsalted && crate::zc::SALT_IV { for l in 0..4 { for w in 0..4 { cv[w][l] ^= u32::from_le_bytes(salts[i + l][4 * w..4 * w + 4].try_into().unwrap()); } } }
        for k in 0..nblk {
            let (lo, hi) = (k * 64, ((k + 1) * 64).min(len));
            let mut m = [[0u32; 4]; 16];
            for l in 0..4 {
                let row = rows[i + l];
                for j in 0..16 {
                    let byte = lo + 4 * j;
                    if byte >= hi {
                        break;
                    }
                    m[j][l] = if byte < cells * 16 {
                        let c = row[byte / 16];
                        match (byte % 16) / 4 { 0 => c.lo as u32, 1 => (c.lo >> 32) as u32, 2 => c.hi as u32, _ => (c.hi >> 32) as u32 }
                    } else {
                        let o = byte - cells * 16;
                        u32::from_le_bytes(salts[i + l][o..o + 4].try_into().unwrap())
                    };
                }
            }
            let flags = F_KEYED | (if k == 0 { F_START } else { 0 }) | (if k + 1 == nblk { F_END } else { 0 });
            lanes4::compress4(&mut cv, &m, (hi - lo) as u32, flags);
        }
        for l in 0..4 {
            out.push(cv_to_hash(&cv, l));
        }
        i += 4;
    }
    for j in i..rows.len() {
        out.push(if unsalted { leaf_hash(&cells_to_bytes(rows[j]), None) } else { leaf_of_cells(rows[j], &salts[j]) });
    }
    out
}

/// Multiproof check as `flock_core::merkle::verify_merkle_multi_proof` (same order, same exact-consumption rule), with each level's
/// parent hashes done in one batch. `positions` strictly ascending and in range, `proof` consumed exactly.
pub fn verify_multiproof_batched(root: &Hash, n: usize, positions: &[usize], leaf_hashes: &[Hash], proof: &[Hash]) -> bool {
    if !n.is_power_of_two() || positions.len() != leaf_hashes.len() {
        return false;
    }
    if positions.is_empty() {
        return proof.is_empty();
    }
    if positions.windows(2).any(|w| w[0] >= w[1]) || positions[positions.len() - 1] >= n {
        return false;
    }
    if n == 1 {
        return proof.is_empty() && leaf_hashes[0] == *root;
    }
    let mut act: Vec<(usize, Hash)> = positions.iter().copied().zip(leaf_hashes.iter().copied()).collect();
    let mut pi = 0usize;
    let mut len = n;
    let mut pairs: Vec<(Hash, Hash)> = Vec::with_capacity(act.len());
    let mut next: Vec<(usize, Hash)> = Vec::with_capacity(act.len());
    while len > 1 {
        pairs.clear();
        next.clear();
        let mut i = 0;
        while i < act.len() {
            let (p, h) = act[i];
            if i + 1 < act.len() && act[i + 1].0 == (p ^ 1) {
                pairs.push((h, act[i + 1].1));
                i += 2;
            } else {
                if pi >= proof.len() {
                    return false;
                }
                let sib = proof[pi];
                pi += 1;
                pairs.push(if p & 1 == 0 { (h, sib) } else { (sib, h) });
                i += 1;
            }
            next.push((p >> 1, [0u8; 32]));
        }
        let hs = hash_pairs_batched(&pairs);
        for (nx, h) in next.iter_mut().zip(hs) {
            nx.1 = h;
        }
        std::mem::swap(&mut act, &mut next);
        len >>= 1;
    }
    pi == proof.len() && act.len() == 1 && act[0].1 == *root
}

/// Prover side: the trees of one oracle.
pub struct Forest {
    pub trees: Vec<Vec<Hash>>,
}
impl Forest {
    /// `leaf_hashes[pos]` for all positions of the domain.
    pub fn from_leaves(dom: &Domain, leaf_hashes: &[Hash]) -> Self {
        assert_eq!(leaf_hashes.len(), dom.n());
        let offs = dom.tree_offsets();
        let trees = dom.trees.iter().zip(&offs).map(|(t, &o)| build_tree(&leaf_hashes[o..o + t.1])).collect();
        Self { trees }
    }
    pub fn roots(&self) -> Vec<Hash> {
        self.trees.iter().map(|t| *t.last().unwrap()).collect()
    }
    /// Multiproof siblings for sorted unique global positions, tree by tree.
    pub fn open(&self, dom: &Domain, sorted: &[usize]) -> Vec<Hash> {
        let mut out = Vec::new();
        for ((tree, tr), local) in dom.trees.iter().zip(&self.trees).zip(split_positions(dom, sorted)) {
            out.extend(merkle_multi_proof_sorted(tr, tree.1, &local));
        }
        out
    }
}

/// Verifier side: check `leaf_hashes` (aligned with strictly ascending `sorted` global positions) against the forest roots with the
/// concatenated per-tree multiproofs `siblings`. Rejects on a wrong sibling count (the proof must be consumed exactly).
pub fn verify_forest(dom: &Domain, roots: &[Hash], sorted: &[usize], leaf_hashes: &[Hash], siblings: &[Hash]) -> bool {
    if roots.len() != dom.trees.len() || sorted.len() != leaf_hashes.len() {
        return false;
    }
    if sorted.windows(2).any(|w| w[0] >= w[1]) || sorted.last().is_some_and(|&p| p >= dom.n()) {
        return false;
    }
    let local = split_positions(dom, sorted);
    let mut at = 0usize; // cursor into leaf_hashes
    let mut sib = 0usize; // cursor into siblings
    for (ti, tree) in dom.trees.iter().enumerate() {
        let cnt = local[ti].len();
        if cnt == 0 {
            continue;
        }
        let need = multiproof_len(tree.1, &local[ti]);
        if sib + need > siblings.len() {
            return false;
        }
        if !verify_multiproof_batched(&roots[ti], tree.1, &local[ti], &leaf_hashes[at..at + cnt], &siblings[sib..sib + need]) {
            return false;
        }
        at += cnt;
        sib += need;
    }
    sib == siblings.len()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn rng(s: &mut u64) -> u64 { *s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407); *s >> 33 }

    /// scalar BLAKE3 reference of the `zook_blake3_leafn` kernel (copied from `leafn_reference` in `apple_tree_scratch.patch`)
    fn leafn_reference(row: &[u8], salt: Option<&[u8; 16]>) -> Hash {
        const IV: [u32; 8] = [0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19];
        const SCHED: [[usize; 16]; 7] = [
            [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
            [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8],
            [3, 4, 10, 12, 13, 2, 7, 14, 6, 5, 9, 0, 11, 15, 8, 1],
            [10, 7, 12, 9, 14, 3, 13, 15, 4, 0, 11, 2, 5, 8, 1, 6],
            [12, 13, 9, 11, 15, 10, 14, 8, 7, 2, 5, 3, 0, 1, 6, 4],
            [9, 14, 11, 5, 8, 12, 15, 1, 13, 3, 0, 10, 2, 6, 4, 7],
            [11, 15, 5, 0, 1, 9, 8, 6, 14, 10, 2, 12, 3, 4, 7, 13],
        ];
        fn g(s: &mut [u32; 16], a: usize, b: usize, c: usize, d: usize, x: u32, y: u32) {
            s[a] = s[a].wrapping_add(s[b]).wrapping_add(x);
            s[d] = (s[d] ^ s[a]).rotate_right(16);
            s[c] = s[c].wrapping_add(s[d]);
            s[b] = (s[b] ^ s[c]).rotate_right(12);
            s[a] = s[a].wrapping_add(s[b]).wrapping_add(y);
            s[d] = (s[d] ^ s[a]).rotate_right(8);
            s[c] = s[c].wrapping_add(s[d]);
            s[b] = (s[b] ^ s[c]).rotate_right(7);
        }
        let nb = row.len() / 64;
        let total = nb + usize::from(salt.is_some());
        let mut cv = IV;
        for k in 0..total {
            let mut block = [0u8; 64];
            let len = if k == nb { block[..16].copy_from_slice(salt.unwrap()); 16u32 } else { block.copy_from_slice(&row[k * 64..(k + 1) * 64]); 64u32 };
            let mut m = [0u32; 16];
            for (i, w) in m.iter_mut().enumerate() { *w = u32::from_le_bytes(block[4 * i..4 * i + 4].try_into().unwrap()); }
            let mut flags = 0u32;
            if k == 0 { flags |= 1; }
            if k + 1 == total { flags |= 2; }
            let mut s = [cv[0], cv[1], cv[2], cv[3], cv[4], cv[5], cv[6], cv[7], IV[0], IV[1], IV[2], IV[3], 0, 0, len, flags];
            for sch in SCHED.iter() {
                g(&mut s, 0, 4, 8, 12, m[sch[0]], m[sch[1]]);
                g(&mut s, 1, 5, 9, 13, m[sch[2]], m[sch[3]]);
                g(&mut s, 2, 6, 10, 14, m[sch[4]], m[sch[5]]);
                g(&mut s, 3, 7, 11, 15, m[sch[6]], m[sch[7]]);
                g(&mut s, 0, 5, 10, 15, m[sch[8]], m[sch[9]]);
                g(&mut s, 1, 6, 11, 12, m[sch[10]], m[sch[11]]);
                g(&mut s, 2, 7, 8, 13, m[sch[12]], m[sch[13]]);
                g(&mut s, 3, 4, 9, 14, m[sch[14]], m[sch[15]]);
            }
            for i in 0..8 { cv[i] = s[i] ^ s[i + 8]; }
        }
        let mut out = [0u8; 32];
        for i in 0..8 { out[4 * i..4 * i + 4].copy_from_slice(&cv[i].to_le_bytes()); }
        out
    }

    #[test]
    fn leaf_hash_equals_kernel_semantic() {
        let mut s = 5u64;
        for &len in &[64usize, 128, 256, 512, 704, 768] {
            let row: Vec<u8> = (0..len).map(|_| rng(&mut s) as u8).collect();
            let salt: [u8; 16] = std::array::from_fn(|_| rng(&mut s) as u8);
            assert_eq!(leaf_hash(&row, Some(&salt)), leafn_reference(&row, Some(&salt)), "salted {len}");
            assert_eq!(leaf_hash(&row, None), leafn_reference(&row, None), "unsalted {len}");
            // and equals Flock's own generic leaf hash of row || salt
            let mut cat = row.clone();
            cat.extend_from_slice(&salt);
            assert_eq!(leaf_hash(&row, Some(&salt)), flock_core::merkle::hash_leaf(&cat, KIND));
        }
        // 32-lane Design Q leaf: 512 bytes of cells + 16 byte salt
        let cells: Vec<F> = (0..32).map(|i| F { lo: i as u64 * 77 + 1, hi: !(i as u64) }).collect();
        let salt = [9u8; 16];
        assert_eq!(leaf_of_cells(&cells, &salt), leafn_reference(&cells_to_bytes(&cells), Some(&salt)));
        // different salt, different leaf
        assert_ne!(leaf_of_cells(&cells, &salt), leaf_of_cells(&cells, &[8u8; 16]));
    }

    #[test]
    fn tree_matches_flock_and_multiproof_len() {
        let mut s = 11u64;
        let n = 64usize;
        let data: Vec<u8> = (0..n * 64).map(|_| rng(&mut s) as u8).collect();
        let stock = flock_core::merkle::merkle_tree(&data, n, KIND);
        let leaves: Vec<Hash> = (0..n).map(|i| leaf_hash(&data[i * 64..(i + 1) * 64], None)).collect();
        assert_eq!(build_tree(&leaves), stock);
        for _ in 0..50 {
            let mut pos: Vec<usize> = (0..7).map(|_| rng(&mut s) as usize % n).collect();
            pos.sort_unstable();
            pos.dedup();
            let proof = merkle_multi_proof_sorted(&stock, n, &pos);
            assert_eq!(proof.len(), multiproof_len(n, &pos));
        }
    }

    #[test]
    fn batched_hashes_equal_scalar_and_multiproof_equals_flock() {
        let mut s = 77u64;
        for n_rows in [1usize, 4, 5, 9, 16] {
            for cells in [1usize, 2, 16, 32] {
                let rows: Vec<Vec<F>> = (0..n_rows).map(|_| (0..cells).map(|_| F { lo: rng(&mut s), hi: rng(&mut s) }).collect()).collect();
                let salts: Vec<[u8; 16]> = (0..n_rows).map(|_| std::array::from_fn(|_| rng(&mut s) as u8)).collect();
                let refs: Vec<&[F]> = rows.iter().map(|r| &r[..]).collect();
                let b = leaf_hashes_batched(&refs, &salts);
                for i in 0..n_rows { assert_eq!(b[i], leaf_of_cells(&rows[i], &salts[i]), "leaf rows {n_rows} cells {cells} i {i}"); }
            }
            let pairs: Vec<(Hash, Hash)> = (0..n_rows).map(|_| (std::array::from_fn(|_| rng(&mut s) as u8), std::array::from_fn(|_| rng(&mut s) as u8))).collect();
            let b = hash_pairs_batched(&pairs);
            for i in 0..n_rows { assert_eq!(b[i], hash_pair(&pairs[i].0, &pairs[i].1, KIND)); }
        }
        // multiproof: accept/reject exactly as Flock's verifier on random trees, honest and corrupted
        for trial in 0..60u64 {
            let n = 1usize << (1 + trial % 8);
            let leaves: Vec<Hash> = (0..n).map(|_| std::array::from_fn(|_| rng(&mut s) as u8)).collect();
            let tree = build_tree(&leaves);
            let mut pos: Vec<usize> = (0..1 + (rng(&mut s) as usize % 9)).map(|_| rng(&mut s) as usize % n).collect();
            pos.sort_unstable(); pos.dedup();
            let proof = merkle_multi_proof_sorted(&tree, n, &pos);
            let lh: Vec<Hash> = pos.iter().map(|&p| leaves[p]).collect();
            let root = *tree.last().unwrap();
            assert!(verify_multiproof_batched(&root, n, &pos, &lh, &proof));
            assert!(verify_merkle_multi_proof(&root, n, &pos, &lh, &proof, KIND));
            for k in 0..proof.len() {
                let mut bad = proof.clone();
                bad[k][1] ^= 4;
                assert_eq!(verify_multiproof_batched(&root, n, &pos, &lh, &bad), verify_merkle_multi_proof(&root, n, &pos, &lh, &bad, KIND));
                assert!(!verify_multiproof_batched(&root, n, &pos, &lh, &bad));
            }
            let mut short = proof.clone();
            if short.pop().is_some() { assert!(!verify_multiproof_batched(&root, n, &pos, &lh, &short)); }
            let mut long = proof.clone(); long.push([0; 32]);
            assert!(!verify_multiproof_batched(&root, n, &pos, &lh, &long));
        }
    }

    fn forest_fixture() -> (Domain, Vec<Hash>, Forest, Vec<[u8; 16]>, Vec<Vec<F>>) {
        let dom = Domain { d: 6, trees: vec![(16, 16), (32, 32)], affine: true };
        let mut s = 21u64;
        let n = dom.n();
        let rows: Vec<Vec<F>> = (0..n).map(|_| (0..4).map(|_| F { lo: rng(&mut s), hi: rng(&mut s) }).collect()).collect();
        let salts: Vec<[u8; 16]> = (0..n).map(|_| std::array::from_fn(|_| rng(&mut s) as u8)).collect();
        let leaves: Vec<Hash> = (0..n).map(|i| leaf_of_cells(&rows[i], &salts[i])).collect();
        let f = Forest::from_leaves(&dom, &leaves);
        (dom, f.roots(), f, salts, rows)
    }

    #[test]
    fn forest_multiproof_accepts_and_rejects() {
        let (dom, roots, f, salts, rows) = forest_fixture();
        let q = vec![0usize, 1, 5, 15, 16, 17, 40, 47];
        let sib = f.open(&dom, &q);
        assert_eq!(sib.len(), forest_proof_len(&dom, &q));
        let lh: Vec<Hash> = q.iter().map(|&p| leaf_of_cells(&rows[p], &salts[p])).collect();
        assert!(verify_forest(&dom, &roots, &q, &lh, &sib));
        // tampered leaf (a cell changes)
        let mut bad = lh.clone();
        let mut r = rows[5].clone();
        r[2] += F::ONE;
        bad[2] = leaf_of_cells(&r, &salts[5]);
        assert!(!verify_forest(&dom, &roots, &q, &bad, &sib));
        // wrong salt
        let mut bad = lh.clone();
        bad[3] = leaf_of_cells(&rows[15], &[0u8; 16]);
        assert!(!verify_forest(&dom, &roots, &q, &bad, &sib));
        // tampered sibling, every one of them
        for i in 0..sib.len() {
            let mut s2 = sib.clone();
            s2[i][0] ^= 1;
            assert!(!verify_forest(&dom, &roots, &q, &lh, &s2), "sibling {i}");
        }
        // truncated / extended proof, wrong root, swapped trees
        assert!(!verify_forest(&dom, &roots, &q, &lh, &sib[..sib.len() - 1]));
        let mut ext = sib.clone();
        ext.push([0u8; 32]);
        assert!(!verify_forest(&dom, &roots, &q, &lh, &ext));
        let mut r2 = roots.clone();
        r2.swap(0, 1);
        assert!(!verify_forest(&dom, &r2, &q, &lh, &sib));
        // unsorted / duplicate positions are rejected
        let dup = vec![0usize, 0, 5];
        assert!(!verify_forest(&dom, &roots, &dup, &lh[..3], &sib));
    }
}
