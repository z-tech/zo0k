//! qverify: salted leaves, Merkle forests and multiproof checking for Design Q's oracles.
//!
//! LEAF-HASH SEMANTIC (must agree with `DESIGN_Q/q_commit2.rs` / the `bizook_blake3_leafn` kernel, `leafn_reference` in
//! `apple_tree_scratch.patch`): the leaf is the BLAKE3 chaining value (non-root) of the single chunk `row || salt`, the salt a final
//! 16-byte block (block length 16, zero padded) carrying CHUNK_END. For a row of `64 nb` bytes this is exactly what the kernel computes;
//! for any other row length (the 16-byte cells of W2, G2, G_a: `cell || salt` is one 32-byte block) it is the same standard BLAKE3
//! single-chunk rule, which the kernel does not cover (the prover must use the generic path there). Rows up to 1008 bytes + salt fit
//! in one chunk. Internal nodes are `flock_core::merkle::hash_pair` (BLAKE3 parent chaining value), the flat tree layout and the
//! multiproof order are Flock's (`merkle_multi_proof_sorted` / `verify_merkle_multi_proof`), reused unchanged.
use crate::qverify_code::{Domain, F};
use flock_core::hash::HashKind;
use flock_core::merkle::{Hash, hash_pair, merkle_multi_proof_sorted, verify_merkle_multi_proof};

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
    use blake3::hazmat::HasherExt;
    let mut buf = Vec::with_capacity(row.len() + SALT_BYTES);
    buf.extend_from_slice(row);
    if let Some(s) = salt {
        buf.extend_from_slice(s);
    }
    assert!(!buf.is_empty() && buf.len() <= 1024, "leaf must be one BLAKE3 chunk");
    blake3::Hasher::new().update(&buf).finalize_non_root()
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
        if !verify_merkle_multi_proof(&roots[ti], tree.1, &local[ti], &leaf_hashes[at..at + cnt], &siblings[sib..sib + need], KIND) {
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

    /// scalar BLAKE3 reference of the `bizook_blake3_leafn` kernel (copied from `leafn_reference` in `apple_tree_scratch.patch`)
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
