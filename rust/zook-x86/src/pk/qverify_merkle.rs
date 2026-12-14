//! qverify: salted leaves, Merkle forests and multiproof checking for Design Q's oracles.
//!
//! PQ-MC: leaves and internal nodes are ark-mc (arkworks-rs/pq) BLAKE3 nodes with 28-byte digests, computed through the adapter
//! in zc.rs (`zc::mc`). A node is bound to its tree size, height and index. The flat tree layout and the multiproof order are
//! Flock's (`merkle_multi_proof_sorted`), reused unchanged.
use crate::qverify_code::{Domain, F};
use flock_core::merkle::Hash; use crate::zc::merkle_multi_proof_sorted;

pub const SALT_BYTES: usize = 16;

pub fn cells_to_bytes(cells: &[F]) -> Vec<u8> {
    let mut v = Vec::with_capacity(cells.len() * 16);
    for c in cells {
        v.extend_from_slice(&c.lo.to_le_bytes());
        v.extend_from_slice(&c.hi.to_le_bytes());
    }
    v
}

/// Leaf `idx` of a tree of `n` leaves over `row` (and `salt`, when salted).
pub fn leaf_hash(n: usize, idx: usize, row: &[u8], salt: Option<&[u8; SALT_BYTES]>) -> Hash {
    let mut o = [[0u8; 32]];
    crate::zc::mc::leaves(n, idx, row, row.len(), salt.map_or(&[][..], |s| &s[..]), &mut o);
    o[0]
}

pub fn leaf_of_cells(n: usize, idx: usize, cells: &[F], salt: &[u8; SALT_BYTES]) -> Hash {
    leaf_hash(n, idx, &cells_to_bytes(cells), Some(salt))
}

/// Flat tree (leaves, then each level up, root last), as `flock_core::merkle::merkle_tree` lays it out.
pub fn build_tree(leaves: &[Hash]) -> Vec<Hash> { crate::zc::tree_from_leaves(leaves.to_vec()) }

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

/// Leaf hashes of opened rows: `rows[i]` is leaf `idx[i]` of a tree of `ns[i]` leaves (equal row lengths; salts empty when unsalted).
pub fn leaf_hashes_batched(rows: &[&[F]], salts: &[[u8; SALT_BYTES]], ns: &[usize], idx: &[usize]) -> Vec<Hash> {
    let unsalted = !crate::zc::salted();
    assert!(rows.len() == ns.len() && rows.len() == idx.len() && salts.len() == if unsalted { 0 } else { rows.len() });
    let mut out = vec![[0u8; 32]; rows.len()];
    let mut i = 0;
    while i < rows.len() {
        let mut j = i + 1;
        while j < rows.len() && ns[j] == ns[i] && rows[j].len() == rows[i].len() { j += 1; }
        let data: Vec<u8> = rows[i..j].iter().flat_map(|r| cells_to_bytes(r)).collect();
        let sb: Vec<u8> = if unsalted { Vec::new() } else { salts[i..j].concat() };
        crate::zc::mc::leaves_at(ns[i], &idx[i..j], &data, rows[i].len() * 16, &sb, &mut out[i..j]);
        i = j;
    }
    out
}

/// Multiproof check in the order of `flock_core::merkle::verify_merkle_multi_proof` (same exact-consumption rule), each level's
/// parents in one ark-mc call. `positions` strictly ascending and in range, `proof` consumed exactly.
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
    // a node is 28 bytes; its in-memory zero tail must be zero (the baseline rejected a set tail through the hash input)
    if proof.iter().any(|h| h[crate::zc::NODE_BYTES..] != [0u8; 4]) {
        return false;
    }
    if n == 1 {
        return proof.is_empty() && leaf_hashes[0] == *root;
    }
    let mut act: Vec<(usize, Hash)> = positions.iter().copied().zip(leaf_hashes.iter().copied()).collect();
    let mut pi = 0usize;
    let mut len = n;
    let mut pairs: Vec<Hash> = Vec::with_capacity(2 * act.len());
    let mut next: Vec<(usize, Hash)> = Vec::with_capacity(act.len());
    let (mut k, mut pidx, mut hs) = (1usize, Vec::with_capacity(act.len()), Vec::with_capacity(act.len()));
    while len > 1 {
        pairs.clear();
        next.clear();
        let mut i = 0;
        while i < act.len() {
            let (p, h) = act[i];
            if i + 1 < act.len() && act[i + 1].0 == (p ^ 1) {
                pairs.push(h); pairs.push(act[i + 1].1);
                i += 2;
            } else {
                if pi >= proof.len() {
                    return false;
                }
                let sib = proof[pi];
                pi += 1;
                if p & 1 == 0 { pairs.push(h); pairs.push(sib); } else { pairs.push(sib); pairs.push(h); }
                i += 1;
            }
            next.push((p >> 1, [0u8; 32]));
        }
        pidx.clear();
        pidx.extend(next.iter().map(|x| x.0));
        hs.resize(next.len(), [0u8; 32]);
        crate::zc::mc::parents_at(n, k, &pidx, &pairs, &mut hs);
        for (nx, h) in next.iter_mut().zip(&hs) {
            nx.1 = *h;
        }
        std::mem::swap(&mut act, &mut next);
        len >>= 1;
        k += 1;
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

    #[test]
    fn multiproof_matches_tree_and_rejects_tampering() {
        let n = 64usize;
        let rows: Vec<Vec<u8>> = (0..n).map(|i| (0..512).map(|b| (i * 31 + b) as u8).collect()).collect();
        let salts: Vec<[u8; 16]> = (0..n).map(|i| [i as u8; 16]).collect();
        let leaves: Vec<Hash> = (0..n).map(|i| leaf_hash(n, i, &rows[i], Some(&salts[i]))).collect();
        let tree = build_tree(&leaves);
        assert_eq!(tree[n], crate::zc::parent28(n, 1, 0, &leaves[0], &leaves[1]));
        let pos = [3usize, 4, 5, 40];
        let lh: Vec<Hash> = pos.iter().map(|&p| leaves[p]).collect();
        let proof = merkle_multi_proof_sorted(&tree, n, &pos);
        let root = *tree.last().unwrap();
        assert!(verify_multiproof_batched(&root, n, &pos, &lh, &proof));
        let mut bad = lh.clone();
        bad[1] = leaf_hash(n, 4, &rows[4], Some(&[9u8; 16]));
        assert!(!verify_multiproof_batched(&root, n, &pos, &bad, &proof));
        bad = lh.clone();
        bad[1] = leaf_hash(n, 5, &rows[4], Some(&salts[4]));
        assert!(!verify_multiproof_batched(&root, n, &pos, &bad, &proof));
        let mut bp = proof.clone();
        bp[0][0] ^= 1;
        assert!(!verify_multiproof_batched(&root, n, &pos, &lh, &bp));
    }
}
