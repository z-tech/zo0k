//! qverify: salted leaves, Merkle forests and multiproof checking for Design Q's oracles.
//!
//! PQ-MC: leaves and internal nodes are ark-mc (arkworks-rs/pq) BLAKE3 nodes with 28-byte digests, computed through the adapter
//! behind `zc::mc`: committed, opened and verified by the library. A node is bound to its tree size, height and index. This file
//! keeps the forest bookkeeping: which tree a position falls in and how many siblings each tree's multiproof has.
use crate::qverify_code::{Domain, F};
use crate::zc::Hash;

pub const SALT_BYTES: usize = 16;

/// Number of sibling hashes a multiproof holds for sorted unique `positions` in a tree of `n` leaves.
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

/// Verifier side: check the opened rows (`cells`, `cpr` cells per row, aligned with strictly ascending `sorted` global positions;
/// `salts` empty when unsalted) against the forest roots with the concatenated per-tree multiproofs `siblings`, tree by tree with
/// ark-mc's `verify_based`. Rejects on a wrong sibling count (the proof must be consumed exactly).
pub fn verify_forest(dom: &Domain, roots: &[Hash], sorted: &[usize], cells: &[F], cpr: usize, salts: &[[u8; SALT_BYTES]], siblings: &[Hash]) -> bool {
    if roots.len() != dom.trees.len() || cells.len() != sorted.len() * cpr || !(salts.is_empty() || salts.len() == sorted.len()) {
        return false;
    }
    if sorted.windows(2).any(|w| w[0] >= w[1]) || sorted.last().is_some_and(|&p| p >= dom.n()) {
        return false;
    }
    let local = split_positions(dom, sorted);
    let mut at = 0usize; // cursor into the rows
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
        let rows: Vec<&[u8]> = (at..at + cnt).map(|i| crate::qopen_code::cells_as_bytes(&cells[i * cpr..(i + 1) * cpr])).collect();
        let s = if salts.is_empty() { salts } else { &salts[at..at + cnt] };
        if !crate::zc::mc::verify_rows(&roots[ti], tree.1, cpr * 16, &local[ti], &rows, s, &siblings[sib..sib + need]) {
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
    fn opening_verifies_and_rejects_tampering() {
        let n = 64usize;
        let rows: Vec<u8> = (0..n * 512).map(|i| (i * 31 / 7) as u8).collect();
        let salts: Vec<u8> = (0..n * 16).map(|i| (i / 16) as u8).collect();
        let tree = crate::zc::mc::commit_rows(&rows, 512, salts.clone());
        let pos = [3usize, 4, 5, 40];
        let opened: Vec<&[u8]> = pos.iter().map(|&p| &rows[p * 512..(p + 1) * 512]).collect();
        let proof = tree.open(n, 512, &pos, &opened);
        assert_eq!(proof.len(), multiproof_len(n, &pos));
        let os: Vec<[u8; 16]> = pos.iter().map(|&p| tree.salt(p).unwrap()).collect();
        let root = tree.root();
        assert!(crate::zc::mc::verify_rows(&root, n, 512, &pos, &opened, &os, &proof));
        let mut bad = os.clone();
        bad[1] = [9u8; 16];
        assert!(!crate::zc::mc::verify_rows(&root, n, 512, &pos, &opened, &bad, &proof));
        assert!(!crate::zc::mc::verify_rows(&root, n, 512, &[3, 4, 6, 40], &opened, &os, &proof));
        let mut bp = proof.clone();
        bp[0][0] ^= 1;
        assert!(!crate::zc::mc::verify_rows(&root, n, 512, &pos, &opened, &os, &bp));
    }
}
