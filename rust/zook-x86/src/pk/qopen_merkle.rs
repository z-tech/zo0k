//! qopen_merkle: salted row oracles with Merkle multiproofs (one tree per range of a `QDomain`).
//! UNPROVED prototype. Leaf `pos` of a tree is `BLAKE3-leaf( row bytes (16 * lanes) || salt (16 bytes) )`, parents are BLAKE3 parent
//! nodes, exactly the vendored `flock_core::merkle` tree (flat layout, leaves first); multiproofs are the vendored ones (sorted unique
//! positions, bottom-up). W2, G2 and G_a are one-lane oracles (32-byte leaves).
use crate::qopen_code::{Encoded, QDomain, F, cells_as_bytes, f_from_bytes};
use flock_core::merkle::Hash;

pub const SALT_BYTES: usize = 16;

/// A committed oracle: the encoded rows, the salts, and one flat Merkle tree per range of the domain.
pub struct Oracle {
    pub lanes: usize,
    pub domain: QDomain,
    pub enc: Encoded,
    /// salts in domain-position order, `n * 16` bytes
    pub salts: Vec<u8>,
    pub trees: Vec<Vec<Hash>>,
}

/// The rows a verifier needs for a set of sorted, unique positions.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Opening {
    pub pos: Vec<usize>,
    /// `pos.len() * lanes` cells
    pub rows: Vec<F>,
    pub salts: Vec<[u8; SALT_BYTES]>,
    /// one multiproof per tree of the domain (empty when no queried position lies in the tree)
    pub proofs: Vec<Vec<Hash>>,
}

impl Opening {
    /// serialized size: cells, salts and siblings (the positions are re-derived by the verifier from the transcript)
    /// siblings of all trees, tree after tree: the flat `siblings` of `qverify_proof::Opening`
    pub fn flat_siblings(&self) -> Vec<Hash> { self.proofs.iter().flatten().copied().collect() }
    pub fn bytes(&self) -> usize { self.rows.len() * 16 + self.salts.len() * SALT_BYTES + self.proofs.iter().map(|p| p.len() * crate::zc::NODE_BYTES).sum::<usize>() }
}

fn leaf_bytes_into(out: &mut [u8], row: &[F], salt: &[u8]) {
    let rb = row.len() * 16;
    out[..rb].copy_from_slice(cells_as_bytes(row));
    out[rb..rb + SALT_BYTES].copy_from_slice(salt);
}

impl Oracle {
    /// Build the trees (BLAKE3). `salts` must hold `16 * n` bytes in position order. Takes ownership of the encoded buffer.
    pub fn commit(enc: Encoded, domain: QDomain, salts: Vec<u8>) -> Self {
        let lanes = enc.lanes;
        assert_eq!(salts.len(), if crate::zc::salted() { domain.n() * SALT_BYTES } else { 0 });
        let mut trees = Vec::with_capacity(domain.trees.len());
        let offs = domain.tree_offsets();
        for (t, &(start, len)) in domain.trees.iter().enumerate() {
            let salt_t = crate::zc::salt_rows(&salts, offs[t], len);
            // rows are contiguous in the encoded buffer: hash them in place (batched kernel on Apple AArch64)
            trees.push(crate::qopen_leaf::salted_tree(&enc.data[start * lanes..(start + len) * lanes], lanes, salt_t, len));
        }
        Self { lanes, domain, enc, salts, trees }
    }

    pub fn roots(&self) -> Vec<Hash> { self.trees.iter().map(|t| *t.last().unwrap()).collect() }

    pub fn row(&self, pos: usize) -> &[F] { self.enc.row(self.domain.ambient(pos)) }

    pub fn salt(&self, pos: usize) -> [u8; SALT_BYTES] { self.salts[pos * SALT_BYTES..(pos + 1) * SALT_BYTES].try_into().unwrap() }

    /// Open sorted, unique positions: rows, salts and one multiproof per tree.
    pub fn open(&self, positions: &[usize]) -> Opening {
        debug_assert!(positions.windows(2).all(|w| w[0] < w[1]));
        let mut rows = Vec::with_capacity(positions.len() * self.lanes);
        let mut salts = Vec::with_capacity(positions.len());
        let mut per_tree: Vec<Vec<usize>> = vec![Vec::new(); self.trees.len()];
        for &p in positions {
            rows.extend_from_slice(self.row(p));
            if !self.salts.is_empty() { salts.push(self.salt(p)); }
            let (t, i) = self.domain.locate(p);
            per_tree[t].push(i);
        }
        let proofs = per_tree.iter().enumerate().map(|(t, idx)| {
            if idx.is_empty() { Vec::new() } else { crate::zc::merkle_multi_proof_sorted(&self.trees[t], self.domain.trees[t].1, idx) }
        }).collect();
        Opening { pos: positions.to_vec(), rows, salts, proofs }
    }
}

/// Verify an opening against the roots of the domain's trees. The positions inside `op` must be sorted, unique and in range.
pub fn verify_opening(roots: &[Hash], domain: &QDomain, lanes: usize, op: &Opening) -> bool {
    if roots.len() != domain.trees.len() || op.proofs.len() != roots.len() { return false; }
    let unsalted = !crate::zc::salted();
    if op.rows.len() != op.pos.len() * lanes || op.salts.len() != if unsalted { 0 } else { op.pos.len() } { return false; }
    if op.pos.windows(2).any(|w| w[0] >= w[1]) || op.pos.iter().any(|&p| p >= domain.n()) { return false; }
    let mut per_tree: Vec<(Vec<usize>, Vec<Hash>)> = vec![(Vec::new(), Vec::new()); roots.len()];
    let mut buf = vec![0u8; lanes * 16 + if unsalted { 0 } else { SALT_BYTES }];
    for (i, &p) in op.pos.iter().enumerate() {
        if unsalted { buf.copy_from_slice(cells_as_bytes(&op.rows[i * lanes..(i + 1) * lanes])); }
        else { leaf_bytes_into(&mut buf, &op.rows[i * lanes..(i + 1) * lanes], &op.salts[i]); }
        let (t, idx) = domain.locate(p);
        per_tree[t].0.push(idx);
        per_tree[t].1.push(crate::zc::leaf28(domain.trees[t].1, idx, &buf));
    }
    for t in 0..roots.len() {
        let (idx, hs) = &per_tree[t];
        if idx.is_empty() {
            if !op.proofs[t].is_empty() { return false; }
            continue;
        }
        if !crate::qverify_merkle::verify_multiproof_batched(&roots[t], domain.trees[t].1, idx, hs, &op.proofs[t]) { return false; }
    }
    true
}

/// Row of an opening for a position (`None` if the position was not opened).
pub fn opened_row<'a>(op: &'a Opening, lanes: usize, pos: usize) -> Option<&'a [F]> {
    op.pos.binary_search(&pos).ok().map(|i| &op.rows[i * lanes..(i + 1) * lanes])
}

pub fn salt_from_slice(b: &[u8]) -> [u8; SALT_BYTES] { b.try_into().unwrap() }
#[allow(dead_code)]
fn _unused(b: &[u8]) -> F { f_from_bytes(b) }

#[cfg(test)]
mod tests {
    use super::*;
    use crate::qopen_code::*;
    use flock_core::merkle;

    fn make(lanes: usize, d: usize, seed: u8) -> Oracle {
        let mut r = QRand::from_seed([seed; 32]);
        let coeffs = r.vec(lanes * (1 << (d - 1)));
        let enc = encode_upper_fast(&coeffs, lanes, d);
        let dom = QDomain::upper_half(d);
        let mut salts = vec![0u8; dom.n() * SALT_BYTES];
        r.fill(&mut salts);
        Oracle::commit(enc, dom, salts)
    }

    #[test]
    fn openings_verify_and_tampering_fails() {
        for &(lanes, d) in &[(1usize, 6usize), (4, 7), (16, 8)] {
            let o = make(lanes, d, 5);
            let roots = o.roots();
            let n = o.domain.n();
            let pos: Vec<usize> = vec![0, 1, 5, 17 % n, n / 2, n - 2, n - 1];
            let mut pos: Vec<usize> = pos; pos.sort_unstable(); pos.dedup();
            let op = o.open(&pos);
            assert!(verify_opening(&roots, &o.domain, lanes, &op));
            // tamper a cell, a salt, a sibling, a position
            let mut bad = op.clone(); bad.rows[0] = bad.rows[0] + F::ONE;
            assert!(!verify_opening(&roots, &o.domain, lanes, &bad));
            let mut bad = op.clone(); bad.salts[1][0] ^= 1;
            assert!(!verify_opening(&roots, &o.domain, lanes, &bad));
            let mut bad = op.clone(); bad.proofs[0][0][3] ^= 1;
            assert!(!verify_opening(&roots, &o.domain, lanes, &bad));
            let mut bad = op.clone(); bad.pos[0] = 3;
            assert!(!verify_opening(&roots, &o.domain, lanes, &bad));
            let mut bad = op.clone(); bad.proofs[0].pop();
            assert!(!verify_opening(&roots, &o.domain, lanes, &bad));
        }
    }

    /// Interoperability with the verifier worker's `qverify_merkle`: same leaf hash (cells little-endian || 16-byte salt), same flat trees,
    /// same multiproof siblings (flattened tree by tree), for 16-lane rows and for one-cell oracles.
    #[test]
    fn matches_qverify_merkle_leaves_trees_and_siblings() {
        use crate::qverify_merkle as qm;
        for &(lanes, d) in &[(16usize, 7usize), (1, 6), (32, 6)] {
            let o = make(lanes, d, 11);
            let n = o.domain.n();
            let leaves: Vec<Hash> = (0..n).map(|p| qm::leaf_of_cells(n, p, o.row(p), &o.salt(p))).collect();
            assert_eq!(qm::build_tree(&leaves), o.trees[0], "lanes {lanes}");
            let pos = vec![1usize, 2, 9, n / 2, n - 1];
            let op = o.open(&pos);
            let want = crate::zc::merkle_multi_proof_sorted(&qm::build_tree(&leaves), n, &pos);
            assert_eq!(op.flat_siblings(), want);
            assert_eq!(qm::multiproof_len(n, &pos), want.len());
        }
    }

    #[test]
    fn forest_openings_across_trees() {
        let mut r = QRand::from_seed([9; 32]);
        let (lanes, dim) = (2usize, 9usize);
        let rows = 200usize;
        let msg = r.vec(rows * lanes);
        let enc = encode_sixteenths(&msg, lanes, dim, 6);
        let dom = QDomain::sixteenths(dim, 6);
        let mut salts = vec![0u8; dom.n() * SALT_BYTES];
        r.fill(&mut salts);
        let o = Oracle::commit(enc, dom, salts);
        assert_eq!(o.roots().len(), 2);
        let n = o.domain.n();
        let pos = vec![0, 3, 63, 64, 65, n / 2, n - 1];
        let op = o.open(&pos);
        assert!(verify_opening(&o.roots(), &o.domain, lanes, &op));
        // only-second-tree query: first proof empty
        let op2 = o.open(&[n - 3, n - 1]);
        assert!(op2.proofs[0].is_empty() && !op2.proofs[1].is_empty());
        assert!(verify_opening(&o.roots(), &o.domain, lanes, &op2));
    }
}
