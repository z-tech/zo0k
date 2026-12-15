//! qopen_merkle: salted row oracles with Merkle multiproofs (one tree per range of a `QDomain`).
//! UNPROVED prototype. Leaf `pos` of a tree is `BLAKE3-leaf( row bytes (16 * lanes) || salt (16 bytes) )`, parents are BLAKE3 parent
//! nodes: ark-mc's tree (`zc::mc`), committed, opened and verified by the library; multiproofs are its openings (sorted unique
//! positions, bottom-up). W2, G2 and G_a are one-lane oracles (32-byte leaves).
use crate::qopen_code::{Encoded, QDomain, F, cells_as_bytes, f_from_bytes};
use crate::zc::Hash;

pub const SALT_BYTES: usize = 16;

/// A committed oracle: the encoded rows, the salts, and one flat Merkle tree per range of the domain.
pub struct Oracle {
    pub lanes: usize,
    pub domain: QDomain,
    pub enc: Encoded,
    /// one ark-mc tree per range of the domain; a tree holds its rows' salts
    pub trees: Vec<crate::zc::mc::Tree>,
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

impl Oracle {
    /// Build the trees. `salts` must hold `16 * n` bytes in position order (empty: unsalted). Takes ownership of the encoded buffer.
    pub fn commit(enc: Encoded, domain: QDomain, salts: Vec<u8>) -> Self {
        let lanes = enc.lanes;
        assert_eq!(salts.len(), if crate::zc::salted() { domain.n() * SALT_BYTES } else { 0 });
        let offs = domain.tree_offsets();
        let trees = domain.trees.iter().enumerate().map(|(t, &(start, len))| {
            // rows are contiguous in the encoded buffer: hashed where they lie
            crate::zc::mc::commit_rows(cells_as_bytes(&enc.data[start * lanes..(start + len) * lanes]), lanes * 16, if salts.is_empty() { Vec::new() } else { salts[offs[t] * SALT_BYTES..(offs[t] + len) * SALT_BYTES].to_vec() })
        }).collect();
        Self { lanes, domain, enc, trees }
    }

    pub fn roots(&self) -> Vec<Hash> { self.trees.iter().map(|t| t.root()).collect() }

    pub fn row(&self, pos: usize) -> &[F] { self.enc.row(self.domain.ambient(pos)) }

    /// Open sorted, unique positions: rows, salts and one multiproof per tree.
    pub fn open(&self, positions: &[usize]) -> Opening {
        debug_assert!(positions.windows(2).all(|w| w[0] < w[1]));
        let mut rows = Vec::with_capacity(positions.len() * self.lanes);
        let mut salts = Vec::with_capacity(positions.len());
        let mut per_tree: Vec<Vec<usize>> = vec![Vec::new(); self.trees.len()];
        for &p in positions {
            rows.extend_from_slice(self.row(p));
            let (t, i) = self.domain.locate(p);
            if let Some(s) = self.trees[t].salt(i) { salts.push(s); }
            per_tree[t].push(i);
        }
        let proofs = per_tree.iter().enumerate().map(|(t, idx)| {
            if idx.is_empty() { return Vec::new(); }
            let (start, len) = self.domain.trees[t];
            let opened: Vec<&[u8]> = idx.iter().map(|&i| cells_as_bytes(self.enc.row(start + i))).collect();
            self.trees[t].open(len, self.lanes * 16, idx, &opened)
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
    let mut at = 0usize;
    for (t, tree) in domain.trees.iter().enumerate() {
        let cnt = op.pos[at..].iter().take_while(|&&p| domain.locate(p).0 == t).count();
        if cnt == 0 {
            if !op.proofs[t].is_empty() { return false; }
            continue;
        }
        let idx: Vec<usize> = op.pos[at..at + cnt].iter().map(|&p| domain.locate(p).1).collect();
        let rows: Vec<&[u8]> = (at..at + cnt).map(|i| cells_as_bytes(&op.rows[i * lanes..(i + 1) * lanes])).collect();
        let salts = if unsalted { &op.salts[..] } else { &op.salts[at..at + cnt] };
        if !crate::zc::mc::verify_rows(&roots[t], tree.1, lanes * 16, &idx, &rows, salts, &op.proofs[t]) { return false; }
        at += cnt;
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
