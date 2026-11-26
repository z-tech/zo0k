//! Row-leaf Merkle tree. Leaf i commits to one whole row of the interleaved
//! codeword (all column values at point i). Openings are verified against the
//! 2^CAP nodes of level CAP, which the proof carries once per tree.
//!
//! leaf = SHA256("bz3-leaf" || tree id || log2(rows) || columns (u16 LE) || index (u32 LE) || row values)
//! node = SHA256("bz3-node" || left || right)
use crate::field::{as_bytes, F128};
use crate::sha::{sha256, sha256_many, Hash};

pub const CAP: usize = 7;

fn leaf_prefix(tree: u8, log: usize, cols: usize, index: usize) -> [u8; 16] {
    let mut p = [0u8; 16];
    p[..8].copy_from_slice(b"bz3-leaf");
    p[8] = tree;
    p[9] = log as u8;
    p[10..12].copy_from_slice(&(cols as u16).to_le_bytes());
    p[12..16].copy_from_slice(&(index as u32).to_le_bytes());
    p
}
/// Hash of one row; the verifier's path.
pub fn leaf_hash(tree: u8, log: usize, index: usize, row: &[F128]) -> Hash {
    sha256(&[&leaf_prefix(tree, log, row.len(), index), as_bytes(row)])
}
pub fn node_hash(left: &Hash, right: &Hash) -> Hash {
    sha256(&[b"bz3-node", left, right])
}
/// Leaf hashes of a column-major matrix (`cols` columns of 2^log values each).
pub fn hash_rows(tree: u8, log: usize, cols: usize, matrix: &[F128]) -> Vec<Hash> {
    let rows = 1usize << log;
    assert!(matrix.len() == cols * rows && cols <= u16::MAX as usize && log <= 32);
    let mut out = vec![[0u8; 32]; rows];
    crate::work::chunks(&mut out, 2048, 8192, |chunk, out| {
        sha256_many(
            16 + 16 * cols,
            |i, buf| {
                let i = chunk * 2048 + i;
                buf[..16].copy_from_slice(&leaf_prefix(tree, log, cols, i));
                for c in 0..cols {
                    buf[16 + 16 * c..32 + 16 * c].copy_from_slice(&matrix[c * rows + i].to_bytes());
                }
            },
            out,
        );
    });
    out
}
fn hash_level(children: &[Hash]) -> Vec<Hash> {
    let mut out = vec![[0u8; 32]; children.len() / 2];
    crate::work::chunks(&mut out, 2048, 8192, |chunk, out| {
        sha256_many(
            72,
            |i, buf| {
                let i = chunk * 2048 + i;
                buf[..8].copy_from_slice(b"bz3-node");
                buf[8..40].copy_from_slice(&children[2 * i]);
                buf[40..72].copy_from_slice(&children[2 * i + 1]);
            },
            out,
        );
    });
    out
}

pub struct Tree {
    pub log: usize,
    levels: Vec<Vec<Hash>>, // levels[h] has 2^(log-h) nodes; levels[0] are the leaves
}
impl Tree {
    pub fn build(leaves: Vec<Hash>) -> Self {
        assert!(leaves.len().is_power_of_two());
        let log = leaves.len().trailing_zeros() as usize;
        let mut levels = vec![leaves];
        for h in 0..log {
            let next = hash_level(&levels[h]);
            levels.push(next);
        }
        Self { log, levels }
    }
    pub fn root(&self) -> Hash {
        self.levels[self.log][0]
    }
    /// The 2^min(CAP, log) nodes that openings are checked against.
    pub fn cap(&self) -> &[Hash] {
        &self.levels[self.log - cap_log(self.log)]
    }
    /// Siblings from the leaf level up to, and excluding, the cap level.
    pub fn path(&self, index: usize, out: &mut Vec<u8>) {
        for h in 0..self.log - cap_log(self.log) {
            out.extend_from_slice(&self.levels[h][(index >> h) ^ 1]);
        }
    }
}
pub fn cap_log(log: usize) -> usize {
    CAP.min(log)
}
pub fn path_len(log: usize) -> usize {
    32 * (log - cap_log(log))
}
/// Root implied by a full level of cap nodes.
pub fn root_from_cap(cap: &[Hash]) -> Hash {
    assert!(cap.len().is_power_of_two());
    let mut level = cap.to_vec();
    while level.len() > 1 {
        level = level
            .chunks_exact(2)
            .map(|p| node_hash(&p[0], &p[1]))
            .collect();
    }
    level[0]
}
/// Check that `leaf` sits at `index` below the given cap nodes.
pub fn check_path(leaf: Hash, index: usize, log: usize, path: &[u8], cap: &[Hash]) -> bool {
    let height = log - cap_log(log);
    if path.len() != 32 * height || cap.len() != 1 << cap_log(log) || index >> log != 0 {
        return false;
    }
    let mut node = leaf;
    for h in 0..height {
        let sibling: Hash = path[32 * h..32 * h + 32].try_into().unwrap();
        node = if (index >> h) & 1 == 0 {
            node_hash(&node, &sibling)
        } else {
            node_hash(&sibling, &node)
        };
    }
    node == cap[index >> height]
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sha::Rng;
    #[test]
    fn open_and_verify_every_shape() {
        let mut rng = Rng::from_seed([9; 32]);
        for (log, cols) in [(0usize, 1usize), (1, 3), (5, 2), (7, 16), (9, 16), (11, 5)] {
            let rows = 1usize << log;
            let matrix = rng.fields(cols * rows);
            let leaves = hash_rows(3, log, cols, &matrix);
            let row = |i: usize| -> Vec<F128> { (0..cols).map(|c| matrix[c * rows + i]).collect() };
            for i in [0, rows / 2, rows - 1] {
                assert_eq!(leaves[i], leaf_hash(3, log, i, &row(i)));
            }
            let tree = Tree::build(leaves);
            assert_eq!(root_from_cap(tree.cap()), tree.root());
            assert_eq!(tree.cap().len(), 1 << cap_log(log));
            for i in (0..rows).step_by((rows / 13).max(1)) {
                let mut path = Vec::new();
                tree.path(i, &mut path);
                assert_eq!(path.len(), path_len(log));
                let leaf = leaf_hash(3, log, i, &row(i));
                assert!(check_path(leaf, i, log, &path, tree.cap()));
                if rows > 1 {
                    assert!(!check_path(leaf, (i + 1) % rows, log, &path, tree.cap()));
                    assert!(!check_path(
                        leaf_hash(2, log, i, &row(i)),
                        i,
                        log,
                        &path,
                        tree.cap()
                    ));
                    let mut other = row(i);
                    other[cols - 1] += F128::ONE;
                    assert!(!check_path(
                        leaf_hash(3, log, i, &other),
                        i,
                        log,
                        &path,
                        tree.cap()
                    ));
                }
                if !path.is_empty() {
                    let mut bad = path.clone();
                    bad[5] ^= 1;
                    assert!(!check_path(leaf, i, log, &bad, tree.cap()));
                    assert!(!check_path(
                        leaf,
                        i,
                        log,
                        &path[..path.len() - 32],
                        tree.cap()
                    ));
                }
            }
        }
    }
}
