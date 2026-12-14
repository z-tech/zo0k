//! qopen_leaf: the tree over salted rows of an opening oracle. Leaves and parents are ark-mc nodes (zc.rs, `mc`).
use crate::qopen_code::{F, cells_as_bytes};
use flock_core::merkle::Hash;

/// `out[i]` = leaf `i` of a tree of `out.len()` leaves over `rows[i*lanes..(i+1)*lanes]` and `salts[16 i..16 i + 16]`.
pub fn hash_salted_rows(rows: &[F], lanes: usize, salts: &[u8], out: &mut [Hash]) {
    assert_eq!(rows.len(), out.len() * lanes);
    crate::zc::leaves_into(cells_as_bytes(rows), lanes * 16, salts, out);
}

/// Tree over salted rows.
pub fn salted_tree(rows: &[F], lanes: usize, salts: &[u8], n: usize) -> Vec<Hash> {
    let mut tree = crate::zc::tree_buf(n);
    hash_salted_rows(rows, lanes, salts, &mut tree[..n]);
    crate::zc::tree_fill_parents_sub(&mut tree, n);
    tree
}
