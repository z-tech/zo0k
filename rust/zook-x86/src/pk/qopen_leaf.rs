//! qopen_leaf: batched BLAKE3 hashing of salted rows and Merkle levels, without assembling the leaves.
//! A leaf is the BLAKE3 chunk `row || salt` (row = `16 * lanes` bytes, salt = 16 bytes), exactly `flock_core::merkle::hash_leaf` of the
//! concatenation; parents are BLAKE3 parent nodes (`hash_pair`). On Apple AArch64 the leaves go through the two-state NEON kernel of
//! `DESIGN_Q/zook_blake3_leafn_macos.S` (derived from the Apple tree's own 1 KiB kernel; checked bit for bit against `hash_leaf`
//! in the tests below and in `DESIGN_Q/q_leaf.rs`), eight leaves at a time; parents go through `blake3::platform::Platform::hash_many`.
//! Elsewhere (and for rows that are not a multiple of 64 bytes) the generic path is used. The assembly is included from the DESIGN_Q
//! directory of the repository (not copied).
use crate::qopen_code::{F, cells_as_bytes};
use flock_core::hash::HashKind;
use flock_core::merkle::Hash;
// HASH_GEOM: leaves and parents are the 28-byte keyed nodes of zc.rs (`leaf28`, `parent28`).

// E2E COPY: the global_asm! include of zook_blake3_leafn_macos.S is removed: the scratch tree's flock-core already assembles the
// byte-identical file (merkle/blake3_neon_apple.rs) and exports the same symbol; a second copy would be a duplicate symbol.

#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
unsafe extern "C" {
    fn zook_blake3_hash8_neon_leafn(data: *const u8, salts: *const u8, out: *mut u8, groups: usize, nb: usize);
}

const IV: [u32; 8] = [0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19];

/// `out[i] = hash_leaf(rows[i*lanes..(i+1)*lanes] bytes || salts[16 i..16 i + 16])`; `rows` is contiguous, `out.len()` leaves.
pub fn hash_salted_rows(rows: &[F], lanes: usize, salts: &[u8], out: &mut [Hash]) {
    let n = out.len();
    assert_eq!(rows.len(), n * lanes);
    let unsalted = !crate::zc::salted(); // ZK_OFF >= 1: leaf = chunk CV of the row alone
    assert_eq!(salts.len(), if unsalted { 0 } else { n * 16 });
    let row_bytes = lanes * 16;
    let mut done = 0usize;
    #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
    if row_bytes % 64 == 0 && row_bytes + 64 <= 1024 {
        let groups = n / 8;
        if groups > 0 {
            // SAFETY: each group reads 8 * row_bytes data bytes and 8 * 16 salt bytes and writes 8 * 32 bytes, all inside the slices.
            unsafe { zook_blake3_hash8_neon_leafn(cells_as_bytes(rows).as_ptr(), salts.as_ptr(), out.as_mut_ptr().cast(), groups, row_bytes / 64) };
            done = groups * 8;
        }
    }
    #[cfg(not(all(target_arch = "aarch64", target_os = "macos")))]
    if row_bytes % 64 == 0 && row_bytes + 64 <= 1024 && n > 0 {
        crate::zc::leaves_into(cells_as_bytes(rows), row_bytes, salts, out);
        done = n;
    }
    // T12: rows that are not a whole number of 64-byte blocks (the 17-lane last level, the 2-lane W2|G2) take the generic
    // one-leaf hash; it ran serially (0.66 ms for 2,048 leaves of 288 bytes). Same leaf function, leaves in parallel.
    let one = |i: usize, o: &mut flock_core::merkle::Hash, buf: &mut [u8]| {
        buf[..row_bytes].copy_from_slice(cells_as_bytes(&rows[i * lanes..(i + 1) * lanes]));
        if !unsalted { buf[row_bytes..].copy_from_slice(&salts[i * 16..(i + 1) * 16]); }
        *o = crate::zc::leaf28(buf);
    };
    if n - done >= 256 && crate::envflag("ZC_LEAF_PAR", true) {
        use rayon::prelude::*;
        out[done..].par_chunks_mut(64).enumerate().for_each(|(c, oc)| {
            let mut buf = vec![0u8; row_bytes + if unsalted { 0 } else { 16 }];
            for (j, o) in oc.iter_mut().enumerate() { one(done + c * 64 + j, o, &mut buf); }
        });
    } else {
        let mut buf = vec![0u8; row_bytes + if unsalted { 0 } else { 16 }];
        for i in done..n { one(i, &mut out[i], &mut buf); }
    }
}

/// `write[i] = parent(read[2i], read[2i+1])`
pub fn hash_parents(read: &[Hash], write: &mut [Hash]) {
    assert_eq!(read.len(), 2 * write.len());
    let plat = blake3::platform::Platform::detect();
    let mut pairs = [[0u8; 64]; 16];
    for (outs, ins) in write.chunks_mut(16).zip(read.chunks(32)) {
        let n = outs.len();
        for i in 0..n {
            pairs[i][..32].copy_from_slice(&ins[2 * i]);
            pairs[i][32..].copy_from_slice(&ins[2 * i + 1]);
        }
        let refs: Vec<&[u8; 64]> = pairs[..n].iter().collect();
        let mut o = [0u8; 16 * 32];
        plat.hash_many(&refs, crate::zc::node_key_words(), 0, blake3::IncrementCounter::No, 4 | crate::zc::F_KEYED, 0, 0, &mut o[..n * 32]);
        for i in 0..n { outs[i].copy_from_slice(&o[i * 32..(i + 1) * 32]); crate::zc::trunc(&mut outs[i]); }
    }
}

/// Flat tree (leaves first, then each level, root last: the layout of `flock_core::merkle::merkle_tree`) over `n` leaves whose
/// hashes are already in `leaf_hashes`.
pub fn tree_from_leaf_hashes(leaf_hashes: Vec<Hash>) -> Vec<Hash> {
    #[cfg(not(all(target_arch = "aarch64", target_os = "macos")))]
    { return crate::zc::tree_from_leaves(leaf_hashes); }
    let n = leaf_hashes.len();
    assert!(n.is_power_of_two());
    let mut tree = leaf_hashes;
    tree.resize(2 * n - 1, [0u8; 32]);
    let (mut start, mut len) = (0usize, n);
    while len > 1 {
        let (read, rest) = tree[start..].split_at_mut(len);
        hash_parents(read, &mut rest[..len / 2]);
        start += len;
        len /= 2;
    }
    tree
}

/// Tree over salted rows without assembling leaves.
pub fn salted_tree(rows: &[F], lanes: usize, salts: &[u8], n: usize) -> Vec<Hash> {
    #[cfg(not(all(target_arch = "aarch64", target_os = "macos")))]
    {
        let mut tree = crate::zc::tree_buf(n);
        hash_salted_rows(rows, lanes, salts, &mut tree[..n]);
        crate::zc::tree_fill_parents_sub(&mut tree, n);
        return tree;
    }
    #[allow(unreachable_code)]
    let mut leaves = vec![[0u8; 32]; n];
    hash_salted_rows(rows, lanes, salts, &mut leaves);
    tree_from_leaf_hashes(leaves)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::qopen_code::QRand;
    use flock_core::merkle;

    #[test]
    fn kernel_and_parents_match_the_vendored_tree() {
        let mut r = QRand::from_seed([12; 32]);
        for &(lanes, n) in &[(4usize, 4usize), (4, 16), (16, 64), (16, 1024), (32, 512), (1, 8), (2, 16), (3, 8)] {
            let rows = r.vec(n * lanes);
            let mut salts = vec![0u8; n * 16];
            r.fill(&mut salts);
            let leaf = lanes * 16 + 16;
            let mut data = vec![0u8; n * leaf];
            for i in 0..n {
                data[i * leaf..i * leaf + lanes * 16].copy_from_slice(cells_as_bytes(&rows[i * lanes..(i + 1) * lanes]));
                data[i * leaf + lanes * 16..(i + 1) * leaf].copy_from_slice(&salts[i * 16..(i + 1) * 16]);
            }
            let want = merkle::merkle_tree(&data, n, HashKind::Blake3);
            let got = salted_tree(&rows, lanes, &salts, n);
            assert_eq!(got, want, "lanes {lanes} n {n}");
        }
    }
}
