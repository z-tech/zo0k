//! Level-0 commitment for the T44 layout (checkpoints 3): interleaved Reed-Solomon encode of 44 live columns, salted batched-leaf
//! BLAKE3 Merkle tree. ORIGINAL code on top of the vendored Flock NTT and Merkle code. PROTOTYPE, UNPROVED.
//!
//! Layout: the compact committed vector `z` has 88 cells per block = 2 rows of 44 cells; row r = cells z[44 r .. 44 r + 44]; column
//! c = cell c of every row. The code has 44 live columns of a 64-column interleaved code (the 20 other columns are identically zero,
//! known to the verifier, never encoded or hashed). Level 0 is at rate 1/2: n0 = 2 * B0 rows, B0 = number of rows.
//! The power-of-two lane transform of the vendored NTT forces the 44 lanes into groups 32 + 8 + 4.
//!
//! ZK on: each column carries `kappa` fresh uniform pad coefficients after the body (LAY-DP), so the polynomial has degree
//! < B0 + kappa + carried and the transform runs all log n0 layers; every leaf is `row (704 B) || salt (16 B) || 48 zero bytes`
//! (768 B, a batched-kernel size), the salt uniform and fresh per leaf (SPEC v3.4 section 17).
//! ZK off: no pads, no salts; the message is replicated into the upper half and the first layer is skipped; leaves are 704 B.

use flock_core::field::F128;
use flock_core::hash::HashKind;
use flock_core::merkle::{self, Hash};
use flock_core::ntt::AdditiveNttF128;
use rayon::prelude::*;
use std::time::Instant;

pub const LANES: usize = 44;
pub const GROUPS: [usize; 3] = [32, 8, 4]; // lane groups: 32 + 8 + 4 = 44
pub const ROW_BYTES: usize = LANES * 16; // 704
pub const SALT_BYTES: usize = 16;
pub const SALTED_LEAF_BYTES: usize = 768; // 704 + 16 + 48 padding: a batched BLAKE3 leaf size
pub const KAPPA_T44: usize = 249; // pad coefficients per column (SPEC generator, T44 profile, lambda_q 103)
pub const CARRIED: usize = 1; // carried cell per column (generator C0)

#[derive(Default, Clone, Copy, Debug)]
pub struct Timings {
    pub gather_s: f64,
    pub ntt_s: f64,
    pub assemble_s: f64,
    pub salts_s: f64,
    pub tree_s: f64,
}

pub struct Level0 {
    pub log_n0: usize,
    pub zk: bool,
    /// codeword, three lane groups, position-major: groups[g][pos * GROUPS[g] + lane]
    pub groups: [Vec<F128>; 3],
    /// leaf bytes (n0 x leaf_bytes), kept for openings
    pub leaves: Vec<u8>,
    pub leaf_bytes: usize,
    pub tree: Vec<Hash>,
    pub timings: Timings,
}

impl Level0 {
    pub fn n0(&self) -> usize { 1 << self.log_n0 }
    pub fn root(&self) -> Hash { *self.tree.last().unwrap() }
    pub fn salt_of(&self, leaf: usize) -> &[u8] { &self.leaves[leaf * self.leaf_bytes + ROW_BYTES..leaf * self.leaf_bytes + ROW_BYTES + SALT_BYTES] }
}

fn os_random(buf: &mut [u8]) {
    getrandom::getrandom(buf).expect("OS randomness");
}

/// Uniform field elements from the OS.
pub fn random_cells(n: usize) -> Vec<F128> {
    let mut v = vec![F128::ZERO; n];
    // SAFETY: F128 is repr(C) two u64.
    let b = unsafe { std::slice::from_raw_parts_mut(v.as_mut_ptr() as *mut u8, n * 16) };
    os_random(b);
    v
}

/// Salt source: OS-seeded BLAKE3 keyed XOF (fresh 32-byte key per commitment) by default; raw OS bytes with `os_salts`.
pub fn fill_salts(buf: &mut [u8], os_salts: bool) {
    if os_salts {
        os_random(buf);
        return;
    }
    let mut key = [0u8; 32];
    os_random(&mut key);
    // parallel across 1 MiB chunks, each with its own derived XOF stream (key, chunk index)
    buf.par_chunks_mut(1 << 20).enumerate().for_each(|(i, ch)| {
        let mut h = blake3::Hasher::new_keyed(&key);
        h.update(b"bizook-pk-salts");
        h.update(&(i as u64).to_le_bytes());
        h.finalize_xof().fill(ch);
    });
}

/// Commit to the 44 live columns of the compact vector `z` (`z.len() = 44 * b0`, `b0 = 2^(log_n0 - 1)` rows).
pub fn commit_level0(z: &[F128], log_n0: usize, zk: bool, os_salts: bool) -> Level0 {
    let n0 = 1usize << log_n0;
    let b0 = n0 / 2;
    assert_eq!(z.len(), LANES * b0, "compact vector must hold B0 rows of 44 cells");
    let mut tm = Timings::default();
    let ntt = AdditiveNttF128::standard(log_n0);
    let mut groups: [Vec<F128>; 3] = [Vec::new(), Vec::new(), Vec::new()];
    // ---- gather + pads + (zk off) replication
    let t = Instant::now();
    let mut lane0 = 0;
    for (g, &gl) in GROUPS.iter().enumerate() {
        let mut buf = vec![F128::ZERO; n0 * gl];
        buf[..b0 * gl].par_chunks_mut(gl).enumerate().for_each(|(r, dst)| dst.copy_from_slice(&z[r * LANES + lane0..r * LANES + lane0 + gl]));
        if zk {
            // LAY-DP column = body | kappa fresh pads | carried cell(s); pads uniform, carried cell filled by the caller later (random here)
            let pad_rows = (KAPPA_T44 + CARRIED).min(b0); // small test sizes cap the pad rows
            let pads = random_cells(pad_rows * gl);
            buf[b0 * gl..(b0 + pad_rows) * gl].copy_from_slice(&pads);
        } else {
            let (lo, hi) = buf.split_at_mut(b0 * gl);
            hi.copy_from_slice(lo);
        }
        groups[g] = buf;
        lane0 += gl;
    }
    tm.gather_s = t.elapsed().as_secs_f64();
    // ---- transform
    let t = Instant::now();
    for (g, &gl) in GROUPS.iter().enumerate() {
        if zk {
            ntt.forward_transform_interleaved(&mut groups[g], gl);
        } else {
            ntt.forward_transform_interleaved_from_layer(&mut groups[g], gl, 1);
        }
    }
    tm.ntt_s = t.elapsed().as_secs_f64();
    // ---- leaves
    let leaf_bytes = if zk { SALTED_LEAF_BYTES } else { ROW_BYTES };
    let t = Instant::now();
    let mut leaves = vec![0u8; n0 * leaf_bytes];
    leaves.par_chunks_mut(leaf_bytes).enumerate().for_each(|(p, leaf)| {
        let mut o = 0;
        for (g, &gl) in GROUPS.iter().enumerate() {
            let src = &groups[g][p * gl..p * gl + gl];
            // SAFETY: F128 is repr(C); copying 16*gl bytes
            let sb = unsafe { std::slice::from_raw_parts(src.as_ptr() as *const u8, gl * 16) };
            leaf[o..o + gl * 16].copy_from_slice(sb);
            o += gl * 16;
        }
    });
    tm.assemble_s = t.elapsed().as_secs_f64();
    if zk {
        let t = Instant::now();
        // salts written directly into the leaf buffer (bytes 704..720 of each leaf), padding bytes stay zero
        let mut salts = vec![0u8; n0 * SALT_BYTES];
        fill_salts(&mut salts, os_salts);
        leaves.par_chunks_mut(leaf_bytes).zip(salts.par_chunks(SALT_BYTES)).for_each(|(leaf, s)| leaf[ROW_BYTES..ROW_BYTES + SALT_BYTES].copy_from_slice(s));
        tm.salts_s = t.elapsed().as_secs_f64();
    }
    let t = Instant::now();
    let tree = merkle::merkle_tree(&leaves, n0, HashKind::Blake3);
    tm.tree_s = t.elapsed().as_secs_f64();
    Level0 { log_n0, zk, groups, leaves, leaf_bytes, tree, timings: tm }
}

#[cfg(test)]
mod tests {
    use super::*;
    use flock_core::merkle::hash_leaf;

    fn cells(n: usize, seed: u64) -> Vec<F128> {
        let mut s = seed;
        (0..n).map(|_| { s = s.wrapping_mul(6364136223846793005).wrapping_add(1); let lo = s; s = s.wrapping_mul(6364136223846793005).wrapping_add(1); F128 { lo, hi: s } }).collect()
    }

    #[test]
    fn leaf_hashes_agree_with_the_generic_hash_and_tree_is_consistent() {
        let log_n0 = 8;
        let b0 = 1 << (log_n0 - 1);
        let z = cells(LANES * b0, 7);
        for zk in [false, true] {
            let l = commit_level0(&z, log_n0, zk, false);
            // batched dispatch result for leaf 0 / middle / last equals the per-leaf generic hash
            for &p in &[0usize, 37, (1 << log_n0) - 1] {
                let leaf = &l.leaves[p * l.leaf_bytes..(p + 1) * l.leaf_bytes];
                assert_eq!(l.tree[p], hash_leaf(leaf, HashKind::Blake3), "leaf {p} zk={zk}");
            }
            // authentication path of leaf 5 verifies against the root
            let path = merkle::merkle_proof(&l.tree, 1 << log_n0, 5);
            let leaf5 = hash_leaf(&l.leaves[5 * l.leaf_bytes..6 * l.leaf_bytes], HashKind::Blake3);
            assert!(merkle::verify_merkle_proof(&l.root(), &leaf5, 5, &path, HashKind::Blake3));
        }
    }

    #[test]
    fn lane_groups_equal_single_column_transforms() {
        let log_n0 = 7;
        let b0 = 1 << (log_n0 - 1);
        let z = cells(LANES * b0, 9);
        let l = commit_level0(&z, log_n0, false, false); // zk off: deterministic message replication
        let ntt = AdditiveNttF128::standard(log_n0);
        for col in [0usize, 31, 32, 39, 40, 43] {
            let mut one: Vec<F128> = (0..1 << log_n0).map(|p| z[(p % b0) * LANES + col]).collect();
            ntt.forward_transform_interleaved_from_layer(&mut one, 1, 1);
            let (g, lane) = if col < 32 { (0, col) } else if col < 40 { (1, col - 32) } else { (2, col - 40) };
            for p in 0..1 << log_n0 {
                assert_eq!(l.groups[g][p * GROUPS[g] + lane], one[p], "col {col} pos {p}");
            }
        }
    }

    #[test]
    fn zk_salts_are_fresh_and_distinct_per_commitment() {
        let z = cells(LANES * 64, 3);
        let a = commit_level0(&z, 7, true, false);
        let b = commit_level0(&z, 7, true, false);
        assert_ne!(a.root(), b.root());
        assert_ne!(a.salt_of(0), a.salt_of(1));
        assert_ne!(a.salt_of(0), b.salt_of(0));
    }
}
