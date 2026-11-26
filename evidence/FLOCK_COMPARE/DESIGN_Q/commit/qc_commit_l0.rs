//! qc_commit_l0: Design Q level-0 commitment (32 lanes, ambient 2^21, sixteenths 6..15 or 7..15 of the standard domain) with the
//! salted leaf hashing and the lower Merkle levels FUSED into the transform's cache-resident pass.
//! UNPROVED PROTOTYPE component (packed Bizook / Design Q have no proof). Output contract: for the same message, salts and rate the
//! codeword rows of the domain, every tree node and both roots equal those of `commit_l0` of e2e/qe2e_main.rs (rate 0.6) and of the
//! reference "full ambient transform, then flock_core::merkle::merkle_tree_leafn" (both rates). Checked by qc_commit.rs `check`.
//!
//! Self-contained: uses only public items of the scratch tree's flock-core (`forward_transform_interleaved_block_range`,
//! `forward_transform_interleaved_deep_subtree_pairs`, `twiddle`, `hash_pair`) plus the leaf kernel's assembly symbol that flock-core
//! already links (`bizook_blake3_hash8_neon_leafn`, the kernel behind `merkle_tree_leafn`). No change to the Flock tree.
#![allow(dead_code, unused_unsafe, clippy::all)]

use core::arch::aarch64::*;
use flock_core::field::F128;
use flock_core::hash::HashKind;
use flock_core::merkle::{Hash, hash_pair};
use flock_core::ntt::AdditiveNttF128;
use std::time::Instant;

pub type F = F128;
pub const LANES: usize = 32;
pub const LOG_D: usize = 21;
pub const SALT_BYTES: usize = 16;
pub const ROW_BYTES: usize = LANES * 16;

unsafe extern "C" {
    /// flock-core/src/merkle/bizook_blake3_leafn_macos.S: groups of eight contiguous leaves of `nb` 64-byte blocks, each leaf the
    /// BLAKE3 chunk `row || salt` (salt = final 16-byte block), 32 output bytes per leaf.
    fn bizook_blake3_hash8_neon_leafn(data: *const u8, salts: *const u8, out: *mut u8, groups: usize, nb: usize);
}

// ---------------------------------------------------------------------------------------------------------------------------------
// BLAKE3 parent nodes, eight at a time (two four-lane states interleaved, the scheme of the leaf kernel).
// parent(l, r) = first 8 words of compress(IV, l || r, counter 0, block_len 64, flags PARENT) = flock_core::merkle::hash_pair.
// ---------------------------------------------------------------------------------------------------------------------------------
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
const FLAG_PARENT: u32 = 4;

#[inline(always)]
unsafe fn rot16(x: uint32x4_t) -> uint32x4_t { unsafe { vreinterpretq_u32_u16(vrev32q_u16(vreinterpretq_u16_u32(x))) } }
#[inline(always)]
unsafe fn rot12(x: uint32x4_t) -> uint32x4_t { unsafe { vsriq_n_u32::<12>(vshlq_n_u32::<20>(x), x) } }
#[inline(always)]
unsafe fn rot8(x: uint32x4_t) -> uint32x4_t {
    const R: [u8; 16] = [1, 2, 3, 0, 5, 6, 7, 4, 9, 10, 11, 8, 13, 14, 15, 12];
    unsafe { vreinterpretq_u32_u8(vqtbl1q_u8(vreinterpretq_u8_u32(x), vld1q_u8(R.as_ptr()))) }
}
#[inline(always)]
unsafe fn rot7(x: uint32x4_t) -> uint32x4_t { unsafe { vsriq_n_u32::<7>(vshlq_n_u32::<25>(x), x) } }
/// rows a, b, c, d (four words each) -> columns (word i of a, b, c, d)
#[inline(always)]
unsafe fn transpose4(a: uint32x4_t, b: uint32x4_t, c: uint32x4_t, d: uint32x4_t) -> [uint32x4_t; 4] {
    unsafe {
        let r01 = vtrnq_u32(a, b);
        let r23 = vtrnq_u32(c, d);
        [
            vcombine_u32(vget_low_u32(r01.0), vget_low_u32(r23.0)),
            vcombine_u32(vget_low_u32(r01.1), vget_low_u32(r23.1)),
            vcombine_u32(vget_high_u32(r01.0), vget_high_u32(r23.0)),
            vcombine_u32(vget_high_u32(r01.1), vget_high_u32(r23.1)),
        ]
    }
}
#[inline(always)]
unsafe fn ld(p: *const u8) -> uint32x4_t { unsafe { vreinterpretq_u32_u8(vld1q_u8(p)) } }
#[inline(always)]
unsafe fn st(p: *mut u8, x: uint32x4_t) { unsafe { vst1q_u8(p, vreinterpretq_u8_u32(x)) } }

macro_rules! g2 {
    ($v0:ident, $v1:ident, $m0:ident, $m1:ident, $a:expr, $b:expr, $c:expr, $d:expr, $x:expr, $y:expr) => {
        $v0[$a] = vaddq_u32(vaddq_u32($v0[$a], $v0[$b]), $m0[$x]);
        $v1[$a] = vaddq_u32(vaddq_u32($v1[$a], $v1[$b]), $m1[$x]);
        $v0[$d] = rot16(veorq_u32($v0[$d], $v0[$a]));
        $v1[$d] = rot16(veorq_u32($v1[$d], $v1[$a]));
        $v0[$c] = vaddq_u32($v0[$c], $v0[$d]);
        $v1[$c] = vaddq_u32($v1[$c], $v1[$d]);
        $v0[$b] = rot12(veorq_u32($v0[$b], $v0[$c]));
        $v1[$b] = rot12(veorq_u32($v1[$b], $v1[$c]));
        $v0[$a] = vaddq_u32(vaddq_u32($v0[$a], $v0[$b]), $m0[$y]);
        $v1[$a] = vaddq_u32(vaddq_u32($v1[$a], $v1[$b]), $m1[$y]);
        $v0[$d] = rot8(veorq_u32($v0[$d], $v0[$a]));
        $v1[$d] = rot8(veorq_u32($v1[$d], $v1[$a]));
        $v0[$c] = vaddq_u32($v0[$c], $v0[$d]);
        $v1[$c] = vaddq_u32($v1[$c], $v1[$d]);
        $v0[$b] = rot7(veorq_u32($v0[$b], $v0[$c]));
        $v1[$b] = rot7(veorq_u32($v1[$b], $v1[$c]));
    };
}
macro_rules! round2 {
    ($v0:ident, $v1:ident, $m0:ident, $m1:ident, $r:expr) => {
        g2!($v0, $v1, $m0, $m1, 0, 4, 8, 12, SCHED[$r][0], SCHED[$r][1]);
        g2!($v0, $v1, $m0, $m1, 1, 5, 9, 13, SCHED[$r][2], SCHED[$r][3]);
        g2!($v0, $v1, $m0, $m1, 2, 6, 10, 14, SCHED[$r][4], SCHED[$r][5]);
        g2!($v0, $v1, $m0, $m1, 3, 7, 11, 15, SCHED[$r][6], SCHED[$r][7]);
        g2!($v0, $v1, $m0, $m1, 0, 5, 10, 15, SCHED[$r][8], SCHED[$r][9]);
        g2!($v0, $v1, $m0, $m1, 1, 6, 11, 12, SCHED[$r][10], SCHED[$r][11]);
        g2!($v0, $v1, $m0, $m1, 2, 7, 8, 13, SCHED[$r][12], SCHED[$r][13]);
        g2!($v0, $v1, $m0, $m1, 3, 4, 9, 14, SCHED[$r][14], SCHED[$r][15]);
    };
}

/// `out[32 i..32 i + 32] = parent(children[64 i..64 i + 32], children[64 i + 32..64 i + 64])` for `i < 8 * groups`.
/// # Safety
/// `children` readable for `512 * groups` bytes, `out` writable for `256 * groups` bytes; the ranges must not overlap.
#[inline(never)]
pub unsafe fn parents8(children: *const u8, out: *mut u8, groups: usize) {
    unsafe {
        for g in 0..groups {
            let p = children.add(g * 512);
            let z = vdupq_n_u32(0);
            let mut m0 = [z; 16];
            let mut m1 = [z; 16];
            for q in 0..4 {
                let t = transpose4(ld(p.add(q * 16)), ld(p.add(64 + q * 16)), ld(p.add(128 + q * 16)), ld(p.add(192 + q * 16)));
                m0[4 * q] = t[0]; m0[4 * q + 1] = t[1]; m0[4 * q + 2] = t[2]; m0[4 * q + 3] = t[3];
                let t = transpose4(ld(p.add(256 + q * 16)), ld(p.add(320 + q * 16)), ld(p.add(384 + q * 16)), ld(p.add(448 + q * 16)));
                m1[4 * q] = t[0]; m1[4 * q + 1] = t[1]; m1[4 * q + 2] = t[2]; m1[4 * q + 3] = t[3];
            }
            let mut v0 = [
                vdupq_n_u32(IV[0]), vdupq_n_u32(IV[1]), vdupq_n_u32(IV[2]), vdupq_n_u32(IV[3]),
                vdupq_n_u32(IV[4]), vdupq_n_u32(IV[5]), vdupq_n_u32(IV[6]), vdupq_n_u32(IV[7]),
                vdupq_n_u32(IV[0]), vdupq_n_u32(IV[1]), vdupq_n_u32(IV[2]), vdupq_n_u32(IV[3]),
                z, z, vdupq_n_u32(64), vdupq_n_u32(FLAG_PARENT),
            ];
            let mut v1 = v0;
            round2!(v0, v1, m0, m1, 0);
            round2!(v0, v1, m0, m1, 1);
            round2!(v0, v1, m0, m1, 2);
            round2!(v0, v1, m0, m1, 3);
            round2!(v0, v1, m0, m1, 4);
            round2!(v0, v1, m0, m1, 5);
            round2!(v0, v1, m0, m1, 6);
            let o = out.add(g * 256);
            let lo = transpose4(veorq_u32(v0[0], v0[8]), veorq_u32(v0[1], v0[9]), veorq_u32(v0[2], v0[10]), veorq_u32(v0[3], v0[11]));
            let hi = transpose4(veorq_u32(v0[4], v0[12]), veorq_u32(v0[5], v0[13]), veorq_u32(v0[6], v0[14]), veorq_u32(v0[7], v0[15]));
            for j in 0..4 { st(o.add(32 * j), lo[j]); st(o.add(32 * j + 16), hi[j]); }
            let o = o.add(128);
            let lo = transpose4(veorq_u32(v1[0], v1[8]), veorq_u32(v1[1], v1[9]), veorq_u32(v1[2], v1[10]), veorq_u32(v1[3], v1[11]));
            let hi = transpose4(veorq_u32(v1[4], v1[12]), veorq_u32(v1[5], v1[13]), veorq_u32(v1[6], v1[14]), veorq_u32(v1[7], v1[15]));
            for j in 0..4 { st(o.add(32 * j), lo[j]); st(o.add(32 * j + 16), hi[j]); }
        }
    }
}

// ---------------------------------------------------------------------------------------------------------------------------------
// Flat trees (the layout of flock_core::merkle::merkle_tree: leaves first, then each level, root last)
// ---------------------------------------------------------------------------------------------------------------------------------
/// Storage for a flat tree over `n` leaves. Contents are uninitialised; every node is written before it is read
/// (leaves and local levels by `hash_sub`, the rest by `tree_top`); qc_commit.rs `check` compares every node with the reference.
pub fn tree_alloc(n: usize) -> Vec<Hash> {
    let mut v: Vec<Hash> = Vec::with_capacity(2 * n - 1);
    // SAFETY: capacity is 2n - 1; `Hash` is plain bytes; write-before-read as stated above.
    unsafe { v.set_len(2 * n - 1) };
    v
}
/// index of the first node of level `l` (level 0 = leaves) in a flat tree over `n` leaves
#[inline(always)]
pub fn level_start(n: usize, l: usize) -> usize { 2 * n - ((2 * n) >> l) }

/// Leaves `[s, s + cnt)` of the flat tree at `tree` (over `n` leaves) from `cnt` contiguous rows and salts, then the `levels`
/// levels above them (the nodes above this leaf range only). `cnt` is a power of two, `cnt >= 16 << levels`... i.e. every level
/// written here has at least 8 nodes, so only the 8-way kernels run.
/// # Safety
/// `rows`: `cnt * ROW_BYTES` readable bytes; `salts`: `cnt * 16`; `tree`: the flat tree; the leaf range is aligned (`s % cnt == 0`).
#[inline(always)]
pub unsafe fn hash_sub(tree: *mut Hash, n: usize, s: usize, cnt: usize, rows: *const u8, salts: *const u8, levels: usize) {
    unsafe {
        bizook_blake3_hash8_neon_leafn(rows, salts, tree.add(s) as *mut u8, cnt / 8, ROW_BYTES / 64);
        let (mut st, mut len) = (s, cnt);
        for l in 0..levels {
            let rd = tree.add(level_start(n, l) + st) as *const u8;
            let wr = tree.add(level_start(n, l + 1) + st / 2) as *mut u8;
            parents8(rd, wr, len / 16);
            st /= 2;
            len /= 2;
        }
    }
}
/// Complete levels `from_level + 1 ..` of a flat tree whose level `from_level` is fully written.
pub fn tree_top(tree: &mut [Hash], n: usize, from_level: usize) {
    let logn = n.trailing_zeros() as usize;
    assert!(n.is_power_of_two() && tree.len() == 2 * n - 1 && from_level <= logn);
    for l in from_level..logn {
        let len = n >> l;
        let (rs, ws) = (level_start(n, l), level_start(n, l + 1));
        if len >= 16 {
            // SAFETY: level l occupies [rs, rs + len), level l + 1 [ws, ws + len / 2), disjoint, both inside the tree.
            unsafe { parents8(tree.as_ptr().add(rs) as *const u8, tree.as_mut_ptr().add(ws) as *mut u8, len / 16) };
        } else {
            for i in 0..len / 2 {
                let hsh = hash_pair(&tree[rs + 2 * i], &tree[rs + 2 * i + 1], HashKind::Blake3);
                tree[ws + i] = hsh;
            }
        }
    }
}

// ---------------------------------------------------------------------------------------------------------------------------------
// The commitment
// ---------------------------------------------------------------------------------------------------------------------------------
/// Trees of the level-0 domain as `(first ambient row, rows)`, ascending: `first16 = 6` (rate 0.6) or `7` (rate 2/3).
/// This is `QDomain::sixteenths(LOG_D, first16).trees` of e2e/pk/qopen_code.rs.
pub fn domain_trees(first16: usize) -> Vec<(usize, usize)> {
    let s = 1usize << (LOG_D - 4);
    match first16 {
        6 => vec![(6 * s, 2 * s), (8 * s, 8 * s)],
        7 => vec![(7 * s, s), (8 * s, 8 * s)],
        _ => panic!("level-0 rate: first16 must be 6 (rate 0.6) or 7 (rate 2/3)"),
    }
}
pub fn domain_len(first16: usize) -> usize { domain_trees(first16).iter().map(|t| t.1).sum() }

#[derive(Clone, Copy, Debug)]
pub struct Opts {
    /// layer at which the cache-resident sub-transforms start: a sub-block has `2^(21 - split)` rows of 512 bytes
    pub split: usize,
    /// hash each sub-block's leaves right after its transform (false: all transforms first, then all leaves; comparison only)
    pub fuse: bool,
}
impl Default for Opts { fn default() -> Self { Opts { split: 10, fuse: true } } }

pub struct L0 {
    /// ambient buffer, 2^21 rows; only the rows of the domain are meaningful
    pub data: Vec<F>,
    /// one flat tree per range of the domain, ascending
    pub trees: Vec<Vec<Hash>>,
    pub ranges: Vec<(usize, usize)>,
    /// seconds: fill + top layers of the lower part | transform | salted leaves + local subtrees | tree tops
    pub t: [f64; 4],
}

fn bytes_of(x: &[F]) -> &[u8] { unsafe { std::slice::from_raw_parts(x.as_ptr() as *const u8, x.len() * 16) } }

/// `data`: ambient buffer of 2^21 rows (may hold stale values; every row that is read is written here first).
/// `salts`: 16 bytes per domain position, in domain order (lower tree first).
pub fn commit_fused(ntt: &AdditiveNttF128, msg: &[F], mut data: Vec<F>, salts: &[u8], first16: usize, o: &Opts) -> L0 {
    let lanes = LANES;
    let n = 1usize << LOG_D;
    let (h, q3) = (n / 2, n / 8);
    let rows = msg.len() / lanes;
    assert!(msg.len() == rows * lanes && rows <= h);
    assert_eq!(data.len(), n * lanes);
    let ranges = domain_trees(first16);
    assert_eq!(salts.len(), domain_len(first16) * SALT_BYTES);
    let s = o.split;
    assert!((4..=14).contains(&s));
    let mut t = [0f64; 4];

    // ---- fill and the top layers that lead to the lower sixteenths (as commit_l0 / q_commit2 today)
    let t0 = Instant::now();
    data[h * lanes..h * lanes + msg.len()].copy_from_slice(msg);
    data[h * lanes + msg.len()..].fill(F::ZERO);
    data[..msg.len()].copy_from_slice(msg);
    data[msg.len()..h * lanes].fill(F::ZERO);
    ntt.forward_transform_interleaved_block_range(&mut data, lanes, 1, 2, 0, 1, 0);
    ntt.forward_transform_interleaved_block_range(&mut data, lanes, 2, 3, 1, 2, 0);
    if first16 == 7 { ntt.forward_transform_interleaved_block_range(&mut data, lanes, 3, 4, 3, 4, 0); }
    let _ = q3;
    t[0] = t0.elapsed().as_secs_f64();

    // ---- per tree: streaming top passes down to layer `split`, then per sub-block: remaining layers, leaves, local subtree
    let sub_rows = 1usize << (LOG_D - s);
    let sub = sub_rows * lanes;
    let k = sub_rows.trailing_zeros() as usize;
    let local = k - 3; // local levels: down to 8 nodes per sub-block
    // (start layer, block at that layer) of each tree's range
    let tops: [(usize, usize); 2] = [if first16 == 6 { (3, 3) } else { (4, 7) }, (1, 1)];
    let mut trees: Vec<Vec<Hash>> = ranges.iter().map(|r| tree_alloc(r.1)).collect();
    let mut salt_off = 0usize;
    let t_all = Instant::now();
    let mut t_hash = 0f64;
    for (ti, &(start, len)) in ranges.iter().enumerate() {
        let (l0, b0) = tops[ti];
        debug_assert_eq!(b0 << (LOG_D - l0), start);
        debug_assert_eq!(1usize << (LOG_D - l0), len);
        if l0 < s { ntt.forward_transform_interleaved_block_range(&mut data, lanes, l0, s, b0, b0 + 1, 0); }
        let tree = trees[ti].as_mut_ptr();
        let f = 1usize << (s - l0);
        let hash = |data: &Vec<F>, b: usize| {
            let a0 = b * sub_rows;
            // SAFETY: sub-block b is rows [a0, a0 + sub_rows) of `data`, inside this tree's range; salts and leaves accordingly.
            unsafe {
                hash_sub(tree, len, a0 - start, sub_rows, (data.as_ptr() as *const u8).add(a0 * ROW_BYTES), salts.as_ptr().add((salt_off + a0 - start) * SALT_BYTES), local);
            }
        };
        for b in b0 * f..(b0 + 1) * f {
            ntt.forward_transform_interleaved_deep_subtree_pairs(&mut data[b * sub..(b + 1) * sub], lanes, s, s, LOG_D, b);
            if o.fuse {
                let th = Instant::now();
                hash(&data, b);
                t_hash += th.elapsed().as_secs_f64();
            }
        }
        if !o.fuse {
            let th = Instant::now();
            for b in b0 * f..(b0 + 1) * f { hash(&data, b); }
            t_hash += th.elapsed().as_secs_f64();
        }
        salt_off += len;
    }
    t[1] = t_all.elapsed().as_secs_f64() - t_hash;
    t[2] = t_hash;
    let t0 = Instant::now();
    for (ti, &(_, len)) in ranges.iter().enumerate() { tree_top(&mut trees[ti], len, local); }
    t[3] = t0.elapsed().as_secs_f64();
    L0 { data, trees, ranges, t }
}
