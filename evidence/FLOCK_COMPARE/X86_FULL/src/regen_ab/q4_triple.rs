// Design Q "4-in-3": witness generator, lincheck transpose and zero-check feed for the tight BLAKE3 triple circuit.
// UNPROVED PROTOTYPE (packed Zook, the tight circuit and the triple layout are not covered by any proof). ORIGINAL code; it uses
// Flock only through public items (F128, Compression, blake3_compress, scratch pool, the 8 x 64 bit transpose of flock_core::bits,
// prove_fast_core, zerocheck::verify).
// Circuit and slot map: CIRCUIT_Q.md and circuit_q.py (the checker; it writes the matrices and test vectors read here).
//
// A triple = block i of sub-instances 0, 1, 2 (each block 2^14 slots, C = I).  Compression 4i+c is compression c of triple i.
//   c = 0,1,2: inputs and all 56 G functions' carries in block c (Flock's input positions; carries from slot 1153, 186 per G).
//   c = 3: inputs in the free windows [256,512) and [15153,15409) of blocks 0 and 1; carries after the block's own carries
//          (slot 11569): G 0..18 in block 0, G 19..37 in block 1, G 38..55 in block 2.
//
// Modes:
//   selfcheck [n_triples]           fast generator == plain generator (z, a, b, stripes), a AND b == z, stripe definition
//   vectors  <q4_vectors.bin>       plain and fast generators == the Python checker's z, a, b bit for bit; outputs == blake3_compress
//   matrices <q4_matrices.bin>      Rust slot map == checker's; XOR-circuit transpose == explicit A0^T v, B0^T v; output forms on
//                                   generated witnesses == blake3_compress
//   prof                            parts of the fast generator on cache-resident buffers
//   bench <runs> [lg_triples]       generator time (2^lg triples = 4 * 2^lg compressions), against Flock's generator in the same process
//   zc <q0|q1|q2|flock> <runs> [bad]  one sub-instance through prove_fast_core at m = 30; prints digests of the zero-check
//                                   messages and runs Flock's zero-check verifier on them (env FLOCK_WIDE_M=30 Q_SKIP_L0_COMMIT=1)
#[path = "direct_t.rs"]
mod direct_t;
#[path = "partial_ab.rs"]
mod partial_ab;
pub fn partial_ab_selfcheck() { println!("partial AB scalar cases: {}", partial_ab::selfcheck().expect("partial AB oracle")); }

use flock_core::field::F128;
use flock_prover::r1cs_hashes::blake3::{Compression, blake3_compress};
use flock_prover::seed_pipe::BlockSource;
use rayon::prelude::*;
use std::hint::black_box;
use std::time::Instant;

// ---------------------------------------------------------------------------------------------------------------------------------
// Slot map
// ---------------------------------------------------------------------------------------------------------------------------------
pub const K: usize = 1 << 14;
pub const W: usize = K / 64; // u64 words per block
pub const CELLS: usize = K / 128; // F128 cells per block
pub const CV: usize = 0;
pub const FREE_LO: usize = 256;
pub const CONST: usize = 512;
pub const M_BASE: usize = 513;
pub const T_LO: usize = 1025;
pub const GS: usize = 1153;
pub const G_BITS: usize = 186;
pub const CHUNK: usize = GS + 56 * G_BITS; // 11569
pub const CHUNK_G: [(usize, usize); 3] = [(0, 19), (19, 38), (38, 56)];
pub const FREE_HI: usize = 15153;
pub const USEFUL: usize = 15409;
pub const STRIPE_WORDS: usize = USEFUL.div_ceil(64); // 241: stripe bytes [0, 15424) carry data, the rest is zero
pub const C0: usize = CONST; // global slot of the triple's constant (block 0)

/// Experimental satisfying dummy-quarter circuit. Generic mode uses the
/// same circuit and witness but retains the complete AB projection/kernel.
pub fn canonical_enabled() -> bool {
    static ON: std::sync::LazyLock<bool> = std::sync::LazyLock::new(||
        std::env::var_os("ZC_CANONICAL").as_deref() == Some(std::ffi::OsStr::new("1")));
    *ON
}
pub fn canonical_brand_enabled() -> bool {
    static GENERIC: std::sync::LazyLock<bool> = std::sync::LazyLock::new(||
        std::env::var_os("ZC_CANONICAL_GENERIC").as_deref() == Some(std::ffi::OsStr::new("1")));
    canonical_enabled() && !*GENERIC
}
pub fn compact_ab_enabled() -> bool {
    static ON: std::sync::LazyLock<bool> = std::sync::LazyLock::new(||
        std::env::var_os("ZC_COMPACT_AB").as_deref() == Some(std::ffi::OsStr::new("1")));
    canonical_brand_enabled() && *ON
}

/// Dummy B's fixed bit mask, multiplied by the circuit's pinned-one slot.
/// This is deliberately limited to the shared canonical rows. Interior
/// carry rows retain their actual values in each of the three live blocks.
pub fn dummy_b_mask_word(word: usize) -> u64 {
    match word {
        0..=17 | 236..=239 => u64::MAX,
        240 => (1u64 << 49) - 1,
        _ => 0,
    }
}

/// Initialize the fourth quarter's public B mask. Its A and z stay zero;
/// therefore every dummy constraint remains satisfied. This function does
/// not change any of the three live witness quarters.
/// The fourth quarter's B for a witness whose pinned-one slots are all one (every honestly generated witness): the public mask
/// in every block. Equal to `fill_canonical_dummy_b` for such a witness.
pub fn fill_uniform_dummy_b(b: &mut [F128], quarter_cells: usize) {
    assert_eq!(b.len(), 4 * quarter_cells);
    let tail = u64s_mut(&mut b[3 * quarter_cells..]);
    tail.par_chunks_mut(64 * W).for_each(|chunk| {
        for block in chunk.chunks_mut(W) { for (word, x) in block.iter_mut().enumerate() { *x = dummy_b_mask_word(word); } }
    });
}

pub fn fill_canonical_dummy_b(z: &[F128], b: &mut [F128], quarter_cells: usize) {
    assert_eq!(b.len(), 4 * quarter_cells);
    assert_eq!(z.len(), b.len());
    assert_eq!(quarter_cells % CELLS, 0);
    let zw = u64s(z);
    let tail = u64s_mut(&mut b[3 * quarter_cells..]);
    tail.par_chunks_mut(64 * W).enumerate().for_each(|(group, chunk)| {
        for (i, block) in chunk.chunks_mut(W).enumerate() {
            let pin = (zw[(64 * group + i) * W + C0 / 64] >> (C0 % 64)) & 1;
            let mask = 0u64.wrapping_sub(pin);
            for (word, x) in block.iter_mut().enumerate() { *x = dummy_b_mask_word(word) & mask; }
        }
    });
}

/// Remove exactly the B=1 rows restored by Flock's identity-C one-row
/// lift. Rows0..17 and236..239 have A=z in every live Zook block. Do not
/// remove row240 here: the separate window30-elision brand is left off.
fn remove_canonical_one_rows(a: &mut [u64; W]) {
    a[..18].fill(0);
    a[236..240].fill(0);
}

pub const IV: [u32; 4] = [0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A];
const PERM: [usize; 16] = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8];
const G_LANES: [[usize; 4]; 8] = [[0, 4, 8, 12], [1, 5, 9, 13], [2, 6, 10, 14], [3, 7, 11, 15], [0, 5, 10, 15], [1, 6, 11, 12], [2, 7, 8, 13], [3, 4, 9, 14]];

/// Message word indices (mx, my) of G function g = 8 * round + i.
const fn build_sched() -> [[usize; 2]; 56] {
    let mut idx = [0usize; 16];
    let mut i = 0;
    while i < 16 { idx[i] = i; i += 1; }
    let mut out = [[0usize; 2]; 56];
    let mut r = 0;
    while r < 7 {
        let mut g = 0;
        while g < 8 { out[8 * r + g] = [idx[2 * g], idx[2 * g + 1]]; g += 1; }
        let mut p = [0usize; 16];
        let mut j = 0;
        while j < 16 { p[j] = idx[PERM[j]]; j += 1; }
        idx = p;
        r += 1;
    }
    out
}
const SCHED: [[usize; 2]; 56] = build_sched();

/// Global slot (block * K + slot) of bit 0 of input word `w` of compression `c`; w = 0..8 cv, 8..24 m, 24 t_lo, 25 t_hi, 26 block_len, 27 flags.
pub fn input_base(c: usize, w: usize) -> usize {
    if c < 3 {
        c * K + if w < 8 { CV + 32 * w } else if w < 24 { M_BASE + 32 * (w - 8) } else { T_LO + 32 * (w - 24) }
    } else if w < 8 { FREE_LO + 32 * w } else if w < 16 { FREE_HI + 32 * (w - 8) } else if w < 24 { K + FREE_LO + 32 * (w - 16) } else { K + FREE_HI + 32 * (w - 24) }
}
/// Global slot of carry bit 0 of addition `k` (0..6) of G function `g` (0..56) of compression `c`.
pub fn carry_base(c: usize, g: usize, k: usize) -> usize {
    if c < 3 { c * K + GS + G_BITS * g + 31 * k } else {
        let blk = if g < 19 { 0 } else if g < 38 { 1 } else { 2 };
        blk * K + CHUNK + G_BITS * (g - CHUNK_G[blk].0) + 31 * k
    }
}
/// End (exclusive) of the carries held by block `blk`.
pub const fn carry_end(blk: usize) -> usize { CHUNK + G_BITS * (CHUNK_G[blk].1 - CHUNK_G[blk].0) }
/// Row class of every slot of the triple: 0 padding (A = B = 0), 1 zero row (A = 0, B = {C0}), 2 identity row (A = {r}, B = {C0}),
/// 3 the constant's row (A = B = {C0}), 4 carry row.
pub fn row_kinds() -> Vec<u8> {
    let mut k = vec![0u8; 3 * K];
    for blk in 0..3 { for s in 0..USEFUL { k[blk * K + s] = 1; } }
    for c in 0..4 {
        for w in 0..28 { for b in 0..32 { k[input_base(c, w) + b] = 2; } }
        for g in 0..56 { for a in 0..6 { for b in 0..31 { k[carry_base(c, g, a) + b] = 4; } } }
    }
    k[C0] = 3;
    k
}
fn words_of(c: &Compression) -> [u32; 28] {
    let (cv, m, t, bl, fl) = c;
    let mut w = [0u32; 28];
    w[..8].copy_from_slice(cv);
    w[8..24].copy_from_slice(m);
    w[24] = *t as u32; w[25] = (*t >> 32) as u32; w[26] = *bl; w[27] = *fl;
    w
}

// ---------------------------------------------------------------------------------------------------------------------------------
// Output containers
// ---------------------------------------------------------------------------------------------------------------------------------
/// One sub-instance in the formats of Flock's `generate_witness_with_ab_packed_and_lincheck`: z, a, b row-major packed (block i =
/// cells [128 i, 128 i + 128), bit s of a block = bit s % 64 of u64 word s / 64), and the lincheck stripe
/// (`stripe[g * K + i]` bit r = bit i of block 8 g + r, for i < 15424; zero beyond).
pub struct Sub { pub z: Vec<F128>, pub a: Vec<F128>, pub b: Vec<F128>, pub stripe: Vec<u8> }
fn u64s(v: &[F128]) -> &[u64] { unsafe { std::slice::from_raw_parts(v.as_ptr() as *const u64, v.len() * 2) } }
fn u64s_mut(v: &mut [F128]) -> &mut [u64] { unsafe { std::slice::from_raw_parts_mut(v.as_mut_ptr() as *mut u64, v.len() * 2) } }
fn bytes_of(v: &[F128]) -> &[u8] { unsafe { std::slice::from_raw_parts(v.as_ptr() as *const u8, v.len() * 16) } }
fn alloc_subs(n: usize) -> [Sub; 3] {
    // Flock's scratch pool: stale contents, resident pages when a previous proof returned them. Every word is written below.
    std::array::from_fn(|_| Sub {
        z: flock_core::scratch::take_f128(n * CELLS), a: flock_core::scratch::take_f128(n * CELLS), b: flock_core::scratch::take_f128(n * CELLS),
        stripe: crate::zc::take_u8(n / 8 * K),
    })
}
pub fn release(subs: [Sub; 3]) {
    for s in subs { flock_core::scratch::give_f128(s.z); flock_core::scratch::give_f128(s.a); flock_core::scratch::give_f128(s.b); crate::zc::give_u8(s.stripe); }
}

// ---------------------------------------------------------------------------------------------------------------------------------
// Plain generator (the reference inside this file): one triple at a time, bit placement straight from the slot map
// ---------------------------------------------------------------------------------------------------------------------------------
pub struct Tri { pub z: [u64; 3 * W], pub a: [u64; 3 * W], pub b: [u64; 3 * W] }
#[inline]
fn or_bits(v: &mut [u64; 3 * W], bit: usize, val: u64, n: usize) {
    let val = if n == 64 { val } else { val & ((1u64 << n) - 1) };
    let (w, s) = (bit / 64, bit % 64);
    v[w] |= val << s;
    if s + n > 64 { v[w + 1] |= val >> (64 - s); }
}
fn set_ones(v: &mut [u64; 3 * W], lo: usize, hi: usize) { for i in lo..hi { v[i / 64] |= 1 << (i % 64); } }
/// The witness of one triple. Returns the 16 output words of each compression (not slots).
pub fn plain_triple(comps: &[Compression], t: &mut Tri) -> [[u32; 16]; 4] {
    t.z.fill(0); t.a.fill(0); t.b.fill(0);
    // b = 1 on every non-carry row below USEFUL (the constant is 1): [0, GS) and [carry_end, USEFUL) of every block
    for blk in 0..3 { set_ones(&mut t.b, blk * K, blk * K + GS); set_ones(&mut t.b, blk * K + carry_end(blk), blk * K + USEFUL); }
    or_bits(&mut t.z, C0, 1, 1); or_bits(&mut t.a, C0, 1, 1);
    let mut outs = [[0u32; 16]; 4];
    for c in 0..4 {
        let iw = words_of(&comps[c]);
        for w in 0..28 { or_bits(&mut t.z, input_base(c, w), iw[w] as u64, 32); or_bits(&mut t.a, input_base(c, w), iw[w] as u64, 32); }
        let mut s: [u32; 16] = [iw[0], iw[1], iw[2], iw[3], iw[4], iw[5], iw[6], iw[7], IV[0], IV[1], IV[2], IV[3], iw[24], iw[25], iw[26], iw[27]];
        for g in 0..56 {
            let [ia, ib, ic, id] = G_LANES[g % 8];
            let (mx, my) = (iw[8 + SCHED[g][0]], iw[8 + SCHED[g][1]]);
            let mut k = 0;
            let mut add = |x: u32, y: u32, t: &mut Tri| -> u32 {
                let sum = x.wrapping_add(y);
                let cin = x ^ y ^ sum;
                let (l, r) = (x ^ cin, y ^ cin);
                let base = carry_base(c, g, k);
                k += 1;
                or_bits(&mut t.z, base, (l & r) as u64, 31); or_bits(&mut t.a, base, l as u64, 31); or_bits(&mut t.b, base, r as u64, 31);
                sum
            };
            let t0 = add(s[ia], s[ib], t);
            let a1 = add(t0, mx, t);
            let d1 = (s[id] ^ a1).rotate_right(16);
            let c1 = add(s[ic], d1, t);
            let b1 = (s[ib] ^ c1).rotate_right(12);
            let t1 = add(a1, b1, t);
            let a2 = add(t1, my, t);
            let d2 = (d1 ^ a2).rotate_right(8);
            let c2 = add(c1, d2, t);
            let b2 = (b1 ^ c2).rotate_right(7);
            s[ia] = a2; s[ib] = b2; s[ic] = c2; s[id] = d2;
        }
        for i in 0..8 { s[i] ^= s[i + 8]; s[i + 8] ^= iw[i]; }
        outs[c] = s;
    }
    outs
}
/// Stripe of 8 consecutive blocks by definition (bit by bit).
fn stripe_naive(zw: &[u64], out: &mut [u8]) {
    out.fill(0);
    for r in 0..8 { for i in 0..STRIPE_WORDS * 64 { out[i] |= (((zw[r * W + i / 64] >> (i % 64)) & 1) as u8) << r; } }
}
/// Plain generator: `blocks.len() = 4 n`, n a multiple of 8.
pub fn generate_plain(blocks: &[Compression]) -> [Sub; 3] {
    let n = blocks.len() / 4;
    assert!(blocks.len() == 4 * n && n % 8 == 0 && n > 0);
    let mut subs = alloc_subs(n);
    let mut t = Box::new(Tri { z: [0; 3 * W], a: [0; 3 * W], b: [0; 3 * W] });
    for i in 0..n {
        plain_triple(&blocks[4 * i..4 * i + 4], &mut t);
        for j in 0..3 {
            u64s_mut(&mut subs[j].z)[i * W..(i + 1) * W].copy_from_slice(&t.z[j * W..(j + 1) * W]);
            u64s_mut(&mut subs[j].a)[i * W..(i + 1) * W].copy_from_slice(&t.a[j * W..(j + 1) * W]);
            u64s_mut(&mut subs[j].b)[i * W..(i + 1) * W].copy_from_slice(&t.b[j * W..(j + 1) * W]);
        }
    }
    for s in subs.iter_mut() {
        let Sub { z, stripe, .. } = s;
        for g in 0..n / 8 { stripe_naive(&u64s(z)[8 * g * W..8 * (g + 1) * W], &mut stripe[g * K..(g + 1) * K]); }
    }
    subs
}

// ---------------------------------------------------------------------------------------------------------------------------------
// Fast generator (aarch64 NEON): four triples per vector, one pass per compression index, 62 bits (two additions) per push
// ---------------------------------------------------------------------------------------------------------------------------------
#[cfg(target_arch = "aarch64")]
mod fast {
    use super::*;
    use core::arch::aarch64::*;
    type V = uint32x4_t;
    #[derive(Clone, Copy)]
    struct Acc(uint64x2_t, uint64x2_t);
    /// Three bit streams (z, a, b) of four blocks, written as whole u64 words at word index `w`; `s` bits of the current word are filled.
    struct Pk { z: Acc, a: Acc, b: Acc, s: i64, w: usize, pz: [*mut u64; 4], pa: [*mut u64; 4], pb: [*mut u64; 4] }
    struct St { s: [V; 16], m: [V; 16] }

    #[inline(always)]
    unsafe fn store(acc: Acc, p: &[*mut u64; 4], w: usize) {
        unsafe {
            vst1q_lane_u64::<0>(p[0].add(w), acc.0); vst1q_lane_u64::<1>(p[1].add(w), acc.0);
            vst1q_lane_u64::<0>(p[2].add(w), acc.1); vst1q_lane_u64::<1>(p[3].add(w), acc.1);
        }
    }
    #[inline(always)]
    unsafe fn acc_of(x: [u64; 4]) -> Acc { unsafe { Acc(vld1q_u64(x.as_ptr()), vld1q_u64(x.as_ptr().add(2))) } }
    #[inline(always)]
    unsafe fn acc_to(a: Acc) -> [u64; 4] { let mut x = [0u64; 4]; unsafe { vst1q_u64(x.as_mut_ptr(), a.0); vst1q_u64(x.as_mut_ptr().add(2), a.1); } x }
    /// Push 62 bits per stream and lane: `p0` holds 31 bits at positions 1..=31 (bit 0 clear), `p1` 31 bits at 0..=30 (bit 31 clear).
    #[inline(always)]
    unsafe fn push(pk: &mut Pk, z0: V, z1: V, a0: V, a1: V, b0: V, b1: V) {
        unsafe {
            // u64 lane = p0 | p1 << 32 = (62-bit chunk) << 1
            let (z01, z23) = (vreinterpretq_u64_u32(vzip1q_u32(z0, z1)), vreinterpretq_u64_u32(vzip2q_u32(z0, z1)));
            let (a01, a23) = (vreinterpretq_u64_u32(vzip1q_u32(a0, a1)), vreinterpretq_u64_u32(vzip2q_u32(a0, a1)));
            let (b01, b23) = (vreinterpretq_u64_u32(vzip1q_u32(b0, b1)), vreinterpretq_u64_u32(vzip2q_u32(b0, b1)));
            let sl = vdupq_n_s64(pk.s - 1);
            if pk.s >= 2 {
                let sr = vdupq_n_s64(pk.s - 65); // logical right shift by 65 - s
                store(Acc(vorrq_u64(pk.z.0, vshlq_u64(z01, sl)), vorrq_u64(pk.z.1, vshlq_u64(z23, sl))), &pk.pz, pk.w);
                store(Acc(vorrq_u64(pk.a.0, vshlq_u64(a01, sl)), vorrq_u64(pk.a.1, vshlq_u64(a23, sl))), &pk.pa, pk.w);
                store(Acc(vorrq_u64(pk.b.0, vshlq_u64(b01, sl)), vorrq_u64(pk.b.1, vshlq_u64(b23, sl))), &pk.pb, pk.w);
                pk.z = Acc(vshlq_u64(z01, sr), vshlq_u64(z23, sr));
                pk.a = Acc(vshlq_u64(a01, sr), vshlq_u64(a23, sr));
                pk.b = Acc(vshlq_u64(b01, sr), vshlq_u64(b23, sr));
                pk.s -= 2;
                pk.w += 1;
            } else {
                pk.z = Acc(vorrq_u64(pk.z.0, vshlq_u64(z01, sl)), vorrq_u64(pk.z.1, vshlq_u64(z23, sl)));
                pk.a = Acc(vorrq_u64(pk.a.0, vshlq_u64(a01, sl)), vorrq_u64(pk.a.1, vshlq_u64(a23, sl)));
                pk.b = Acc(vorrq_u64(pk.b.0, vshlq_u64(b01, sl)), vorrq_u64(pk.b.1, vshlq_u64(b23, sl)));
                pk.s += 62;
            }
        }
    }
    /// sum = x + y; left = x ^ cin = y ^ sum; right = y ^ cin = x ^ sum (cin = x ^ y ^ sum).
    #[inline(always)]
    unsafe fn addp(x: V, y: V) -> (V, V, V) { unsafe { let s = vaddq_u32(x, y); (s, veorq_u32(y, s), veorq_u32(x, s)) } }
    #[inline(always)]
    unsafe fn pair(pk: &mut Pk, l0: V, r0: V, l1: V, r1: V) {
        unsafe {
            let m31 = vdupq_n_u32(0x7fff_ffff);
            let (a0, b0) = (vshlq_n_u32::<1>(l0), vshlq_n_u32::<1>(r0));
            let (a1, b1) = (vandq_u32(l1, m31), vandq_u32(r1, m31));
            push(pk, vandq_u32(a0, b0), vandq_u32(a1, b1), a0, a1, b0, b1);
        }
    }
    #[inline(always)]
    unsafe fn run(st: &mut St, pk: &mut Pk, g0: usize, g1: usize) {
        unsafe {
            for g in g0..g1 {
                let [ia, ib, ic, id] = G_LANES[g % 8];
                let (mx, my) = (st.m[SCHED[g][0]], st.m[SCHED[g][1]]);
                let (a, b, c, d) = (st.s[ia], st.s[ib], st.s[ic], st.s[id]);
                let (t0, l0, r0) = addp(a, b);
                let (a1, l1, r1) = addp(t0, mx);
                pair(pk, l0, r0, l1, r1);
                let x = veorq_u32(d, a1);
                let d1 = vreinterpretq_u32_u16(vrev32q_u16(vreinterpretq_u16_u32(x)));
                let (c1, l2, r2) = addp(c, d1);
                let x = veorq_u32(b, c1);
                let b1 = vsliq_n_u32::<20>(vshrq_n_u32::<12>(x), x);
                let (t1, l3, r3) = addp(a1, b1);
                pair(pk, l2, r2, l3, r3);
                let (a2, l4, r4) = addp(t1, my);
                let x = veorq_u32(d1, a2);
                let d2 = vsliq_n_u32::<24>(vshrq_n_u32::<8>(x), x);
                let (c2, l5, r5) = addp(c1, d2);
                let x = veorq_u32(b1, c2);
                let b2 = vsliq_n_u32::<25>(vshrq_n_u32::<7>(x), x);
                pair(pk, l4, r4, l5, r5);
                st.s[ia] = a2; st.s[ib] = b2; st.s[ic] = c2; st.s[id] = d2;
            }
        }
    }
    #[inline(always)]
    unsafe fn load_state(iw: &[[u32; 28]; 4]) -> St {
        unsafe {
            let g = |w: usize| { let x = [iw[0][w], iw[1][w], iw[2][w], iw[3][w]]; vld1q_u32(x.as_ptr()) };
            St {
                s: [g(0), g(1), g(2), g(3), g(4), g(5), g(6), g(7), vdupq_n_u32(IV[0]), vdupq_n_u32(IV[1]), vdupq_n_u32(IV[2]), vdupq_n_u32(IV[3]), g(24), g(25), g(26), g(27)],
                m: std::array::from_fn(|i| g(8 + i)),
            }
        }
    }
    #[inline(always)]
    fn w2(iw: &[u32; 28], i: usize) -> u64 { iw[i] as u64 | (iw[i + 1] as u64) << 32 }

    /// Compression `c` (0..3) of four triples: block `c`'s head words 0..4 and 8..18 (z, a), b words 0..18, and the carry stream
    /// from bit 1153 to bit 11569 (word 180 is left partial: bits above 11569 zero).
    #[inline(never)]
    pub unsafe fn quad_own(c: usize, comps: [&Compression; 4], pz: [*mut u64; 4], pa: [*mut u64; 4], pb: [*mut u64; 4]) {
        unsafe {
            let iw: [[u32; 28]; 4] = std::array::from_fn(|l| words_of(comps[l]));
            let mut top = [0u64; 4];
            for l in 0..4 {
                for i in 0..4 { let v = w2(&iw[l], 2 * i); *pz[l].add(i) = v; *pa[l].add(i) = v; }
                let mut carry = (c == 0) as u64; // the constant slot (block 0 only)
                for i in 0..10 {
                    let v = w2(&iw[l], 8 + 2 * i);
                    let o = (v << 1) | carry;
                    carry = v >> 63;
                    *pz[l].add(8 + i) = o; *pa[l].add(8 + i) = o;
                }
                top[l] = carry; // slot 1152 = bit 31 of flags
                for i in 0..18 { *pb[l].add(i) = !0; }
            }
            let mut st = load_state(&iw);
            let mut pk = Pk { z: acc_of(top), a: acc_of(top), b: acc_of([1; 4]), s: 1, w: 18, pz, pa, pb };
            run(&mut st, &mut pk, 0, 56);
            debug_assert!(pk.w == 180 && pk.s == 49);
            store(pk.z, &pz, 180); store(pk.a, &pa, 180); store(pk.b, &pb, 180);
        }
    }
    /// Compression 3 of four triples. `p[j][x][l]`: block of lane l in sub-instance j, x = 0 z, 1 a, 2 b. Requires `quad_own` to
    /// have run for the same blocks (word 180 holds the tail of the block's own carries). Writes words 4..8 (z, a) and 180..256.
    #[inline(never)]
    pub unsafe fn quad_split(comps: [&Compression; 4], p: [[[*mut u64; 4]; 3]; 3]) {
        unsafe {
            let iw: [[u32; 28]; 4] = std::array::from_fn(|l| words_of(comps[l]));
            let mut st = load_state(&iw);
            for j in 0..3 {
                let [pz, pa, pb] = p[j];
                let ld = |q: &[*mut u64; 4]| acc_of([*q[0].add(180), *q[1].add(180), *q[2].add(180), *q[3].add(180)]);
                let mut pk = Pk { z: ld(&pz), a: ld(&pa), b: ld(&pb), s: 49, w: 180, pz, pa, pb };
                run(&mut st, &mut pk, CHUNK_G[j].0, CHUNK_G[j].1);
                let e = carry_end(j);
                debug_assert!(pk.w == e / 64 && pk.s as usize == e % 64);
                let (we, se) = (e / 64, e % 64);
                let (az, aa, ab) = (acc_to(pk.z), acc_to(pk.a), acc_to(pk.b));
                for l in 0..4 {
                    // free low window [256, 512): cv3 (block 0), m3[8..16] (block 1), zero (block 2)
                    for i in 0..4 {
                        let v = match j { 0 => w2(&iw[l], 2 * i), 1 => w2(&iw[l], 16 + 2 * i), _ => 0 };
                        *pz[l].add(4 + i) = v; *pa[l].add(4 + i) = v;
                    }
                    // end of the carries: zero rows (z = a = 0, b = 1) up to 15153
                    *pz[l].add(we) = az[l]; *pa[l].add(we) = aa[l]; *pb[l].add(we) = ab[l] | (!0u64 << se);
                    for i in we + 1..236 { *pz[l].add(i) = 0; *pa[l].add(i) = 0; *pb[l].add(i) = !0; }
                    // free high window [15153, 15409) = bit 49 of word 236 .. bit 49 of word 240: m3[0..8] (block 0), t_lo, t_hi, block_len, flags (block 1), zero (block 2)
                    let hw: [u64; 4] = match j { 0 => std::array::from_fn(|i| w2(&iw[l], 8 + 2 * i)), 1 => [w2(&iw[l], 24), w2(&iw[l], 26), 0, 0], _ => [0; 4] };
                    let mut carry = 0u64;
                    for i in 0..4 { let o = (hw[i] << 49) | carry; carry = hw[i] >> 15; *pz[l].add(236 + i) = o; *pa[l].add(236 + i) = o; *pb[l].add(236 + i) = !0; }
                    *pz[l].add(240) = carry; *pa[l].add(240) = carry; *pb[l].add(240) = (1u64 << 49) - 1;
                    for i in 241..W { *pz[l].add(i) = 0; *pa[l].add(i) = 0; *pb[l].add(i) = 0; }
                }
            }
        }
    }
    /// Stripe of 8 consecutive blocks: byte i bit r = bit i of block r, for the first STRIPE_WORDS words; the rest zero.
    /// The 8 x 64 bit transpose is Flock's public kernel (`flock_core::bits`); `selfcheck` compares it with the bit-by-bit definition.
    #[inline(never)]
    pub unsafe fn stripe8(zw: *const u64, out: *mut u8) {
        unsafe {
            for w in 0..STRIPE_WORDS {
                let y = flock_core::bits::transpose_8_strided_u64s_to_regs(zw.add(w), W);
                let o = out.add(w * 64);
                vst1q_u8(o, y[0]); vst1q_u8(o.add(16), y[1]); vst1q_u8(o.add(32), y[2]); vst1q_u8(o.add(48), y[3]);
            }
            std::ptr::write_bytes(out.add(STRIPE_WORDS * 64), 0, K - STRIPE_WORDS * 64);
        }
    }
}

#[derive(Clone, Copy)]
struct Ptrs { z: [*mut u64; 3], a: [*mut u64; 3], b: [*mut u64; 3], st: [*mut u8; 3] }
unsafe impl Send for Ptrs {}
unsafe impl Sync for Ptrs {}
impl Ptrs { fn get(&self) -> Ptrs { *self } }

/// Fast generator. `blocks.len() = 4 n`, n a multiple of 8. Same outputs as [`generate_plain`], bit for bit.
#[cfg(target_arch = "aarch64")]
pub fn generate_fast(blocks: &[Compression]) -> [Sub; 3] {
    let n = blocks.len() / 4;
    assert!(blocks.len() == 4 * n && n % 8 == 0 && n > 0);
    let mut subs = alloc_subs(n);
    generate_fast_into(blocks, &mut subs);
    subs
}
#[cfg(target_arch = "aarch64")]
pub fn generate_fast_into(blocks: &[Compression], subs: &mut [Sub; 3]) {
    let n = blocks.len() / 4;
    let ptrs = Ptrs {
        z: std::array::from_fn(|j| subs[j].z.as_mut_ptr() as *mut u64), a: std::array::from_fn(|j| subs[j].a.as_mut_ptr() as *mut u64),
        b: std::array::from_fn(|j| subs[j].b.as_mut_ptr() as *mut u64), st: std::array::from_fn(|j| subs[j].stripe.as_mut_ptr()),
    };
    (0..n / 8).into_par_iter().with_min_len(16).for_each(|g| {
        let p = ptrs.get();
        // SAFETY: group g owns blocks 8g..8g+8 of every sub-instance and stripe g; all inside the allocations.
        unsafe {
            for q in 0..2 {
                let t0 = 8 * g + 4 * q;
                for c in 0..3 {
                    fast::quad_own(
                        c, std::array::from_fn(|l| &blocks[4 * (t0 + l) + c]),
                        std::array::from_fn(|l| p.z[c].add((t0 + l) * W)), std::array::from_fn(|l| p.a[c].add((t0 + l) * W)), std::array::from_fn(|l| p.b[c].add((t0 + l) * W)),
                    );
                }
                fast::quad_split(
                    std::array::from_fn(|l| &blocks[4 * (t0 + l) + 3]),
                    std::array::from_fn(|j| [std::array::from_fn(|l| p.z[j].add((t0 + l) * W)), std::array::from_fn(|l| p.a[j].add((t0 + l) * W)), std::array::from_fn(|l| p.b[j].add((t0 + l) * W))]),
                );
            }
            for j in 0..3 { fast::stripe8(p.z[j].add(8 * g * W), p.st[j].add(g * K)); }
        }
    });
}
#[cfg(not(target_arch = "aarch64"))]
pub fn generate_fast(blocks: &[Compression]) -> [Sub; 3] { generate_plain(blocks) }
#[cfg(not(target_arch = "aarch64"))]
#[inline]
fn tr8(mut x: u64) -> u64 {
    let t = (x ^ (x >> 7)) & 0x00AA00AA00AA00AA; x ^= t ^ (t << 7);
    let t = (x ^ (x >> 14)) & 0x0000CCCC0000CCCC; x ^= t ^ (t << 14);
    let t = (x ^ (x >> 28)) & 0x00000000F0F0F0F0; x ^= t ^ (t << 28);
    x
}
/// Stripe of 8 consecutive blocks via 8x8 bit transposes; equals `stripe_naive`.
#[cfg(not(target_arch = "aarch64"))]
fn stripe_fast(zw: &[u64], out: &mut [u8]) {
    let nb = STRIPE_WORDS * 64;
    out[nb..].fill(0);
    for w in 0..STRIPE_WORDS {
        let rows: [u64; 8] = std::array::from_fn(|r| zw[r * W + w]);
        for b in 0..8 {
            let mut x = 0u64;
            for r in 0..8 { x |= ((rows[r] >> (8 * b)) & 0xFF) << (8 * r); }
            let y = tr8(x).to_le_bytes();
            let o = w * 64 + b * 8;
            out[o..o + 8].copy_from_slice(&y);
        }
    }
}
// ---------------------------------------------------------------------------------------------------------------------------------
// Fast generator (x86-64 AVX-512): port of the NEON generator above with eight triples per vector (u32 x 8 state, u64 x 8 bit
// accumulators), generated into a cache-resident staging area; the round-one AB projection of every block is taken from the staging
// area (Flock's streaming seam), and z, a, b leave it with non-temporal stores. Same z, a, b as `generate_plain`, bit for bit
// (checked against `plain_triple` on the first batch of every process).
// ---------------------------------------------------------------------------------------------------------------------------------
#[cfg(target_arch = "x86_64")]
pub mod fast8 {
    use super::*;
    use core::arch::x86_64::*;
    type V = __m256i;
    pub const L: usize = 8;
    /// staging: lane l, block j of one stream at u64 offset (3 l + j) W
    pub const LS3: usize = 3 * W;
    pub const STAGE: usize = L * LS3;
    struct Pk { z: __m512i, a: __m512i, b: __m512i, s: i64, w: usize, pz: *mut u64, pa: *mut u64, pb: *mut u64 }
    struct St { s: [V; 16], m: [V; 16] }

    /// word `w` of the eight lanes' blocks (lane stride LS)
    #[inline(always)]
    unsafe fn store<const LS: usize>(v: __m512i, p: *mut u64, w: usize) {
        unsafe {
            let idx = _mm512_setr_epi64(0, LS as i64, 2 * LS as i64, 3 * LS as i64, 4 * LS as i64, 5 * LS as i64, 6 * LS as i64, 7 * LS as i64);
            _mm512_i64scatter_epi64::<8>(p.add(w).cast(), idx, v);
        }
    }
    #[inline(always)]
    unsafe fn acc_of(x: [u64; 8]) -> __m512i { unsafe { _mm512_loadu_si512(x.as_ptr().cast()) } }
    #[inline(always)]
    unsafe fn acc_to(a: __m512i) -> [u64; 8] { let mut x = [0u64; 8]; unsafe { _mm512_storeu_si512(x.as_mut_ptr().cast(), a); } x }
    /// u64 lane = p0 | p1 << 32
    #[inline(always)]
    unsafe fn zip(p0: V, p1: V) -> __m512i { unsafe { _mm512_or_si512(_mm512_cvtepu32_epi64(p0), _mm512_slli_epi64::<32>(_mm512_cvtepu32_epi64(p1))) } }
    /// Push 62 bits per stream and lane: `p0` holds 31 bits at positions 1..=31 (bit 0 clear), `p1` 31 bits at 0..=30 (bit 31 clear),
    /// so the zipped u64 is (62-bit chunk) << 1.
    #[inline(always)]
    unsafe fn push<const LS: usize>(pk: &mut Pk, z0: V, z1: V, a0: V, a1: V, b0: V, b1: V) {
        unsafe {
            let (z, a, b) = (zip(z0, z1), zip(a0, a1), zip(b0, b1));
            if pk.s >= 2 {
                let sl = _mm_cvtsi64_si128(pk.s - 1);
                let sr = _mm_cvtsi64_si128(65 - pk.s);
                store::<LS>(_mm512_or_si512(pk.z, _mm512_sll_epi64(z, sl)), pk.pz, pk.w);
                store::<LS>(_mm512_or_si512(pk.a, _mm512_sll_epi64(a, sl)), pk.pa, pk.w);
                store::<LS>(_mm512_or_si512(pk.b, _mm512_sll_epi64(b, sl)), pk.pb, pk.w);
                pk.z = _mm512_srl_epi64(z, sr); pk.a = _mm512_srl_epi64(a, sr); pk.b = _mm512_srl_epi64(b, sr);
                pk.s -= 2;
                pk.w += 1;
            } else if pk.s == 1 {
                pk.z = _mm512_or_si512(pk.z, z); pk.a = _mm512_or_si512(pk.a, a); pk.b = _mm512_or_si512(pk.b, b);
                pk.s += 62;
            } else {
                pk.z = _mm512_or_si512(pk.z, _mm512_srli_epi64::<1>(z)); pk.a = _mm512_or_si512(pk.a, _mm512_srli_epi64::<1>(a)); pk.b = _mm512_or_si512(pk.b, _mm512_srli_epi64::<1>(b));
                pk.s += 62;
            }
        }
    }
    /// sum = x + y; left = x ^ cin = y ^ sum; right = y ^ cin = x ^ sum (cin = x ^ y ^ sum).
    #[inline(always)]
    unsafe fn addp(x: V, y: V) -> (V, V, V) { unsafe { let s = _mm256_add_epi32(x, y); (s, _mm256_xor_si256(y, s), _mm256_xor_si256(x, s)) } }
    #[inline(always)]
    unsafe fn pair<const LS: usize>(pk: &mut Pk, l0: V, r0: V, l1: V, r1: V) {
        unsafe {
            let m31 = _mm256_set1_epi32(0x7fff_ffff);
            let (a0, b0) = (_mm256_slli_epi32::<1>(l0), _mm256_slli_epi32::<1>(r0));
            let (a1, b1) = (_mm256_and_si256(l1, m31), _mm256_and_si256(r1, m31));
            push::<LS>(pk, _mm256_and_si256(a0, b0), _mm256_and_si256(a1, b1), a0, a1, b0, b1);
        }
    }
    #[inline(always)]
    unsafe fn run<const LS: usize>(st: &mut St, pk: &mut Pk, g0: usize, g1: usize) {
        unsafe {
            for g in g0..g1 {
                let [ia, ib, ic, id] = G_LANES[g % 8];
                let (mx, my) = (st.m[SCHED[g][0]], st.m[SCHED[g][1]]);
                let (a, b, c, d) = (st.s[ia], st.s[ib], st.s[ic], st.s[id]);
                let (t0, l0, r0) = addp(a, b);
                let (a1, l1, r1) = addp(t0, mx);
                pair::<LS>(pk, l0, r0, l1, r1);
                let d1 = _mm256_ror_epi32::<16>(_mm256_xor_si256(d, a1));
                let (c1, l2, r2) = addp(c, d1);
                let b1 = _mm256_ror_epi32::<12>(_mm256_xor_si256(b, c1));
                let (t1, l3, r3) = addp(a1, b1);
                pair::<LS>(pk, l2, r2, l3, r3);
                let (a2, l4, r4) = addp(t1, my);
                let d2 = _mm256_ror_epi32::<8>(_mm256_xor_si256(d1, a2));
                let (c2, l5, r5) = addp(c1, d2);
                let b2 = _mm256_ror_epi32::<7>(_mm256_xor_si256(b1, c2));
                pair::<LS>(pk, l4, r4, l5, r5);
                st.s[ia] = a2; st.s[ib] = b2; st.s[ic] = c2; st.s[id] = d2;
            }
        }
    }
    #[inline(always)]
    unsafe fn load_state(iw: &[[u32; 28]; L]) -> St {
        unsafe {
            let g = |w: usize| { let x: [u32; L] = std::array::from_fn(|l| iw[l][w]); _mm256_loadu_si256(x.as_ptr().cast()) };
            let iv = |i: usize| _mm256_set1_epi32(IV[i] as i32);
            St { s: [g(0), g(1), g(2), g(3), g(4), g(5), g(6), g(7), iv(0), iv(1), iv(2), iv(3), g(24), g(25), g(26), g(27)], m: std::array::from_fn(|i| g(8 + i)) }
        }
    }
    #[inline(always)]
    fn w2(iw: &[u32; 28], i: usize) -> u64 { iw[i] as u64 | (iw[i + 1] as u64) << 32 }

    /// Compression `c` (0..3) of eight triples: block `c`'s head words 0..4 and 8..18 (z, a), b words 0..18, and the carry stream
    /// from bit 1153 to bit 11569 (word 180 is left partial). `pz`, `pa`, `pb`: block `c` of lane 0 in the staging streams.
    #[inline(never)]
    unsafe fn oct_own<const LS: usize>(c: usize, comps: [&Compression; L], pz: *mut u64, pa: *mut u64, pb: *mut u64) {
        unsafe {
            let iw: [[u32; 28]; L] = std::array::from_fn(|l| words_of(comps[l]));
            let mut top = [0u64; L];
            for l in 0..L {
                let (z, a, b) = (pz.add(l * LS), pa.add(l * LS), pb.add(l * LS));
                for i in 0..4 { let v = w2(&iw[l], 2 * i); *z.add(i) = v; *a.add(i) = v; }
                let mut carry = (c == 0) as u64; // the constant slot (block 0 only)
                for i in 0..10 {
                    let v = w2(&iw[l], 8 + 2 * i);
                    let o = (v << 1) | carry;
                    carry = v >> 63;
                    *z.add(8 + i) = o; *a.add(8 + i) = o;
                }
                top[l] = carry; // slot 1152 = bit 31 of flags
                for i in 0..18 { *b.add(i) = !0; }
            }
            let mut st = load_state(&iw);
            let mut pk = Pk { z: acc_of(top), a: acc_of(top), b: _mm512_set1_epi64(1), s: 1, w: 18, pz, pa, pb };
            run::<LS>(&mut st, &mut pk, 0, 56);
            debug_assert!(pk.w == 180 && pk.s == 49);
            store::<LS>(pk.z, pz, 180); store::<LS>(pk.a, pa, 180); store::<LS>(pk.b, pb, 180);
        }
    }
    /// Compression 3 of eight triples. `p[j] = [z, a, b]`: block j of lane 0 in the staging streams. Requires `oct_own` to have run
    /// for the same blocks (word 180 holds the tail of the block's own carries). Writes words 4..8 (z, a) and 180..256.
    #[inline(never)]
    unsafe fn oct_split<const LS: usize>(comps: [&Compression; L], p: [[*mut u64; 3]; 3]) {
        unsafe {
            let iw: [[u32; 28]; L] = std::array::from_fn(|l| words_of(comps[l]));
            let mut st = load_state(&iw);
            for j in 0..3 {
                let [pz, pa, pb] = p[j];
                let ld = |q: *mut u64| acc_of(std::array::from_fn(|l| *q.add(l * LS + 180)));
                let mut pk = Pk { z: ld(pz), a: ld(pa), b: ld(pb), s: 49, w: 180, pz, pa, pb };
                run::<LS>(&mut st, &mut pk, CHUNK_G[j].0, CHUNK_G[j].1);
                let e = carry_end(j);
                debug_assert!(pk.w == e / 64 && pk.s as usize == e % 64);
                let (we, se) = (e / 64, e % 64);
                let (az, aa, ab) = (acc_to(pk.z), acc_to(pk.a), acc_to(pk.b));
                for l in 0..L {
                    let (z, a, b) = (pz.add(l * LS), pa.add(l * LS), pb.add(l * LS));
                    // free low window [256, 512): cv3 (block 0), m3[8..16] (block 1), zero (block 2)
                    for i in 0..4 {
                        let v = match j { 0 => w2(&iw[l], 2 * i), 1 => w2(&iw[l], 16 + 2 * i), _ => 0 };
                        *z.add(4 + i) = v; *a.add(4 + i) = v;
                    }
                    // end of the carries: zero rows (z = a = 0, b = 1) up to 15153
                    *z.add(we) = az[l]; *a.add(we) = aa[l]; *b.add(we) = ab[l] | (!0u64 << se);
                    for i in we + 1..236 { *z.add(i) = 0; *a.add(i) = 0; *b.add(i) = !0; }
                    // free high window [15153, 15409): m3[0..8] (block 0), t_lo, t_hi, block_len, flags (block 1), zero (block 2)
                    let hw: [u64; 4] = match j { 0 => std::array::from_fn(|i| w2(&iw[l], 8 + 2 * i)), 1 => [w2(&iw[l], 24), w2(&iw[l], 26), 0, 0], _ => [0; 4] };
                    let mut carry = 0u64;
                    for i in 0..4 { let o = (hw[i] << 49) | carry; carry = hw[i] >> 15; *z.add(236 + i) = o; *a.add(236 + i) = o; *b.add(236 + i) = !0; }
                    *z.add(240) = carry; *a.add(240) = carry; *b.add(240) = (1u64 << 49) - 1;
                    for i in 241..W { *z.add(i) = 0; *a.add(i) = 0; *b.add(i) = 0; }
                }
            }
        }
    }
    /// Eight consecutive triples (4 * 8 compressions) into the staging streams `sz`, `sa`, `sb` (each STAGE u64).
    #[inline(always)]
    pub unsafe fn oct(comps: &[Compression], sz: *mut u64, sa: *mut u64, sb: *mut u64) {
        unsafe {
            for c in 0..3 { oct_own::<LS3>(c, std::array::from_fn(|l| &comps[4 * l + c]), sz.add(c * W), sa.add(c * W), sb.add(c * W)); }
            oct_split::<LS3>(std::array::from_fn(|l| &comps[4 * l + 3]), std::array::from_fn(|j| [sz.add(j * W), sa.add(j * W), sb.add(j * W)]));
        }
    }
    /// Eight triples `tri[l]` (compressions `4 tri[l] + c` of `blocks`) into planes: block j of lane l at `p[j] + l * W` u64 for
    /// each of the streams z, a, b (`pz[j]`, `pa[j]`, `pb[j]`: lane 0 of block plane j).
    #[inline(always)]
    pub unsafe fn oct_planes(blocks: &[Compression], tri: [usize; L], pz: [*mut u64; 3], pa: [*mut u64; 3], pb: [*mut u64; 3]) {
        unsafe {
            for c in 0..3 { oct_own::<W>(c, std::array::from_fn(|l| &blocks[4 * tri[l] + c]), pz[c], pa[c], pb[c]); }
            oct_split::<W>(std::array::from_fn(|l| &blocks[4 * tri[l] + 3]), std::array::from_fn(|j| [pz[j], pa[j], pb[j]]));
        }
    }
    /// Same compression values generated at the point of use from the fresh seed.
    #[inline(always)]
    pub unsafe fn oct_planes_source(source: BlockSource<'_>, tri: [usize; L], pz: [*mut u64; 3], pa: [*mut u64; 3], pb: [*mut u64; 3]) {
        unsafe {
            if let BlockSource::Slice(blocks) = source { return oct_planes(blocks, tri, pz, pa, pb); }
            let pad: Compression = ([0; 8], [0; 16], 0, 0, 0);
            let blocks: [Compression; 4 * L] = std::array::from_fn(|i| source.with_block(4 * tri[i / 4] + i % 4, &pad, |v| *v));
            oct_planes(&blocks, std::array::from_fn(|i| i), pz, pa, pb);
        }
    }
    /// `n` u64 from `src` to `dst` (n a multiple of 8): non-temporal when `dst` is 64-byte aligned.
    #[inline(always)]
    pub unsafe fn copy_out(src: *const u64, dst: *mut u64, n: usize) {
        unsafe {
            if (dst as usize) % 64 == 0 {
                let mut i = 0;
                while i < n { _mm512_stream_si512(dst.add(i).cast(), _mm512_loadu_si512(src.add(i).cast())); i += 8; }
            } else { std::ptr::copy_nonoverlapping(src, dst, n); }
        }
    }
}

/// x86-64: the fast generator on stacked buffers (sub-instance j at cell offset `j * n * CELLS`), fused with Flock's streaming
/// round-one AB projection: `ab_out` receives every live residual window of
/// the three sub-instances and the zero projection of the dummy quarter.
/// Dense storage uses 2048 bytes per block; the optional compact layout uses
/// 1856 bytes for windows2..30, with the same logical dense extent. No stripes.
/// The level-0 commitment's pass 1 for `generate_stacked_fast_p1` (see zc.rs): the transform, its geometry, the pad and carried
/// rows of the fourth quarter, and the ambient codeword buffer.
#[cfg(target_arch = "x86_64")]
pub struct P1Ctx<'a> { pub ntt: &'a flock_core::ntt::AdditiveNttF128, pub p1: &'a crate::zc::P1, pub tail: &'a [F128], pub data: &'a mut [F128] }

#[cfg(target_arch = "x86_64")]
pub fn generate_stacked_fast(blocks: &[Compression], z: &mut [F128], a: &mut [F128], b: &mut [F128], ab_out: Option<&mut [u8]>) {
    generate_stacked_fast_p1(blocks, z, a, b, ab_out, None)
}

/// `generate_stacked_fast`; with `p1`, the batches are the commitment's pass-1 groups (blocks at a stride of 2^(16 - sb)), the z
/// planes of a group are the pass-1 staging itself, and pass 1 runs on them right after the group is generated, so the top
/// layers of the level-0 transform work on rows that never left the cache. Same z, a, b, AB projection and codeword rows.
#[cfg(target_arch = "x86_64")]
pub fn generate_stacked_fast_p1(blocks: &[Compression], z: &mut [F128], a: &mut [F128], b: &mut [F128], ab_out: Option<&mut [u8]>, p1: Option<P1Ctx>) {
    generate_stacked_fast_p1x(blocks, z, a, b, ab_out, p1, false)
}
/// `skip_dummy_ab`: leave the projection of the zero quarter unwritten (the caller's zero-check does not read it).
#[cfg(target_arch = "x86_64")]
pub fn generate_stacked_fast_p1x(blocks: &[Compression], z: &mut [F128], a: &mut [F128], b: &mut [F128], ab_out: Option<&mut [u8]>, p1: Option<P1Ctx>, skip_dummy_ab: bool) {
    generate_stacked_fast_source(BlockSource::Slice(blocks), z, a, b, ab_out, p1, skip_dummy_ab)
}

#[cfg(target_arch = "x86_64")]
pub fn generate_stacked_fast_source(blocks: BlockSource<'_>, z: &mut [F128], a: &mut [F128], b: &mut [F128], ab_out: Option<&mut [u8]>, p1: Option<P1Ctx>, skip_dummy_ab: bool) {
    use rayon::prelude::*;
    use std::sync::atomic::{AtomicBool, Ordering};
    let n = blocks.len() / 4;
    assert!(blocks.len() == 4 * n && n % 8 == 0 && n > 0);
    assert!(z.len() >= 3 * n * CELLS && a.len() >= 3 * n * CELLS && b.len() >= 3 * n * CELLS);
    const BB: usize = K / 8; // bytes per block
    const CBB: usize = 29 * 64; // residual windows2..30
    let compact = compact_ab_enabled();
    let ab_stride = if compact { CBB } else { BB };
    if let Some(o) = &ab_out {
        if compact {
            assert_eq!(n, 1 << 16, "compact allocation is the ranked m=32 shape");
            assert_eq!(o.len(), 4 * n * CBB);
        } else { assert!(o.len() >= 3 * n * BB && o.len() % BB == 0); }
    }
    let (zp, ap, bp) = (z.as_mut_ptr() as usize, a.as_mut_ptr() as usize, b.as_mut_ptr() as usize);
    let (abp, ab_len) = match &ab_out { Some(o) => (o.as_ptr() as usize, o.len()), None => (0, 0) };
    let inv = flock_core::zerocheck::shared_urm_inv_table();
    let direct_ab = direct_t::prepare(inv);
    let partial_ab = if compact { partial_ab::prepare(inv) } else { None };
    let residual = canonical_brand_enabled();
    let compact_plan = if compact {
        ab_out.as_ref().map(|out| flock_core::zerocheck::univariate_skip_optimized::prepare_round1_ab_window_plan(inv, out, true))
    } else { None };
    let window_plans = compact_plan.map(|plan| std::array::from_fn::<_, 29, _>(|i| plan.for_window(i + 2)));
    // One generated block (z, a, b at `sz`, `sa`, `sb`: W words each, hot) -> the global z, a, b (non-temporal) and its residual
    // AB projection. `sa` is consumed (the canonical one rows are removed in place for the projection).
    // SAFETY (caller): the staging pointers hold one block each; block `blk` of z, a, b and ab_out is owned by the caller.
    // diagnostics only (invalid proofs): bit 0 skips the AB projection, bit 1 the z, a, b copy-out
    let diag: u8 = std::env::var("ZC_GEN_DIAG").ok().and_then(|s| s.parse().ok()).unwrap_or(0);
    let emit = |sz: *const u64, sa: *mut u64, sb: *const u64, blk: usize, images: &Option<flock_core::zerocheck::univariate_skip_optimized::Round1AbTableImages>| unsafe {
        if diag & 2 != 0 {
            if diag & 1 == 0 && abp != 0 {
                if residual { remove_canonical_one_rows(&mut *(sa as *mut [u64; W])); }
                let ab = std::slice::from_raw_parts(sa as *const u8, BB);
                let bb = std::slice::from_raw_parts(sb as *const u8, BB);
                let out = std::slice::from_raw_parts_mut((abp as *mut u8).add(blk * ab_stride), ab_stride);
                if let Some(plans) = &window_plans { for win in 2..31 {
                    let aw: &[u8; 64] = ab[win * 64..(win + 1) * 64].try_into().unwrap();
                    let bw: &[u8; 64] = bb[win * 64..(win + 1) * 64].try_into().unwrap();
                    let dst: &mut [u8; 64] = (&mut out[(win - 2) * 64..(win - 1) * 64]).try_into().unwrap();
                    if partial_ab.is_some_and(|p| p.project(win, aw, bw, dst)) {
                        // The task publishes all streaming stores with its existing fence.
                    } else if let Some(p) = direct_ab { p.project(aw, bw, dst); } else {
                    flock_core::zerocheck::univariate_skip_optimized::round1_ab_inner_window_with_images(aw, bw, dst, win, inv, plans[win - 2], (*images).expect("compact images"));
                    }
                } }
            }
            return;
        }
        if diag & 1 != 0 {
            fast8::copy_out(sz, (zp as *mut u64).add(blk * W), W);
            fast8::copy_out(sa, (ap as *mut u64).add(blk * W), W);
            fast8::copy_out(sb, (bp as *mut u64).add(blk * W), W);
            return;
        }
        // Publish the genuine witness before changing the hot A staging words into the residual projection input.
        // Non-temporal stores capture source values in registers; the per-task sfence publishes them before join.
        if residual {
            fast8::copy_out(sz, (zp as *mut u64).add(blk * W), W);
            fast8::copy_out(sa, (ap as *mut u64).add(blk * W), W);
            fast8::copy_out(sb, (bp as *mut u64).add(blk * W), W);
        }
        if abp != 0 {
            if residual {
                let words: &mut [u64; W] = &mut *(sa as *mut [u64; W]);
                remove_canonical_one_rows(words);
            }
            let ab = std::slice::from_raw_parts(sa as *const u8, BB);
            let bb = std::slice::from_raw_parts(sb as *const u8, BB);
            let out = std::slice::from_raw_parts_mut((abp as *mut u8).add(blk * ab_stride), ab_stride);
            if let Some(plans) = &window_plans {
                for win in 2..31 {
                    let aw: &[u8; 64] = ab[win * 64..(win + 1) * 64].try_into().unwrap();
                    let bw: &[u8; 64] = bb[win * 64..(win + 1) * 64].try_into().unwrap();
                    let dst: &mut [u8; 64] = (&mut out[(win - 2) * 64..(win - 1) * 64]).try_into().unwrap();
                    // Checked generic/static-hint dispatcher: this never assumes Flock's interior B masks.
                    if partial_ab.is_some_and(|p| p.project(win, aw, bw, dst)) {
                        // The task publishes all streaming stores with its existing fence.
                    } else if let Some(p) = direct_ab { p.project(aw, bw, dst); } else {
                    flock_core::zerocheck::univariate_skip_optimized::round1_ab_inner_window_with_images(
                        aw, bw, dst, win, inv, plans[win - 2], (*images).expect("compact images"));
                    }
                }
            } else {
                flock_core::zerocheck::univariate_skip_optimized::precompute_round1_ab_inner_windows(ab, bb, out, inv, true);
            }
        }
        if !residual {
            fast8::copy_out(sz, (zp as *mut u64).add(blk * W), W);
            fast8::copy_out(sa, (ap as *mut u64).add(blk * W), W);
            fast8::copy_out(sb, (bp as *mut u64).add(blk * W), W);
        }
    };
    let images_of = || compact_plan.map(|plan| flock_core::zerocheck::univariate_skip_optimized::round1_ab_table_images(inv, plan));
    if let Some(cx) = p1 {
        let (ntt, pp, tail) = (cx.ntt, cx.p1, cx.tail);
        assert!(n == 1 << 16 && cx.data.len() == (1usize << 21) * pp.lanes);
        let (ns, stride) = (pp.slots(), pp.groups());
        assert!(ns % fast8::L == 0 && crate::zc::BLK * 2 == W);
        let dp = cx.data.as_mut_ptr() as usize;
        (0..pp.groups()).into_par_iter().for_each(|g| {
            let images = images_of();
            // SAFETY: group g owns blocks {g + i * stride} of every sub-instance in z, a, b and ab_out, and their rows of the
            // codeword buffer (zc::P1::finish); the staging areas are this thread's.
            crate::zc::with_stage(0, pp.u_cells(), |u| crate::zc::with_stage(1, pp.l_cells(), |l| crate::zc::with_stage(2, 2 * 3 * fast8::L * crate::zc::BLK, |sab| unsafe {
                let up = u.as_mut_ptr() as *mut u64; // z planes: block j of slot i at (j * ns + i) * W words
                let (sa, sb) = (sab.as_mut_ptr() as *mut u64, (sab.as_mut_ptr() as *mut u64).add(3 * fast8::L * W));
                for o in 0..ns / fast8::L {
                    let tri: [usize; fast8::L] = std::array::from_fn(|l| g + (fast8::L * o + l) * stride);
                    fast8::oct_planes_source(blocks, tri,
                        std::array::from_fn(|j| up.add((j * ns + fast8::L * o) * W)),
                        std::array::from_fn(|j| sa.add(j * fast8::L * W)),
                        std::array::from_fn(|j| sb.add(j * fast8::L * W)));
                    for l in 0..fast8::L { for j in 0..3 {
                        let so = (j * fast8::L + l) * W;
                        emit(up.add((j * ns + fast8::L * o + l) * W), sa.add(so), sb.add(so), j * n + tri[l], &images);
                    } }
                }
                pp.finish(ntt, g, u, l, tail, dp as *mut F128);
            })));
            flock_core::zerocheck::univariate_skip_optimized::abinner_publish_fence();
        });
    } else {
        (0..n / fast8::L).into_par_iter().with_min_len(4).for_each_init(
            // The image handles stay in worker-local state; no raw table pointer crosses threads.
            || (vec![0u64; fast8::STAGE], vec![0u64; fast8::STAGE], vec![0u64; fast8::STAGE], images_of()),
            |(sz, sa, sb, images), g| {
                let i0 = g * fast8::L;
                // SAFETY: batch g owns blocks i0..i0+8 of every sub-instance in z, a, b and ab_out (lengths checked above); the
                // staging vectors hold STAGE words each.
                unsafe {
                    match blocks {
                        BlockSource::Slice(v) => fast8::oct(&v[4 * i0..4 * (i0 + fast8::L)], sz.as_mut_ptr(), sa.as_mut_ptr(), sb.as_mut_ptr()),
                        _ => {
                            let pad: Compression = ([0; 8], [0; 16], 0, 0, 0);
                            let v: [Compression; 4 * fast8::L] = std::array::from_fn(|i| blocks.with_block(4 * i0 + i, &pad, |x| *x));
                            fast8::oct(&v, sz.as_mut_ptr(), sa.as_mut_ptr(), sb.as_mut_ptr());
                        }
                    }
                    for l in 0..fast8::L { for j in 0..3 {
                        let so = (3 * l + j) * W;
                        emit(sz.as_ptr().add(so), sa.as_mut_ptr().add(so), sb.as_ptr().add(so), j * n + i0 + l, images);
                    } }
                    flock_core::zerocheck::univariate_skip_optimized::abinner_publish_fence();
                }
            },
        );
    }
    // the zero quarter(s) behind the three sub-instances: the projection of an all-zero block, replicated
    if abp != 0 && ab_len > 3 * n * ab_stride && !skip_dummy_ab {
        let (zero, mut tz) = (vec![0u8; BB], vec![0u8; BB]);
        flock_core::zerocheck::univariate_skip_optimized::precompute_round1_ab_inner_windows(&zero, &zero, &mut tz, inv, false);
        let zero_projection = if compact { &tz[2 * 64..31 * 64] } else { &tz[..] };
        let tail = unsafe { std::slice::from_raw_parts_mut((abp as *mut u8).add(3 * n * ab_stride), ab_len - 3 * n * ab_stride) };
        tail.par_chunks_mut(ab_stride * 64).for_each(|c| for blk in c.chunks_mut(ab_stride) { blk.copy_from_slice(zero_projection); });
    }
    // once per process: the first batch against the reference generator, bit for bit
    static CHECKED: AtomicBool = AtomicBool::new(false);
    if diag == 0 && !CHECKED.swap(true, Ordering::Relaxed) {
        if residual {
            let kinds = row_kinds();
            for j in 0..3 { for bit in (0..1152).chain(15104..15360) {
                assert!(matches!(kinds[j * K + bit], 1 | 2 | 3), "one-row elision touched noncanonical row {j}:{bit}");
            } }
        }
        let mut t = Box::new(Tri { z: [0; 3 * W], a: [0; 3 * W], b: [0; 3 * W] });
        let (zw, aw, bw) = (u64s(z), u64s(a), u64s(b));
        for i in 0..fast8::L {
            let pad: Compression = ([0; 8], [0; 16], 0, 0, 0);
            let v: [Compression; 4] = std::array::from_fn(|c| blocks.with_block(4 * i + c, &pad, |x| *x));
            plain_triple(&v, &mut t);
            for j in 0..3 {
                let off = (j * n + i) * W;
                assert!(zw[off..off + W] == t.z[j * W..(j + 1) * W], "fast8 z differs from the reference: triple {i} block {j}");
                assert!(aw[off..off + W] == t.a[j * W..(j + 1) * W], "fast8 a differs from the reference: triple {i} block {j}");
                assert!(bw[off..off + W] == t.b[j * W..(j + 1) * W], "fast8 b differs from the reference: triple {i} block {j}");
                if residual {
                    // Exact row predicate oracle for each live sub-instance,
                    // checked independently of the optimized projection.
                    for word in (0..18).chain(236..240) {
                        assert_eq!(aw[off + word], zw[off + word], "canonical A=z, block {j} word {word}");
                        assert_eq!(bw[off + word], u64::MAX, "canonical B=1, block {j} word {word}");
                    }
                    assert_eq!(aw[off + 240], zw[off + 240]);
                    assert_eq!(bw[off + 240], dummy_b_mask_word(240));
                    assert_eq!(aw[off + 240] & !dummy_b_mask_word(240), 0);
                    for word in 241..W {
                        assert_eq!((zw[off + word], aw[off + word], bw[off + word]), (0, 0, 0));
                    }
                    // The residual plus removed-one projection must equal
                    // the original GF(2^8) AB projection byte for byte.
                    let mut ar: [u64; W] = aw[off..off + W].try_into().unwrap();
                    remove_canonical_one_rows(&mut ar);
                    let only_one: [u64; W] = std::array::from_fn(|w| aw[off + w] ^ ar[w]);
                    let mut full = [0u8; BB];
                    let mut rest = [0u8; BB];
                    let mut ones = [0u8; BB];
                    let bb = unsafe { std::slice::from_raw_parts(bw[off..].as_ptr().cast::<u8>(), BB) };
                    for (words, output) in [(&aw[off..off + W], &mut full[..]), (&ar[..], &mut rest[..]), (&only_one[..], &mut ones[..])] {
                        let aa = unsafe { std::slice::from_raw_parts(words.as_ptr().cast::<u8>(), BB) };
                        flock_core::zerocheck::univariate_skip_optimized::precompute_round1_ab_inner_windows(aa, bb, output, inv, false);
                    }
                    for k in 0..BB { assert_eq!(full[k], rest[k] ^ ones[k], "residual AB byte {k}"); }
                    if abp != 0 {
                        let actual = unsafe { std::slice::from_raw_parts((abp as *const u8).add((j * n + i) * ab_stride), ab_stride) };
                        let expected = if compact {
                            assert!(rest[..2 * 64].iter().chain(rest[31 * 64..].iter()).all(|&x| x == 0), "omitted projection windows must be zero");
                            &rest[2 * 64..31 * 64]
                        } else { &rest[..] };
                        assert_eq!(actual, expected, "published residual AB");
                    }
                }
            }
        }
    }
}

/// x86: parallel plain generator writing the three sub-instances into stacked buffers (sub-instance j at cell offset `j * n * CELLS`);
/// no stripes. Same z, a, b as `generate_plain`.
#[cfg(not(target_arch = "aarch64"))]
pub fn generate_stacked(blocks: &[Compression], z: &mut [F128], a: &mut [F128], b: &mut [F128]) {
    use rayon::prelude::*;
    let n = blocks.len() / 4;
    assert!(blocks.len() == 4 * n && n % 8 == 0 && n > 0);
    assert!(z.len() >= 3 * n * CELLS && a.len() >= 3 * n * CELLS && b.len() >= 3 * n * CELLS);
    let (zp, ap, bp) = (z.as_mut_ptr() as usize, a.as_mut_ptr() as usize, b.as_mut_ptr() as usize);
    (0..n).into_par_iter().with_min_len(64).for_each_init(
        || Box::new(Tri { z: [0; 3 * W], a: [0; 3 * W], b: [0; 3 * W] }),
        |t, i| {
            plain_triple(&blocks[4 * i..4 * i + 4], t);
            for j in 0..3 {
                let off = (j * n + i) * W;
                // SAFETY: triple i owns words [off, off + W) of every buffer (lengths checked above); disjoint across i and j.
                unsafe {
                    std::ptr::copy_nonoverlapping(t.z[j * W..].as_ptr(), (zp as *mut u64).add(off), W);
                    std::ptr::copy_nonoverlapping(t.a[j * W..].as_ptr(), (ap as *mut u64).add(off), W);
                    std::ptr::copy_nonoverlapping(t.b[j * W..].as_ptr(), (bp as *mut u64).add(off), W);
                }
            }
        },
    );
}
/// x86: parallel plain generator (same values as `generate_plain`), writing into `subs`.
#[cfg(not(target_arch = "aarch64"))]
pub fn generate_fast_into(blocks: &[Compression], subs: &mut [Sub; 3]) {
    use rayon::prelude::*;
    use std::sync::atomic::{AtomicBool, Ordering};
    let n = blocks.len() / 4;
    assert!(blocks.len() == 4 * n && n % 8 == 0 && n > 0);
    for s in subs.iter() { assert!(s.z.len() >= n * CELLS && s.a.len() >= n * CELLS && s.b.len() >= n * CELLS && s.stripe.len() >= n / 8 * K); }
    let zp: [usize; 3] = std::array::from_fn(|j| subs[j].z.as_mut_ptr() as usize);
    let ap: [usize; 3] = std::array::from_fn(|j| subs[j].a.as_mut_ptr() as usize);
    let bp: [usize; 3] = std::array::from_fn(|j| subs[j].b.as_mut_ptr() as usize);
    (0..n).into_par_iter().with_min_len(64).for_each_init(
        || Box::new(Tri { z: [0; 3 * W], a: [0; 3 * W], b: [0; 3 * W] }),
        |t, i| {
            plain_triple(&blocks[4 * i..4 * i + 4], t);
            for j in 0..3 {
                // SAFETY: triple i owns words [i W, (i+1) W) of every buffer; buffers hold n * CELLS F128 = n * W u64 (checked above).
                unsafe {
                    std::ptr::copy_nonoverlapping(t.z[j * W..].as_ptr(), (zp[j] as *mut u64).add(i * W), W);
                    std::ptr::copy_nonoverlapping(t.a[j * W..].as_ptr(), (ap[j] as *mut u64).add(i * W), W);
                    std::ptr::copy_nonoverlapping(t.b[j * W..].as_ptr(), (bp[j] as *mut u64).add(i * W), W);
                }
            }
        },
    );
    static CHECKED: AtomicBool = AtomicBool::new(false);
    for s in subs.iter_mut() {
        let Sub { z, stripe, .. } = s;
        let zw = u64s(z);
        if !CHECKED.swap(true, Ordering::Relaxed) {
            let mut a = vec![0u8; K]; let mut b = vec![0u8; K];
            stripe_naive(&zw[..8 * W], &mut a); stripe_fast(&zw[..8 * W], &mut b);
            assert!(a == b, "stripe_fast != stripe_naive");
        }
        stripe[..n / 8 * K].par_chunks_mut(K).enumerate().for_each(|(g, out)| stripe_fast(&zw[8 * g * W..8 * (g + 1) * W], out));
    }
}

// ---------------------------------------------------------------------------------------------------------------------------------
// Lincheck transpose of one triple through the XOR circuit (no matrix): given v over the 3 * 2^14 row slots, returns
// (A0^T v, B0^T v) over the 3 * 2^14 witness slots. Values are GF(2)-vectors (F128 used as a 128-bit XOR space).
// ---------------------------------------------------------------------------------------------------------------------------------
type X = [u128; 2]; // channel 0: A0^T v, channel 1: B0^T v
#[derive(Clone, Copy)]
enum Node { Leaf(usize), Const(u32), XorRot(usize, usize, usize), Add(usize, usize, usize) }
fn tape(c: usize) -> Vec<Node> {
    let mut t: Vec<Node> = Vec::new();
    let push = |n: Node, t: &mut Vec<Node>| -> usize { t.push(n); t.len() - 1 };
    let inp: Vec<usize> = (0..28).map(|w| push(Node::Leaf(input_base(c, w)), &mut t)).collect();
    let mut s: Vec<usize> = (0..8).map(|i| inp[i]).collect();
    for i in 0..4 { s.push(push(Node::Const(IV[i]), &mut t)); }
    for i in 24..28 { s.push(inp[i]); }
    for g in 0..56 {
        let [ia, ib, ic, id] = G_LANES[g % 8];
        let (mx, my) = (inp[8 + SCHED[g][0]], inp[8 + SCHED[g][1]]);
        let t0 = push(Node::Add(s[ia], s[ib], carry_base(c, g, 0)), &mut t);
        let a1 = push(Node::Add(t0, mx, carry_base(c, g, 1)), &mut t);
        let d1 = push(Node::XorRot(s[id], a1, 16), &mut t);
        let c1 = push(Node::Add(s[ic], d1, carry_base(c, g, 2)), &mut t);
        let b1 = push(Node::XorRot(s[ib], c1, 12), &mut t);
        let t1 = push(Node::Add(a1, b1, carry_base(c, g, 3)), &mut t);
        let a2 = push(Node::Add(t1, my, carry_base(c, g, 4)), &mut t);
        let d2 = push(Node::XorRot(d1, a2, 8), &mut t);
        let c2 = push(Node::Add(c1, d2, carry_base(c, g, 5)), &mut t);
        let b2 = push(Node::XorRot(b1, c2, 7), &mut t);
        s[ia] = a2; s[ib] = b2; s[ic] = c2; s[id] = d2;
    }
    t
}
pub fn transpose_triple(v: &[F128]) -> (Vec<F128>, Vec<F128>) {
    assert_eq!(v.len(), 3 * K);
    let val = |r: usize| -> u128 { v[r].lo as u128 | (v[r].hi as u128) << 64 };
    let mut out: Vec<X> = vec![[0; 2]; 3 * K];
    // rows that are not carry rows
    let kinds = row_kinds();
    for r in 0..3 * K {
        match kinds[r] {
            1 => out[C0][1] ^= val(r),
            2 => { out[r][0] ^= val(r); out[C0][1] ^= val(r); }
            3 => { out[C0][0] ^= val(r); out[C0][1] ^= val(r); }
            _ => {}
        }
    }
    // carry rows: reverse sweep of each compression's word circuit
    for c in 0..4 {
        let t = tape(c);
        let mut grad: Vec<[X; 32]> = vec![[[0; 2]; 32]; t.len()];
        for n in (0..t.len()).rev() {
            let g = grad[n];
            match t[n] {
                Node::Leaf(base) => for i in 0..32 { out[base + i][0] ^= g[i][0]; out[base + i][1] ^= g[i][1]; },
                Node::Const(val) => for i in 0..32 { if (val >> i) & 1 == 1 { out[C0][0] ^= g[i][0]; out[C0][1] ^= g[i][1]; } },
                Node::XorRot(x, y, rot) => for i in 0..32 {
                    // out_i = (x ^ y)_{(i + rot) mod 32}
                    let j = (i + rot) % 32;
                    for ch in 0..2 { grad[x][j][ch] ^= g[i][ch]; grad[y][j][ch] ^= g[i][ch]; }
                },
                Node::Add(x, y, cbase) => {
                    // sum_i = x_i ^ y_i ^ cin_i; row of carry slot i (i < 31): A = x_i ^ cin_i, B = y_i ^ cin_i; cin_i = XOR of carry slots j < i
                    let mut suffix: X = [0; 2]; // sum over i > j of the gradient on cin_i
                    for i in (0..32).rev() {
                        let (sa, sb) = if i < 31 { (val(cbase + i), val(cbase + i)) } else { (0, 0) };
                        let gx = [g[i][0] ^ sa, g[i][1]];
                        let gy = [g[i][0], g[i][1] ^ sb];
                        let gcin = [g[i][0] ^ sa, g[i][1] ^ sb];
                        for ch in 0..2 { grad[x][i][ch] ^= gx[ch]; grad[y][i][ch] ^= gy[ch]; }
                        if i < 31 { out[cbase + i][0] ^= suffix[0]; out[cbase + i][1] ^= suffix[1]; }
                        suffix[0] ^= gcin[0]; suffix[1] ^= gcin[1];
                    }
                }
            }
        }
    }
    let f = |x: u128| F128 { lo: x as u64, hi: (x >> 64) as u64 };
    (out.iter().map(|x| f(x[0])).collect(), out.iter().map(|x| f(x[1])).collect())
}

// ---------------------------------------------------------------------------------------------------------------------------------
// Test inputs
// ---------------------------------------------------------------------------------------------------------------------------------
struct Rng(u64);
impl Rng {
    fn next_u32(&mut self) -> u32 { self.0 = self.0.wrapping_add(0x9E3779B97F4A7C15); let mut z = self.0; z = (z ^ (z >> 30)).wrapping_mul(0xBF58476D1CE4E5B9); z = (z ^ (z >> 27)).wrapping_mul(0x94D049BB133111EB); (z ^ (z >> 31)) as u32 }
    fn next_u64(&mut self) -> u64 { (self.next_u32() as u64) << 32 | self.next_u32() as u64 }
}
/// `general`: random counter (64 bits), block_len, flags; otherwise the benchmark's shape (32-bit counter, block_len 64, flags 11) as in q_bench.rs.
fn blocks(seed: u64, n: usize, general: bool) -> Vec<Compression> {
    let mut r = Rng(seed);
    (0..n).map(|i| {
        let cv: [u32; 8] = std::array::from_fn(|_| r.next_u32());
        let m: [u32; 16] = std::array::from_fn(|_| r.next_u32());
        if general && i % 3 != 0 { (cv, m, r.next_u64(), r.next_u32(), r.next_u32()) } else { (cv, m, r.next_u32() as u64, 64u32, 11u32) }
    }).collect()
}
fn med(mut v: Vec<f64>) -> f64 { v.sort_by(f64::total_cmp); v[v.len() / 2] }
fn rd_u32(d: &[u8], p: &mut usize) -> u32 { let v = u32::from_le_bytes(d[*p..*p + 4].try_into().unwrap()); *p += 4; v }
fn rd_u64(d: &[u8], p: &mut usize) -> u64 { let v = u64::from_le_bytes(d[*p..*p + 8].try_into().unwrap()); *p += 8; v }

fn same(x: &[Sub; 3], y: &[Sub; 3]) -> bool {
    let mut ok = true;
    for j in 0..3 {
        for (name, p, q) in [("z", bytes_of(&x[j].z), bytes_of(&y[j].z)), ("a", bytes_of(&x[j].a), bytes_of(&y[j].a)), ("b", bytes_of(&x[j].b), bytes_of(&y[j].b)), ("stripe", &x[j].stripe[..], &y[j].stripe[..])] {
            if p != q { let at = p.iter().zip(q).position(|(u, v)| u != v).unwrap(); println!("  MISMATCH sub {j} {name} at byte {at} (block {}, word {})", at / 2048, at % 2048 / 8); ok = false; }
        }
    }
    ok
}

fn selfcheck(n: usize) -> bool {
    let mut ok = true;
    for (seed, general) in [(1u64, false), (2, true), (3, true)] {
        let bl = blocks(seed, 4 * n, general);
        let p = generate_plain(&bl);
        let f = generate_fast(&bl);
        // generate again into dirty buffers (pool reuse): every word must be overwritten
        let mut f2 = generate_fast(&blocks(seed + 100, 4 * n, general));
        #[cfg(target_arch = "aarch64")]
        generate_fast_into(&bl, &mut f2);
        #[cfg(not(target_arch = "aarch64"))]
        { f2 = generate_plain(&bl); }
        let e1 = same(&p, &f);
        let e2 = same(&p, &f2);
        // a AND b == z on every word; padding zero; outputs of the plain generator equal Flock's blake3_compress
        let mut rows_ok = true;
        for j in 0..3 {
            let (z, a, b) = (u64s(&p[j].z), u64s(&p[j].a), u64s(&p[j].b));
            rows_ok &= (0..z.len()).all(|i| a[i] & b[i] == z[i]);
            for blk in 0..n { for s in USEFUL..K { let i = blk * W + s / 64; rows_ok &= (z[i] >> (s % 64)) & 1 == 0 && (a[i] >> (s % 64)) & 1 == 0 && (b[i] >> (s % 64)) & 1 == 0; } }
        }
        let mut t = Box::new(Tri { z: [0; 3 * W], a: [0; 3 * W], b: [0; 3 * W] });
        let mut outs_ok = true;
        for i in 0..n {
            let o = plain_triple(&bl[4 * i..4 * i + 4], &mut t);
            for c in 0..4 { let (cv, m, ctr, l, fl) = &bl[4 * i + c]; outs_ok &= o[c] == blake3_compress(cv, m, *ctr, *l, *fl); }
        }
        println!("seed {seed} general={general} n={n} triples: fast==plain {e1}, fast into dirty buffers==plain {e2}, a&b==z and padding zero {rows_ok}, plain outputs==blake3_compress {outs_ok}");
        ok &= e1 && e2 && rows_ok && outs_ok;
        release(p); release(f); release(f2);
    }
    ok
}

fn vectors(path: &str) -> bool {
    let d = std::fs::read(path).expect("vectors file");
    assert_eq!(&d[..8], b"Q4VECv1\0");
    let mut p = 8;
    let n = rd_u32(&d, &mut p) as usize;
    assert!(n % 8 == 0);
    let mut bl: Vec<Compression> = Vec::new();
    let mut want: Vec<[Vec<u8>; 3]> = Vec::new(); // per triple: z, a, b (3 blocks of 2048 bytes each, concatenated)
    let mut outs: Vec<[u32; 16]> = Vec::new();
    for _ in 0..n {
        for _ in 0..4 {
            let cv: [u32; 8] = std::array::from_fn(|_| rd_u32(&d, &mut p));
            let m: [u32; 16] = std::array::from_fn(|_| rd_u32(&d, &mut p));
            let ctr = rd_u64(&d, &mut p);
            let l = rd_u32(&d, &mut p);
            let fl = rd_u32(&d, &mut p);
            bl.push((cv, m, ctr, l, fl));
        }
        want.push(std::array::from_fn(|_| { let v = d[p..p + 3 * 2048].to_vec(); p += 3 * 2048; v }));
        for _ in 0..4 { outs.push(std::array::from_fn(|_| rd_u32(&d, &mut p))); }
    }
    assert_eq!(p, d.len());
    let mut ok = true;
    for (name, subs) in [("plain", generate_plain(&bl)), ("fast", generate_fast(&bl))] {
        let mut bad = 0;
        for i in 0..n { for j in 0..3 {
            let r = i * 2048..(i + 1) * 2048;
            bad += (bytes_of(&subs[j].z)[r.clone()] != want[i][0][j * 2048..(j + 1) * 2048]) as usize;
            bad += (bytes_of(&subs[j].a)[r.clone()] != want[i][1][j * 2048..(j + 1) * 2048]) as usize;
            bad += (bytes_of(&subs[j].b)[r.clone()] != want[i][2][j * 2048..(j + 1) * 2048]) as usize;
        } }
        // stripes against the definition, from the checker's z
        let mut sbad = 0;
        for j in 0..3 { for g in 0..n / 8 { for i in 0..K {
            let mut wantb = 0u8;
            if i < STRIPE_WORDS * 64 { for r in 0..8 { wantb |= ((want[8 * g + r][0][j * 2048 + i / 8] >> (i % 8)) & 1) << r; } }
            sbad += (subs[j].stripe[g * K + i] != wantb) as usize;
        } } }
        println!("{name} generator vs checker vectors: {n} triples, {} block images compared, {bad} differ; stripe bytes differing {sbad}", n * 9);
        ok &= bad == 0 && sbad == 0;
        release(subs);
    }
    let obad = (0..4 * n).filter(|&i| { let (cv, m, ctr, l, fl) = &bl[i]; blake3_compress(cv, m, *ctr, *l, *fl) != outs[i] }).count();
    println!("checker's reference outputs vs Flock blake3_compress: {} compressions, {obad} differ", 4 * n);
    ok && obad == 0
}

fn matrices(path: &str) -> bool {
    let d = std::fs::read(path).expect("matrices file");
    assert_eq!(&d[..8], b"Q4MATv1\0");
    let mut p = 8;
    let (nloc, ncar, rb, nglob) = (rd_u32(&d, &mut p) as usize, rd_u32(&d, &mut p) as usize, rd_u32(&d, &mut p) as usize, rd_u32(&d, &mut p) as usize);
    assert_eq!((nloc, ncar, nglob), (11313, 10416, 3 * K));
    let rows: Vec<usize> = (0..ncar).map(|_| rd_u32(&d, &mut p) as usize).collect();
    let a_rows = &d[p..p + ncar * rb]; p += ncar * rb;
    let b_rows = &d[p..p + ncar * rb]; p += ncar * rb;
    let o_rows = &d[p..p + 512 * rb]; p += 512 * rb;
    let maps: Vec<Vec<usize>> = (0..4).map(|_| (0..nloc).map(|_| rd_u32(&d, &mut p) as usize).collect()).collect();
    let kinds = &d[p..p + nglob]; p += nglob;
    assert_eq!(p, d.len());
    let mut ok = true;
    // 1. the slot map of this file equals the checker's
    let mut map_bad = 0;
    for c in 0..4 {
        map_bad += (maps[c][0] != C0) as usize;
        for w in 0..28 { for b in 0..32 { map_bad += (maps[c][1 + 32 * w + b] != input_base(c, w) + b) as usize; } }
        for g in 0..56 { for k in 0..6 { for b in 0..31 { map_bad += (maps[c][897 + 186 * g + 31 * k + b] != carry_base(c, g, k) + b) as usize; } } }
    }
    let kind_bad = row_kinds().iter().zip(kinds).filter(|(x, y)| x != y).count();
    println!("slot map vs checker: {map_bad} column differences, {kind_bad} row-class differences");
    ok &= map_bad == 0 && kind_bad == 0;
    // 2. transpose through the XOR circuit vs the explicit matrices
    let bits = |row: &[u8]| -> Vec<usize> { (0..nloc).filter(|&i| (row[i / 8] >> (i % 8)) & 1 == 1).collect() };
    let (mut nnz_a, mut nnz_b) = (0usize, 0usize);
    let a_cols: Vec<Vec<usize>> = (0..ncar).map(|i| bits(&a_rows[i * rb..(i + 1) * rb])).collect();
    let b_cols: Vec<Vec<usize>> = (0..ncar).map(|i| bits(&b_rows[i * rb..(i + 1) * rb])).collect();
    let mut r = Rng(4242);
    for trial in 0..3 {
        let v: Vec<F128> = (0..3 * K).map(|_| F128 { lo: r.next_u64(), hi: r.next_u64() }).collect();
        let (mut ea, mut eb) = (vec![F128::ZERO; 3 * K], vec![F128::ZERO; 3 * K]);
        let x = |t: &mut F128, s: F128| { t.lo ^= s.lo; t.hi ^= s.hi; };
        nnz_a = 0; nnz_b = 0;
        for row in 0..3 * K {
            match kinds[row] {
                1 => { x(&mut eb[C0], v[row]); nnz_b += 1; }
                2 => { x(&mut ea[row], v[row]); x(&mut eb[C0], v[row]); nnz_a += 1; nnz_b += 1; }
                3 => { x(&mut ea[C0], v[row]); x(&mut eb[C0], v[row]); nnz_a += 1; nnz_b += 1; }
                _ => {}
            }
        }
        for c in 0..4 { for i in 0..ncar {
            let row = maps[c][rows[i]];
            assert_eq!(kinds[row], 4);
            for &lc in &a_cols[i] { x(&mut ea[maps[c][lc]], v[row]); }
            for &lc in &b_cols[i] { x(&mut eb[maps[c][lc]], v[row]); }
            nnz_a += a_cols[i].len(); nnz_b += b_cols[i].len();
        } }
        let t = Instant::now();
        let (ta, tb) = transpose_triple(&v);
        let dt = t.elapsed().as_secs_f64();
        let (da, db) = ((0..3 * K).filter(|&i| ta[i] != ea[i]).count(), (0..3 * K).filter(|&i| tb[i] != eb[i]).count());
        let nz = (0..3 * K).filter(|&i| ea[i] != F128::ZERO).count();
        println!("transpose trial {trial}: A0^T v differs in {da} slots, B0^T v in {db} slots (of {}; {nz} nonzero in A0^T v); circuit transpose {:.2} ms", 3 * K, dt * 1e3);
        ok &= da == 0 && db == 0;
    }
    println!("explicit matrices: nnz(A0) = {nnz_a}, nnz(B0) = {nnz_b}");
    // 3. output forms on witnesses of the fast generator vs blake3_compress
    let n = 8;
    let bl = blocks(77, 4 * n, true);
    let subs = generate_fast(&bl);
    let o_cols: Vec<Vec<usize>> = (0..512).map(|i| bits(&o_rows[i * rb..(i + 1) * rb])).collect();
    let mut obad = 0;
    for i in 0..n { for c in 0..4 {
        let (cv, m, ctr, l, fl) = &bl[4 * i + c];
        let want = blake3_compress(cv, m, *ctr, *l, *fl);
        let zbit = |g: usize| -> u32 { ((u64s(&subs[g / K].z)[i * W + (g % K) / 64] >> (g % 64)) & 1) as u32 };
        for f in 0..512 {
            let got = o_cols[f].iter().fold(0u32, |acc, &lc| acc ^ zbit(maps[c][lc]));
            obad += (got != (want[f / 32] >> (f % 32)) & 1) as usize;
        }
    } }
    println!("output forms (512 per compression) on {} generated compressions vs blake3_compress: {obad} bits differ", 4 * n);
    release(subs);
    ok && obad == 0
}

fn bench(runs: usize, lg: usize) {
    let n = 1usize << lg;
    println!("threads={} triples=2^{lg} compressions={}", rayon::current_num_threads(), 4 * n);
    let sets: Vec<Vec<Compression>> = (0..2).map(|i| blocks(0xC0FFEE ^ i as u64, 4 * n, false)).collect();
    let fsets: Vec<Vec<Compression>> = (0..3).map(|i| blocks(0xBEEF ^ i as u64, n, false)).collect();
    let (mut tq, mut tf, mut tp) = (vec![], vec![], vec![]);
    for run in 0..=runs {
        let t = Instant::now();
        let subs = generate_fast(&sets[run % 2]);
        let q = t.elapsed().as_secs_f64();
        black_box(&subs);
        release(subs);
        // Flock's generator for the same three sub-instance shapes (3 * 2^lg Flock compressions)
        let t = Instant::now();
        let w: Vec<_> = (0..3).map(|s| flock_prover::r1cs_hashes::blake3::generate_witness_with_ab_packed_and_lincheck(&fsets[s], lg)).collect();
        let f = t.elapsed().as_secs_f64();
        black_box(&w);
        for (z, a, b, s) in w { flock_core::scratch::give_f128(z); flock_core::scratch::give_f128(a); flock_core::scratch::give_f128(b); crate::zc::give_u8(s); }
        let mut pl = f64::NAN;
        if lg <= 12 { let t = Instant::now(); let subs = generate_plain(&sets[run % 2]); pl = t.elapsed().as_secs_f64(); release(subs); }
        if run > 0 { tq.push(q); tf.push(f); tp.push(pl); println!("run {run}: q4 fast {q:.4} s   Flock generator x3 {f:.4} s   q4 plain {pl:.4} s"); }
    }
    let mn = |v: &Vec<f64>| v.iter().cloned().fold(f64::MAX, f64::min);
    println!("MEDIAN q4 fast {:.4} s (min {:.4})   Flock x3 {:.4} s (min {:.4})   plain {:.4}", med(tq.clone()), mn(&tq), med(tf.clone()), mn(&tf), med(tp));
}

// ---------------------------------------------------------------------------------------------------------------------------------
// Zero-check feed
// ---------------------------------------------------------------------------------------------------------------------------------
use flock_core::hash::HashKind;
use flock_prover::challenger::{Challenger, FsChallenger};
#[derive(Clone, PartialEq, Debug)]
enum Ev { Label(Vec<u8>), Obs(Vec<F128>), Bytes(Vec<u8>), Sample(Vec<F128>), Grind(u32, u64) }
struct Rec { fs: FsChallenger, log: Vec<Ev> }
impl Challenger for Rec {
    fn observe_label(&mut self, l: &[u8]) { self.log.push(Ev::Label(l.to_vec())); self.fs.observe_label(l) }
    fn observe_f128(&mut self, v: F128) { self.log.push(Ev::Obs(vec![v])); self.fs.observe_f128(v) }
    fn observe_f128_slice(&mut self, v: &[F128]) { self.log.push(Ev::Obs(v.to_vec())); self.fs.observe_f128_slice(v) }
    fn observe_bytes(&mut self, b: &[u8]) { self.log.push(Ev::Bytes(b.to_vec())); self.fs.observe_bytes(b) }
    fn sample_f128(&mut self) -> F128 { let v = self.fs.sample_f128(); self.log.push(Ev::Sample(vec![v])); v }
    fn sample_f128_vec(&mut self, n: usize) -> Vec<F128> { let v = self.fs.sample_f128_vec(n); self.log.push(Ev::Sample(v.clone())); v }
    fn grind_pow(&mut self, bits: u32) -> u64 { let v = self.fs.grind_pow(bits); self.log.push(Ev::Grind(bits, v)); v }
}
/// Replays the recorded challenges to Flock's zero-check verifier and checks that what the verifier absorbs is what the prover sent.
struct Replay<'a> { log: &'a [Ev], pos: usize, obs_mismatch: usize }
impl Replay<'_> {
    fn flat_obs(&mut self, v: &[F128]) {
        // the prover may have sent a slice as single values or the other way round: compare the flattened streams
        let mut i = 0;
        while i < v.len() {
            match self.log.get(self.pos) {
                Some(Ev::Obs(w)) => { let k = w.len().min(v.len() - i); if w.len() != k || w[..] != v[i..i + k] { self.obs_mismatch += 1; } i += k; self.pos += 1; }
                _ => { self.obs_mismatch += 1; return; }
            }
        }
    }
}
impl Challenger for Replay<'_> {
    fn observe_label(&mut self, l: &[u8]) { if self.log.get(self.pos) != Some(&Ev::Label(l.to_vec())) { self.obs_mismatch += 1; } else { self.pos += 1; } }
    fn observe_f128(&mut self, v: F128) { self.flat_obs(&[v]) }
    fn observe_f128_slice(&mut self, v: &[F128]) { self.flat_obs(v) }
    fn observe_bytes(&mut self, b: &[u8]) { if self.log.get(self.pos) != Some(&Ev::Bytes(b.to_vec())) { self.obs_mismatch += 1; } else { self.pos += 1; } }
    fn sample_f128(&mut self) -> F128 { match self.log.get(self.pos) { Some(Ev::Sample(v)) if v.len() == 1 => { self.pos += 1; v[0] } _ => { self.obs_mismatch += 1; F128::ZERO } } }
    fn sample_f128_vec(&mut self, n: usize) -> Vec<F128> { match self.log.get(self.pos) { Some(Ev::Sample(v)) if v.len() == n => { self.pos += 1; v.clone() } _ => { self.obs_mismatch += 1; vec![F128::ZERO; n] } } }
    fn grind_pow(&mut self, bits: u32) -> u64 { match self.log.get(self.pos) { Some(Ev::Grind(b, v)) if *b == bits => { self.pos += 1; *v } _ => { self.obs_mismatch += 1; 0 } } }
}
fn hash_f(h: &mut blake3::Hasher, v: &[F128]) { for x in v { h.update(&x.lo.to_le_bytes()); h.update(&x.hi.to_le_bytes()); } }

fn zc(which: &str, runs: usize, bad: bool) {
    use flock_prover::pcs::ligerito::LigeritoProfile;
    use flock_prover::r1cs_hashes::blake3::{Blake3Setup, generate_witness_with_ab_packed_and_lincheck};
    const LG: usize = 16;
    assert!(std::env::var_os("Q_SKIP_L0_COMMIT").is_some(), "set Q_SKIP_L0_COMMIT=1 (and FLOCK_WIDE_M=30)");
    let n = 1usize << LG;
    let mut setup = Blake3Setup::with_profile(n, LigeritoProfile::Secure);
    setup.pcs_params.merkle_hash = HashKind::Blake3;
    println!("m={} threads={} witness={which} bad={bad} FLOCK_WIDE_M={:?}", setup.m(), rayon::current_num_threads(), std::env::var("FLOCK_WIDE_M").ok());
    let mut times = vec![];
    for run in 0..=runs {
        // the same inputs every run, so the digests of all runs (and of other processes) are comparable
        let (z, mut a, b, stripe) = match which {
            "flock" => generate_witness_with_ab_packed_and_lincheck(&blocks(0xC0FFEE, n, false), LG),
            _ => {
                let j: usize = which[1..].parse().unwrap();
                let mut subs = generate_fast(&blocks(0xC0FFEE, 4 * n, false)).into_iter().collect::<Vec<_>>();
                let s = subs.remove(j);
                for o in subs { flock_core::scratch::give_f128(o.z); flock_core::scratch::give_f128(o.a); flock_core::scratch::give_f128(o.b); crate::zc::give_u8(o.stripe); }
                (s.z, s.a, s.b, s.stripe)
            }
        };
        if bad {
            // flip one bit of a at a carry row whose b bit is 1: the row a*b = z no longer holds
            let (blk, mut s) = (12345usize, 5000usize);
            while (u64s(&b)[blk * W + s / 64] >> (s % 64)) & 1 == 0 { s += 1; }
            u64s_mut(&mut a)[blk * W + s / 64] ^= 1 << (s % 64);
            println!("  flipped a at block {blk} slot {s}");
        }
        let mut ch = Rec { fs: FsChallenger::with_hash(b"q4-zc-v0", HashKind::Blake3), log: vec![] };
        let t = Instant::now();
        let core = flock_prover::prover::prove_fast_core(&setup.r1cs, &setup.pcs_params, z, a, b, stripe, setup.lincheck_circuit(), &mut ch);
        let dt = t.elapsed().as_secs_f64();
        if run > 0 { times.push(dt); }
        // digests: zero-check messages; whole transcript (everything the prover sent, including Flock's lincheck for its own circuit)
        let zp = &core.zc_proof;
        let mut h = blake3::Hasher::new();
        hash_f(&mut h, &zp.round1_ab); hash_f(&mut h, &zp.round1_c);
        for (x, y) in &zp.multilinear_rounds { hash_f(&mut h, &[*x, *y]); }
        hash_f(&mut h, &[zp.final_a_eval, zp.final_b_eval, zp.final_c_eval]);
        let zc_digest = h.finalize().to_hex();
        let mut h = blake3::Hasher::new();
        for e in &ch.log { match e { Ev::Obs(v) => hash_f(&mut h, v), Ev::Bytes(b) | Ev::Label(b) => { h.update(b); } _ => {} } }
        let all_digest = h.finalize().to_hex();
        // Flock's zero-check verifier on the recorded transcript, from the zero-check's label on
        let start = ch.log.iter().position(|e| *e == Ev::Label(b"flock-zerocheck-v0".to_vec())).expect("zero-check label");
        let mut rp = Replay { log: &ch.log[start..], pos: 0, obs_mismatch: 0 };
        let res = flock_core::zerocheck::verify(setup.m(), zp, &mut rp);
        let verdict = match &res { Ok(c) => format!("ACCEPT (a_eval*b_eval chain closed; claim evals equal the proof's finals: {})", c.a_eval == zp.final_a_eval && c.b_eval == zp.final_b_eval && c.c_eval == zp.final_c_eval), Err(e) => format!("REJECT {e:?}") };
        println!("run {run}: prove_fast_core {dt:.4} s  zc digest {}  transcript digest {}  messages {}  verifier: {verdict}; transcript mismatches {}", &zc_digest[..16], &all_digest[..16], ch.log.len(), rp.obs_mismatch);
        black_box(&core);
        drop(core);
    }
    if !times.is_empty() { println!("MEDIAN prove_fast_core {:.4} s  MIN {:.4}", med(times.clone()), times.iter().cloned().fold(f64::MAX, f64::min)); }
}

#[cfg(target_arch = "aarch64")]
fn prof() {
    let n = 256usize; // triples
    let bl = blocks(5, 4 * n, false);
    let mut subs = generate_fast(&bl);
    let p = Ptrs {
        z: std::array::from_fn(|j| subs[j].z.as_mut_ptr() as *mut u64), a: std::array::from_fn(|j| subs[j].a.as_mut_ptr() as *mut u64),
        b: std::array::from_fn(|j| subs[j].b.as_mut_ptr() as *mut u64), st: std::array::from_fn(|j| subs[j].stripe.as_mut_ptr()),
    };
    let reps = 40;
    let (mut t_own, mut t_split, mut t_stripe) = (f64::MAX, f64::MAX, f64::MAX);
    for _ in 0..reps {
        unsafe {
            let t = Instant::now();
            for t0 in (0..n).step_by(4) { for c in 0..3 {
                fast::quad_own(c, std::array::from_fn(|l| &bl[4 * (t0 + l) + c]), std::array::from_fn(|l| p.z[c].add((t0 + l) * W)), std::array::from_fn(|l| p.a[c].add((t0 + l) * W)), std::array::from_fn(|l| p.b[c].add((t0 + l) * W)));
            } }
            t_own = t_own.min(t.elapsed().as_secs_f64());
            let t = Instant::now();
            for t0 in (0..n).step_by(4) {
                fast::quad_split(std::array::from_fn(|l| &bl[4 * (t0 + l) + 3]), std::array::from_fn(|j| [std::array::from_fn(|l| p.z[j].add((t0 + l) * W)), std::array::from_fn(|l| p.a[j].add((t0 + l) * W)), std::array::from_fn(|l| p.b[j].add((t0 + l) * W))]));
            }
            t_split = t_split.min(t.elapsed().as_secs_f64());
            let t = Instant::now();
            for g in 0..n / 8 { for j in 0..3 { fast::stripe8(p.z[j].add(8 * g * W), p.st[j].add(g * K)); } }
            t_stripe = t_stripe.min(t.elapsed().as_secs_f64());
        }
    }
    let per = |t: f64, k: usize| t * 1e9 / k as f64;
    println!("fastest of {reps}: own {:.1} ns/compression, split {:.1} ns/compression, stripes {:.1} ns/block; per triple {:.1} ns => 2^16 triples {:.4} s (cache-resident estimate, not a measurement at size)",
        per(t_own, 3 * n), per(t_split, n), per(t_stripe, 3 * n), per(t_own + t_split + t_stripe, n), (t_own + t_split + t_stripe) / n as f64 * 65536.0);
    release(subs);
}
#[cfg(not(target_arch = "aarch64"))]
fn prof() {}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let mode = a.get(1).map(|s| s.as_str()).unwrap_or("selfcheck");
    let _ = flock_prover::init_perf_thread_pool();
    let ok = match mode {
        "selfcheck" => selfcheck(a.get(2).and_then(|x| x.parse().ok()).unwrap_or(64)),
        "vectors" => vectors(&a[2]),
        "matrices" => matrices(&a[2]),
        "bench" => { bench(a.get(2).and_then(|x| x.parse().ok()).unwrap_or(7), a.get(3).and_then(|x| x.parse().ok()).unwrap_or(16)); true }
        "prof" => { prof(); true }
        "zc" => { zc(&a[2], a.get(3).and_then(|x| x.parse().ok()).unwrap_or(1), a.get(4).map(|s| s == "bad").unwrap_or(false)); true }
        _ => panic!("mode"),
    };
    println!("RESULT {mode}: {}", if ok { "PASS" } else { "FAIL" });
    if !ok { std::process::exit(1); }
}

// ---------------------------------------------------------------------------------------------------------------------------------
// REGEN screen (X86_FULL track 4, ~/zx6-regen): `fast8` with a stream mask. M bit 0 = z, bit 1 = a, bit 2 = b; disabled streams are
// neither packed nor stored. Same staging layout as fast8 (lane l, block j at u64 offset (3 l + j) W of each stream). Not used by the
// prover; values of the enabled streams equal fast8's (checked by the screen against the stored witness).
// ---------------------------------------------------------------------------------------------------------------------------------
#[cfg(target_arch = "x86_64")]
pub mod regen8 {
    use super::*;
    use core::arch::x86_64::*;
    type V = __m256i;
    pub const L: usize = 8;
    pub const LS3: usize = 3 * W;
    pub const STAGE: usize = L * LS3;
    struct Pk { z: __m512i, a: __m512i, b: __m512i, s: i64, w: usize, pz: *mut u64, pa: *mut u64, pb: *mut u64 }
    struct St { s: [V; 16], m: [V; 16] }
    #[inline(always)]
    unsafe fn store<const LS: usize>(v: __m512i, p: *mut u64, w: usize) {
        unsafe {
            let idx = _mm512_setr_epi64(0, LS as i64, 2 * LS as i64, 3 * LS as i64, 4 * LS as i64, 5 * LS as i64, 6 * LS as i64, 7 * LS as i64);
            _mm512_i64scatter_epi64::<8>(p.add(w).cast(), idx, v);
        }
    }
    #[inline(always)]
    unsafe fn acc_of(x: [u64; 8]) -> __m512i { unsafe { _mm512_loadu_si512(x.as_ptr().cast()) } }
    #[inline(always)]
    unsafe fn acc_to(a: __m512i) -> [u64; 8] { let mut x = [0u64; 8]; unsafe { _mm512_storeu_si512(x.as_mut_ptr().cast(), a); } x }
    #[inline(always)]
    unsafe fn zip(p0: V, p1: V) -> __m512i { unsafe { _mm512_or_si512(_mm512_cvtepu32_epi64(p0), _mm512_slli_epi64::<32>(_mm512_cvtepu32_epi64(p1))) } }
    #[inline(always)]
    unsafe fn push1<const LS: usize>(acc: &mut __m512i, v: __m512i, p: *mut u64, s: i64, w: usize) {
        unsafe {
            if s >= 2 {
                let sl = _mm_cvtsi64_si128(s - 1);
                let sr = _mm_cvtsi64_si128(65 - s);
                store::<LS>(_mm512_or_si512(*acc, _mm512_sll_epi64(v, sl)), p, w);
                *acc = _mm512_srl_epi64(v, sr);
            } else if s == 1 {
                *acc = _mm512_or_si512(*acc, v);
            } else {
                *acc = _mm512_or_si512(*acc, _mm512_srli_epi64::<1>(v));
            }
        }
    }
    #[inline(always)]
    unsafe fn push<const LS: usize, const M: u8>(pk: &mut Pk, z0: V, z1: V, a0: V, a1: V, b0: V, b1: V) {
        unsafe {
            let (s, w) = (pk.s, pk.w);
            if M & 1 != 0 { push1::<LS>(&mut pk.z, zip(z0, z1), pk.pz, s, w); }
            if M & 2 != 0 { push1::<LS>(&mut pk.a, zip(a0, a1), pk.pa, s, w); }
            if M & 4 != 0 { push1::<LS>(&mut pk.b, zip(b0, b1), pk.pb, s, w); }
            if s >= 2 { pk.s -= 2; pk.w += 1; } else { pk.s += 62; }
        }
    }
    #[inline(always)]
    unsafe fn addp(x: V, y: V) -> (V, V, V) { unsafe { let s = _mm256_add_epi32(x, y); (s, _mm256_xor_si256(y, s), _mm256_xor_si256(x, s)) } }
    #[inline(always)]
    unsafe fn pair<const LS: usize, const M: u8>(pk: &mut Pk, l0: V, r0: V, l1: V, r1: V) {
        unsafe {
            let m31 = _mm256_set1_epi32(0x7fff_ffff);
            let (a0, b0) = (_mm256_slli_epi32::<1>(l0), _mm256_slli_epi32::<1>(r0));
            let (a1, b1) = (_mm256_and_si256(l1, m31), _mm256_and_si256(r1, m31));
            push::<LS, M>(pk, _mm256_and_si256(a0, b0), _mm256_and_si256(a1, b1), a0, a1, b0, b1);
        }
    }
    #[inline(always)]
    unsafe fn run<const LS: usize, const M: u8>(st: &mut St, pk: &mut Pk, g0: usize, g1: usize) {
        unsafe {
            for g in g0..g1 {
                let [ia, ib, ic, id] = G_LANES[g % 8];
                let (mx, my) = (st.m[SCHED[g][0]], st.m[SCHED[g][1]]);
                let (a, b, c, d) = (st.s[ia], st.s[ib], st.s[ic], st.s[id]);
                let (t0, l0, r0) = addp(a, b);
                let (a1, l1, r1) = addp(t0, mx);
                pair::<LS, M>(pk, l0, r0, l1, r1);
                let d1 = _mm256_ror_epi32::<16>(_mm256_xor_si256(d, a1));
                let (c1, l2, r2) = addp(c, d1);
                let b1 = _mm256_ror_epi32::<12>(_mm256_xor_si256(b, c1));
                let (t1, l3, r3) = addp(a1, b1);
                pair::<LS, M>(pk, l2, r2, l3, r3);
                let (a2, l4, r4) = addp(t1, my);
                let d2 = _mm256_ror_epi32::<8>(_mm256_xor_si256(d1, a2));
                let (c2, l5, r5) = addp(c1, d2);
                let b2 = _mm256_ror_epi32::<7>(_mm256_xor_si256(b1, c2));
                pair::<LS, M>(pk, l4, r4, l5, r5);
                st.s[ia] = a2; st.s[ib] = b2; st.s[ic] = c2; st.s[id] = d2;
            }
        }
    }
    #[inline(always)]
    unsafe fn load_state(iw: &[[u32; 28]; L]) -> St {
        unsafe {
            let g = |w: usize| { let x: [u32; L] = std::array::from_fn(|l| iw[l][w]); _mm256_loadu_si256(x.as_ptr().cast()) };
            let iv = |i: usize| _mm256_set1_epi32(IV[i] as i32);
            St { s: [g(0), g(1), g(2), g(3), g(4), g(5), g(6), g(7), iv(0), iv(1), iv(2), iv(3), g(24), g(25), g(26), g(27)], m: std::array::from_fn(|i| g(8 + i)) }
        }
    }
    #[inline(always)]
    fn w2(iw: &[u32; 28], i: usize) -> u64 { iw[i] as u64 | (iw[i + 1] as u64) << 32 }
    #[inline(never)]
    unsafe fn oct_own<const LS: usize, const M: u8>(c: usize, comps: [&Compression; L], pz: *mut u64, pa: *mut u64, pb: *mut u64) {
        unsafe {
            let iw: [[u32; 28]; L] = std::array::from_fn(|l| words_of(comps[l]));
            let mut top = [0u64; L];
            for l in 0..L {
                let (z, a, b) = (pz.add(l * LS), pa.add(l * LS), pb.add(l * LS));
                for i in 0..4 { let v = w2(&iw[l], 2 * i); if M & 1 != 0 { *z.add(i) = v; } if M & 2 != 0 { *a.add(i) = v; } }
                let mut carry = (c == 0) as u64;
                for i in 0..10 {
                    let v = w2(&iw[l], 8 + 2 * i);
                    let o = (v << 1) | carry;
                    carry = v >> 63;
                    if M & 1 != 0 { *z.add(8 + i) = o; } if M & 2 != 0 { *a.add(8 + i) = o; }
                }
                top[l] = carry;
                if M & 4 != 0 { for i in 0..18 { *b.add(i) = !0; } }
            }
            let mut st = load_state(&iw);
            let mut pk = Pk { z: acc_of(top), a: acc_of(top), b: _mm512_set1_epi64(1), s: 1, w: 18, pz, pa, pb };
            run::<LS, M>(&mut st, &mut pk, 0, 56);
            if M & 1 != 0 { store::<LS>(pk.z, pz, 180); }
            if M & 2 != 0 { store::<LS>(pk.a, pa, 180); }
            if M & 4 != 0 { store::<LS>(pk.b, pb, 180); }
        }
    }
    #[inline(never)]
    unsafe fn oct_split<const LS: usize, const M: u8>(comps: [&Compression; L], p: [[*mut u64; 3]; 3]) {
        unsafe {
            let iw: [[u32; 28]; L] = std::array::from_fn(|l| words_of(comps[l]));
            let mut st = load_state(&iw);
            for j in 0..3 {
                let [pz, pa, pb] = p[j];
                let ld = |q: *mut u64, on: bool| if on { acc_of(std::array::from_fn(|l| *q.add(l * LS + 180))) } else { _mm512_setzero_si512() };
                let mut pk = Pk { z: ld(pz, M & 1 != 0), a: ld(pa, M & 2 != 0), b: ld(pb, M & 4 != 0), s: 49, w: 180, pz, pa, pb };
                run::<LS, M>(&mut st, &mut pk, CHUNK_G[j].0, CHUNK_G[j].1);
                let e = carry_end(j);
                let (we, se) = (e / 64, e % 64);
                let (az, aa, ab) = (acc_to(pk.z), acc_to(pk.a), acc_to(pk.b));
                for l in 0..L {
                    let (z, a, b) = (pz.add(l * LS), pa.add(l * LS), pb.add(l * LS));
                    for i in 0..4 {
                        let v = match j { 0 => w2(&iw[l], 2 * i), 1 => w2(&iw[l], 16 + 2 * i), _ => 0 };
                        if M & 1 != 0 { *z.add(4 + i) = v; } if M & 2 != 0 { *a.add(4 + i) = v; }
                    }
                    if M & 1 != 0 { *z.add(we) = az[l]; for i in we + 1..236 { *z.add(i) = 0; } }
                    if M & 2 != 0 { *a.add(we) = aa[l]; for i in we + 1..236 { *a.add(i) = 0; } }
                    if M & 4 != 0 { *b.add(we) = ab[l] | (!0u64 << se); for i in we + 1..236 { *b.add(i) = !0; } }
                    let hw: [u64; 4] = match j { 0 => std::array::from_fn(|i| w2(&iw[l], 8 + 2 * i)), 1 => [w2(&iw[l], 24), w2(&iw[l], 26), 0, 0], _ => [0; 4] };
                    let mut carry = 0u64;
                    for i in 0..4 {
                        let o = (hw[i] << 49) | carry; carry = hw[i] >> 15;
                        if M & 1 != 0 { *z.add(236 + i) = o; } if M & 2 != 0 { *a.add(236 + i) = o; } if M & 4 != 0 { *b.add(236 + i) = !0; }
                    }
                    if M & 1 != 0 { *z.add(240) = carry; for i in 241..W { *z.add(i) = 0; } }
                    if M & 2 != 0 { *a.add(240) = carry; for i in 241..W { *a.add(i) = 0; } }
                    if M & 4 != 0 { *b.add(240) = (1u64 << 49) - 1; for i in 241..W { *b.add(i) = 0; } }
                }
            }
        }
    }
    /// Eight consecutive triples (32 compressions) into the staging streams (each STAGE u64); only the streams in M are written.
    #[inline(always)]
    pub unsafe fn oct<const M: u8>(comps: &[Compression], sz: *mut u64, sa: *mut u64, sb: *mut u64) {
        unsafe {
            for c in 0..3 { oct_own::<LS3, M>(c, std::array::from_fn(|l| &comps[4 * l + c]), sz.add(c * W), sa.add(c * W), sb.add(c * W)); }
            oct_split::<LS3, M>(std::array::from_fn(|l| &comps[4 * l + 3]), std::array::from_fn(|j| [sz.add(j * W), sa.add(j * W), sb.add(j * W)]));
        }
    }
}
