//! Tight BLAKE3 block layout and witness generation (checkpoint 1). ORIGINAL code (not copied from Flock).
//!
//! PROTOTYPE, UNPROVED. The layout, the dropped input rows and the zero-column commitment are not covered by any proof.
//!
//! A block is one BLAKE3 compression with public `block_len = 64`, `flags = 11`. Committed bits per block:
//!   positions 0..10416      the 56 G x 6 adds x 31 carry bits (carry-aux of every 32-bit addition), G-major
//!   positions 10416..10432  16 zero bits (so the carry area is exactly 163 rows of 64 bits)
//!   positions 10432..11264  832 input bits: cv (256), m (512), counter (64), rows 163..175
//! = 11,264 bits = 176 rows = 88 packed GF(2^128) cells per block.
//!
//! Zero-check tables `a`, `b`, `c` are kept at Flock's 2^14-bit block stride (2048 bytes) so that the vendored Flock zero-check
//! can run on them with `useful_bits_per_block = 10432`; only the first 163 rows of each block are ever written, the rest of the
//! (calloc'ed) pages are never touched. `c` is the committed vector with the input rows zeroed (the "masked c table").
//! The committed vector `z` is compact (1,408 bytes per block).

use flock_core::field::F128;
use rayon::prelude::*;

pub const BLOCK_STRIDE_BYTES: usize = 2048; // 2^14 bits, Flock's k_log = 14
pub const CARRY_BITS: usize = 56 * 6 * 31; // 10,416
pub const LIVE_ROWS: usize = 163; // zero-check rows per block
pub const USEFUL_BITS: usize = LIVE_ROWS * 64; // 10,432
pub const INPUT_BITS: usize = 832;
pub const COMMITTED_BITS: usize = USEFUL_BITS + INPUT_BITS; // 11,264
pub const CELLS_PER_BLOCK: usize = COMMITTED_BITS / 128; // 88
pub const Z_BYTES_PER_BLOCK: usize = COMMITTED_BITS / 8; // 1,408
pub const LIVE_BYTES: usize = USEFUL_BITS / 8; // 1,304
pub const BLOCK_LEN: u32 = 64;
pub const FLAGS: u32 = 11;

pub const IV: [u32; 8] = [0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19];
pub const MSG_PERMUTATION: [usize; 16] = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8];
pub const G_LANES: [[usize; 4]; 8] = [[0, 4, 8, 12], [1, 5, 9, 13], [2, 6, 10, 14], [3, 7, 11, 15], [0, 5, 10, 15], [1, 6, 11, 12], [2, 7, 8, 13], [3, 4, 9, 14]];

/// One compression input: chaining value, message block, counter. (`block_len` and `flags` are public constants.)
#[derive(Clone, Copy, Debug)]
pub struct Block {
    pub cv: [u32; 8],
    pub m: [u32; 16],
    pub counter: u64,
}

/// Three-stream bit writer into the first `LIVE_BYTES` of the a, b, c rows of one block.
struct Rows<'a> {
    a: &'a mut [u64],
    b: &'a mut [u64],
    c: &'a mut [u64],
    pos: usize,
}
impl Rows<'_> {
    #[inline(always)]
    fn push(&mut self, aux: u32, a: u32, b: u32) {
        // 31 bits each, at the shared bit offset `pos`
        let w = self.pos >> 6;
        let s = (self.pos & 63) as u32;
        let m = 0x7fff_ffffu64;
        let (aux, a, b) = ((aux as u64) & m, (a as u64) & m, (b as u64) & m);
        self.a[w] |= a << s;
        self.b[w] |= b << s;
        self.c[w] |= aux << s;
        if s + 31 > 64 {
            let r = 64 - s;
            self.a[w + 1] |= a >> r;
            self.b[w + 1] |= b >> r;
            self.c[w + 1] |= aux >> r;
        }
        self.pos += 31;
    }
}

#[inline(always)]
fn add(r: &mut Rows, x: u32, y: u32) -> u32 {
    let s = x.wrapping_add(y);
    let cin = x ^ y ^ s; // carry into every bit position
    let a = x ^ cin; // L_j = x_j + cin_j
    let b = y ^ cin; // R_j = y_j + cin_j
    r.push(a & b, a, b); // carry-aux_j = L_j R_j, j = 0..30
    s
}

/// Build one block: writes the carry rows into `a`, `b`, `c` (each >= 163 u64 words, zeroed by the caller), the input bits into
/// `zin` (13 u64 words, zeroed by the caller). Returns the 16 output words of the compression (state after the final XORs, used by
/// tests and by callers that want the hash value; they are affine forms of the committed bits, not slots).
pub fn build_block(blk: &Block, a: &mut [u64], b: &mut [u64], c: &mut [u64], zin: &mut [u64]) -> [u32; 16] {
    debug_assert!(a.len() >= LIVE_ROWS && b.len() >= LIVE_ROWS && c.len() >= LIVE_ROWS && zin.len() >= 13);
    let mut r = Rows { a, b, c, pos: 0 };
    let cv = &blk.cv;
    let ctr = blk.counter;
    let mut s = [cv[0], cv[1], cv[2], cv[3], cv[4], cv[5], cv[6], cv[7], IV[0], IV[1], IV[2], IV[3], ctr as u32, (ctr >> 32) as u32, BLOCK_LEN, FLAGS];
    let mut msg = blk.m;
    for round in 0..7 {
        for g in 0..8 {
            let [ia, ib, ic, id] = G_LANES[g];
            let (mx, my) = (msg[2 * g], msg[2 * g + 1]);
            let (a0, b0, c0, d0) = (s[ia], s[ib], s[ic], s[id]);
            let t0 = add(&mut r, a0, b0);
            let a1 = add(&mut r, t0, mx);
            let d1 = (d0 ^ a1).rotate_right(16);
            let c1 = add(&mut r, c0, d1);
            let b1 = (b0 ^ c1).rotate_right(12);
            let t1 = add(&mut r, a1, b1);
            let a2 = add(&mut r, t1, my);
            let d2 = (d1 ^ a2).rotate_right(8);
            let c2 = add(&mut r, c1, d2);
            let b2 = (b1 ^ c2).rotate_right(7);
            s[ia] = a2;
            s[ib] = b2;
            s[ic] = c2;
            s[id] = d2;
        }
        if round < 6 {
            let mut p = [0u32; 16];
            for i in 0..16 {
                p[i] = msg[MSG_PERMUTATION[i]];
            }
            msg = p;
        }
    }
    debug_assert_eq!(r.pos, CARRY_BITS);
    // inputs: cv (256 bits), m (512), counter (64) at input-row bit offsets 0..832 of the input area (rows 163..175)
    let mut k = 0;
    for w in cv.iter().chain(blk.m.iter()).chain([&(ctr as u32), &((ctr >> 32) as u32)]) {
        let wi = k >> 1;
        let sh = (k & 1) * 32;
        zin[wi] |= (*w as u64) << sh;
        k += 1;
    }
    for i in 0..8 {
        s[i] ^= s[i + 8];
        s[i + 8] ^= cv[i];
    }
    s
}

/// The tight witness of `n_blocks` compressions.
pub struct TightWitness {
    pub n_blocks: usize,
    /// A table value (A z + kappa_A) per carry row, Flock block stride (128 cells = 2,048 B), only the first 163 rows of a block written.
    pub a: Vec<F128>,
    pub b: Vec<F128>,
    /// Masked c table: the carry bits (inputs zeroed). Same stride.
    pub c: Vec<F128>,
    /// Compact committed vector: per block 1,304 bytes of carry rows then 104 bytes of input bits (88 cells).
    pub z: Vec<F128>,
}

impl TightWitness {
    pub fn a_bytes(&self) -> &[u8] { bytes(&self.a) }
    pub fn b_bytes(&self) -> &[u8] { bytes(&self.b) }
    pub fn c_bytes(&self) -> &[u8] { bytes(&self.c) }
}

pub fn bytes(v: &[F128]) -> &[u8] {
    // SAFETY: F128 is repr(C) of two u64, no padding.
    unsafe { std::slice::from_raw_parts(v.as_ptr() as *const u8, std::mem::size_of_val(v)) }
}
pub fn words_of(v: &mut [F128]) -> &mut [u64] {
    assert!(cfg!(target_endian = "little"));
    // SAFETY: as above; u64 alignment <= F128 alignment.
    unsafe { std::slice::from_raw_parts_mut(v.as_mut_ptr() as *mut u64, v.len() * 2) }
}

fn zeroed(n_cells: usize) -> Vec<F128> {
    vec![F128::ZERO; n_cells] // calloc-backed: untouched pages stay unmapped
}

/// Generate the tight witness. Parallel over blocks with rayon (the pool size decides the thread count); `n_blocks` must be a power
/// of two >= 8.
pub fn generate(blocks: &[Block]) -> TightWitness {
    let n = blocks.len();
    assert!(n.is_power_of_two() && n >= 8);
    const STRIDE: usize = BLOCK_STRIDE_BYTES / 16;
    let mut a = zeroed(n * STRIDE);
    let mut b = zeroed(n * STRIDE);
    let mut c = zeroed(n * STRIDE);
    let mut z = zeroed(n * CELLS_PER_BLOCK);
    a.par_chunks_mut(STRIDE)
        .zip(b.par_chunks_mut(STRIDE))
        .zip(c.par_chunks_mut(STRIDE))
        .zip(z.par_chunks_mut(CELLS_PER_BLOCK))
        .zip(blocks.par_iter())
        .for_each(|((((ab, bb), cb), zb), blk)| {
            let mut zin = [0u64; 13];
            let (a64, b64, c64) = (words_of(ab), words_of(bb), words_of(cb));
            build_block(blk, a64, b64, c64, &mut zin);
            let zw = words_of(zb); // 176 words
            zw[..LIVE_ROWS].copy_from_slice(&c64[..LIVE_ROWS]);
            zw[LIVE_ROWS..LIVE_ROWS + 13].copy_from_slice(&zin);
        });
    TightWitness { n_blocks: n, a, b, c, z }
}

// ---------------------------------------------------------------------------------------------------------------------------------
// Lane-sliced (SIMD) witness generator. Four blocks per vector, one block per 32-bit lane: the whole compression runs in lanes
// and the three bit streams (a, b, c) are packed in lanes as well (the packing positions are identical for every block).
// `Lanes4` is the only target-specific layer: an aarch64 NEON implementation and a portable `[u32; 4]` implementation (used on
// every other target and as an oracle in tests). An AVX2 (8-lane) or AVX-512 (16-lane) implementation needs `LANES` and the `W`
// accumulator widened and nothing else: the generator below is written against the trait only. The scalar `build_block`
// above stays the reference.
// ---------------------------------------------------------------------------------------------------------------------------------

/// A vector of `LANES` independent 32-bit lanes (one BLAKE3 block per lane). The three bit streams are packed as 64-bit words in
/// lanes (31-bit pushes at identical bit positions for every block) and written out per lane.
pub trait Lanes4: Copy {
    const LANES: usize;
    /// `LANES` 64-bit accumulators (stream words under construction).
    type W: Copy;
    fn splat(x: u32) -> Self;
    /// Lane `l` of the result is `words[l]`.
    fn gather(words: [u32; 4]) -> Self;
    fn add(self, o: Self) -> Self;
    fn xor(self, o: Self) -> Self;
    fn and(self, o: Self) -> Self;
    fn rotr<const N: i32>(self) -> Self;
    fn w_zero() -> Self::W;
    /// `w |= (v & 0x7fffffff) << s` per lane, `s < 64`.
    fn w_or_shl(w: &mut Self::W, v: Self, s: u32);
    /// `(v & 0x7fffffff) >> r` per lane widened to 64 bits, `1 <= r <= 63`.
    fn w_from_shr(v: Self, r: u32) -> Self::W;
    /// Write lane `l` of `w` to `*dst[l]`.
    unsafe fn w_store(w: Self::W, dst: [*mut u64; 4]);
}

/// Portable implementation (also the test oracle for the NEON one).
#[derive(Clone, Copy)]
pub struct PortableLanes(pub [u32; 4]);
impl Lanes4 for PortableLanes {
    const LANES: usize = 4;
    type W = [u64; 4];
    #[inline(always)]
    fn splat(x: u32) -> Self { PortableLanes([x; 4]) }
    #[inline(always)]
    fn gather(w: [u32; 4]) -> Self { PortableLanes(w) }
    #[inline(always)]
    fn add(self, o: Self) -> Self { PortableLanes(std::array::from_fn(|i| self.0[i].wrapping_add(o.0[i]))) }
    #[inline(always)]
    fn xor(self, o: Self) -> Self { PortableLanes(std::array::from_fn(|i| self.0[i] ^ o.0[i])) }
    #[inline(always)]
    fn and(self, o: Self) -> Self { PortableLanes(std::array::from_fn(|i| self.0[i] & o.0[i])) }
    #[inline(always)]
    fn rotr<const N: i32>(self) -> Self { PortableLanes(std::array::from_fn(|i| self.0[i].rotate_right(N as u32))) }
    #[inline(always)]
    fn w_zero() -> [u64; 4] { [0; 4] }
    #[inline(always)]
    fn w_or_shl(w: &mut [u64; 4], v: Self, s: u32) {
        for i in 0..4 { w[i] |= ((v.0[i] & 0x7fff_ffff) as u64) << s; }
    }
    #[inline(always)]
    fn w_from_shr(v: Self, r: u32) -> [u64; 4] { std::array::from_fn(|i| ((v.0[i] & 0x7fff_ffff) as u64) >> r) }
    #[inline(always)]
    unsafe fn w_store(w: [u64; 4], dst: [*mut u64; 4]) { for i in 0..4 { unsafe { *dst[i] = w[i] }; } }
}

#[cfg(target_arch = "aarch64")]
pub use neon::NeonLanes;
#[cfg(target_arch = "aarch64")]
mod neon {
    use super::Lanes4;
    use core::arch::aarch64::*;
    #[derive(Clone, Copy)]
    pub struct NeonLanes(pub uint32x4_t);
    impl Lanes4 for NeonLanes {
        const LANES: usize = 4;
        type W = (uint64x2_t, uint64x2_t);
        #[inline(always)]
        fn splat(x: u32) -> Self { unsafe { NeonLanes(vdupq_n_u32(x)) } }
        #[inline(always)]
        fn gather(w: [u32; 4]) -> Self { unsafe { NeonLanes(vld1q_u32(w.as_ptr())) } }
        #[inline(always)]
        fn add(self, o: Self) -> Self { unsafe { NeonLanes(vaddq_u32(self.0, o.0)) } }
        #[inline(always)]
        fn xor(self, o: Self) -> Self { unsafe { NeonLanes(veorq_u32(self.0, o.0)) } }
        #[inline(always)]
        fn and(self, o: Self) -> Self { unsafe { NeonLanes(vandq_u32(self.0, o.0)) } }
        #[inline(always)]
        fn rotr<const N: i32>(self) -> Self {
            unsafe {
                NeonLanes(match N {
                    16 => vreinterpretq_u32_u16(vrev32q_u16(vreinterpretq_u16_u32(self.0))),
                    // (x >> N) | (x << (32 - N)) by shift-right then shift-left-and-insert
                    12 => vsliq_n_u32::<20>(vshrq_n_u32::<12>(self.0), self.0),
                    8 => vsliq_n_u32::<24>(vshrq_n_u32::<8>(self.0), self.0),
                    7 => vsliq_n_u32::<25>(vshrq_n_u32::<7>(self.0), self.0),
                    _ => unreachable!(),
                })
            }
        }
        #[inline(always)]
        fn w_zero() -> Self::W { unsafe { (vdupq_n_u64(0), vdupq_n_u64(0)) } }
        #[inline(always)]
        fn w_or_shl(w: &mut Self::W, v: Self, s: u32) {
            unsafe {
                let v = vandq_u32(v.0, vdupq_n_u32(0x7fff_ffff));
                let sh = vdupq_n_s64(s as i64);
                w.0 = vorrq_u64(w.0, vshlq_u64(vmovl_u32(vget_low_u32(v)), sh));
                w.1 = vorrq_u64(w.1, vshlq_u64(vmovl_high_u32(v), sh));
            }
        }
        #[inline(always)]
        fn w_from_shr(v: Self, r: u32) -> Self::W {
            unsafe {
                let v = vandq_u32(v.0, vdupq_n_u32(0x7fff_ffff));
                let sh = vdupq_n_s64(-(r as i64));
                (vshlq_u64(vmovl_u32(vget_low_u32(v)), sh), vshlq_u64(vmovl_high_u32(v), sh))
            }
        }
        #[inline(always)]
        unsafe fn w_store(w: Self::W, dst: [*mut u64; 4]) {
            unsafe {
                vst1q_lane_u64::<0>(dst[0], w.0);
                vst1q_lane_u64::<1>(dst[1], w.0);
                vst1q_lane_u64::<0>(dst[2], w.1);
                vst1q_lane_u64::<1>(dst[3], w.1);
            }
        }
    }
}

/// One bit stream being packed (31 bits per push) for `LANES` blocks.
struct Packer<V: Lanes4> {
    cur: V::W,
    pos: usize,
    word: usize,
}
impl<V: Lanes4> Packer<V> {
    #[inline(always)]
    fn new() -> Self { Packer { cur: V::w_zero(), pos: 0, word: 0 } }
    /// Push the low 31 bits of `v`; completed words are written to `dst[l].add(word)` (and `dst2` when given).
    #[inline(always)]
    unsafe fn push(&mut self, v: V, dst: [*mut u64; 4], dst2: Option<[*mut u64; 4]>) {
        let s = (self.pos & 63) as u32;
        V::w_or_shl(&mut self.cur, v, s);
        if s + 31 >= 64 {
            let w = self.word;
            unsafe {
                V::w_store(self.cur, std::array::from_fn(|l| dst[l].add(w)));
                if let Some(d2) = dst2 { V::w_store(self.cur, std::array::from_fn(|l| d2[l].add(w))); }
            }
            self.cur = if s + 31 == 64 { V::w_zero() } else { V::w_from_shr(v, 64 - s) };
            self.word += 1;
        }
        self.pos += 31;
    }
    #[inline(always)]
    unsafe fn finish(&mut self, dst: [*mut u64; 4], dst2: Option<[*mut u64; 4]>) {
        if self.pos & 63 != 0 {
            let w = self.word;
            unsafe {
                V::w_store(self.cur, std::array::from_fn(|l| dst[l].add(w)));
                if let Some(d2) = dst2 { V::w_store(self.cur, std::array::from_fn(|l| d2[l].add(w))); }
            }
        }
    }
}

struct LaneStreams<V: Lanes4> {
    a: Packer<V>,
    b: Packer<V>,
    c: Packer<V>,
    pa: [*mut u64; 4],
    pb: [*mut u64; 4],
    pc: [*mut u64; 4],
    pz: [*mut u64; 4],
}
impl<V: Lanes4> LaneStreams<V> {
    #[inline(always)]
    fn add(&mut self, x: V, y: V) -> V {
        let s = x.add(y);
        let cin = x.xor(y).xor(s);
        let a = x.xor(cin);
        let b = y.xor(cin);
        let c = a.and(b);
        unsafe {
            self.a.push(a, self.pa, None);
            self.b.push(b, self.pb, None);
            self.c.push(c, self.pc, Some(self.pz));
        }
        s
    }
}

/// Generate 4 blocks lane-sliced. The pointers are the first word of each block's a/b/c row area (`>= 163` words) and of its
/// compact committed vector `z` (`>= 176` words). Every live word is assigned (not OR-ed), so reused buffers need no clearing
/// as long as the dead part was zero to begin with.
///
/// # Safety
/// The pointers must be valid for the writes described and not alias.
pub unsafe fn build_blocks_lanes<V: Lanes4>(blks: &[Block; 4], pa: [*mut u64; 4], pb: [*mut u64; 4], pc: [*mut u64; 4], pz: [*mut u64; 4]) {
    let g = |f: &dyn Fn(&Block) -> u32| V::gather([f(&blks[0]), f(&blks[1]), f(&blks[2]), f(&blks[3])]);
    let mut st = LaneStreams::<V> { a: Packer::new(), b: Packer::new(), c: Packer::new(), pa, pb, pc, pz };
    let cv: [V; 8] = std::array::from_fn(|i| g(&|b| b.cv[i]));
    let mut msg: [V; 16] = std::array::from_fn(|i| g(&|b| b.m[i]));
    let mut s: [V; 16] = [
        cv[0], cv[1], cv[2], cv[3], cv[4], cv[5], cv[6], cv[7], V::splat(IV[0]), V::splat(IV[1]), V::splat(IV[2]), V::splat(IV[3]),
        g(&|b| b.counter as u32), g(&|b| (b.counter >> 32) as u32), V::splat(BLOCK_LEN), V::splat(FLAGS),
    ];
    for round in 0..7 {
        for gi in 0..8 {
            let [ia, ib, ic, id] = G_LANES[gi];
            let (mx, my) = (msg[2 * gi], msg[2 * gi + 1]);
            let (a0, b0, c0, d0) = (s[ia], s[ib], s[ic], s[id]);
            let t0 = st.add(a0, b0);
            let a1 = st.add(t0, mx);
            let d1 = d0.xor(a1).rotr::<16>();
            let c1 = st.add(c0, d1);
            let b1 = b0.xor(c1).rotr::<12>();
            let t1 = st.add(a1, b1);
            let a2 = st.add(t1, my);
            let d2 = d1.xor(a2).rotr::<8>();
            let c2 = st.add(c1, d2);
            let b2 = b1.xor(c2).rotr::<7>();
            s[ia] = a2;
            s[ib] = b2;
            s[ic] = c2;
            s[id] = d2;
        }
        if round < 6 {
            let p: [V; 16] = std::array::from_fn(|i| msg[MSG_PERMUTATION[i]]);
            msg = p;
        }
    }
    unsafe {
        st.a.finish(pa, None);
        st.b.finish(pb, None);
        st.c.finish(pc, Some(pz));
        debug_assert_eq!(st.a.pos, CARRY_BITS);
        // 16 pad bits of the last row are already zero in the (partial) last word; inputs: 13 words per block into z[163..176]
        for l in 0..4 {
            let blk = &blks[l];
            let z = pz[l].add(LIVE_ROWS);
            let ctr = blk.counter;
            let mut k = 0;
            for w in blk.cv.iter().chain(blk.m.iter()).chain([&(ctr as u32), &((ctr >> 32) as u32)]) {
                if k & 1 == 0 { *z.add(k >> 1) = *w as u64 } else { *z.add(k >> 1) |= (*w as u64) << 32 }
                k += 1;
            }
        }
    }
}

/// Allocate an empty witness (zeroed; the dead part is never written afterwards).
pub fn alloc_witness(n: usize) -> TightWitness {
    assert!(n.is_power_of_two() && n >= 8);
    const STRIDE: usize = BLOCK_STRIDE_BYTES / 16;
    TightWitness { n_blocks: n, a: zeroed(n * STRIDE), b: zeroed(n * STRIDE), c: zeroed(n * STRIDE), z: zeroed(n * CELLS_PER_BLOCK) }
}

/// Lane-sliced generation into an existing witness (reuse the buffers across calls to keep their pages mapped).
pub fn generate_lanes_into<V: Lanes4>(w: &mut TightWitness, blocks: &[Block]) {
    let n = blocks.len();
    assert_eq!(w.n_blocks, n);
    assert!(n % 4 == 0);
    const STRIDE: usize = BLOCK_STRIDE_BYTES / 16; // F128 cells per block stride
    const WS: usize = STRIDE * 2; // u64 words per block stride
    const ZW: usize = CELLS_PER_BLOCK * 2;
    let TightWitness { a, b, c, z, .. } = w;
    let (aw, bw, cw, zw) = (words_of(a), words_of(b), words_of(c), words_of(z));
    aw.par_chunks_mut(4 * WS)
        .zip(bw.par_chunks_mut(4 * WS))
        .zip(cw.par_chunks_mut(4 * WS))
        .zip(zw.par_chunks_mut(4 * ZW))
        .zip(blocks.par_chunks(4))
        .for_each(|((((ac, bc), cc), zc), bl)| {
            let bl: &[Block; 4] = bl.try_into().unwrap();
            let (pa, pb, pc, pz) = (ac.as_mut_ptr(), bc.as_mut_ptr(), cc.as_mut_ptr(), zc.as_mut_ptr());
            // SAFETY: the four blocks of this chunk own disjoint strides; each stride is >= 163 (a, b, c) / 176 (z) words.
            unsafe {
                build_blocks_lanes::<V>(
                    bl,
                    std::array::from_fn(|l| pa.add(l * WS)),
                    std::array::from_fn(|l| pb.add(l * WS)),
                    std::array::from_fn(|l| pc.add(l * WS)),
                    std::array::from_fn(|l| pz.add(l * ZW)),
                );
            }
        });
}

/// The best lane-sliced generator of this target (NEON on aarch64, the portable lanes elsewhere).
#[cfg(target_arch = "aarch64")]
pub type BestLanes = NeonLanes;
#[cfg(not(target_arch = "aarch64"))]
pub type BestLanes = PortableLanes;

pub fn generate_simd_into(w: &mut TightWitness, blocks: &[Block]) { generate_lanes_into::<BestLanes>(w, blocks) }
pub fn generate_simd(blocks: &[Block]) -> TightWitness {
    let mut w = alloc_witness(blocks.len());
    generate_simd_into(&mut w, blocks);
    w
}

// ---------------------------------------------------------------------------------------------------------------------------------
// Lincheck stripe layout (lever 1, item 2): stripe `s` holds, for every committed bit position `i` of the compact vector z
// (kb = 11,264 bits per block), one byte whose bit `r` is bit `i` of block `8 s + r`; stripe = kb bytes, stripes contiguous.
// Same layout as `open_lincheck::pack_stripes` (the reference) and the Apple lincheck z-fold.
// ---------------------------------------------------------------------------------------------------------------------------------

pub const STRIPE_BYTES: usize = COMMITTED_BITS; // kb bytes per stripe of 8 blocks

/// 8x8 byte transpose of eight u64 rows (row `b`, byte `k` -> row `k`, byte `b`), SWAR delta swaps; written on `[u64; 8]` so
/// LLVM vectorises it (NEON, AVX2, AVX-512) without target-specific code.
#[inline(always)]
fn transpose_bytes_8x8(x: [u64; 8]) -> [u64; 8] {
    #[inline(always)]
    fn swap(a: u64, b: u64, sh: u32, m: u64) -> (u64, u64) {
        // exchange the bit groups selected by `m` in `a >> sh` with those of `b` (rows a < b)
        let t = ((a >> sh) ^ b) & m;
        (a ^ (t << sh), b ^ t)
    }
    let mut x = x;
    for i in [0usize, 2, 4, 6] { let (a, b) = swap(x[i], x[i + 1], 8, 0x00FF_00FF_00FF_00FF); x[i] = a; x[i + 1] = b; }
    for i in [0usize, 1, 4, 5] { let (a, b) = swap(x[i], x[i + 2], 16, 0x0000_FFFF_0000_FFFF); x[i] = a; x[i + 2] = b; }
    for i in [0usize, 1, 2, 3] { let (a, b) = swap(x[i], x[i + 4], 32, 0x0000_0000_FFFF_FFFF); x[i] = a; x[i + 4] = b; }
    x
}

/// 8x8 bit transpose inside a u64 (byte `b` bit `j` -> byte `j` bit `b`).
#[inline(always)]
fn transpose_bits_8x8(mut x: u64) -> u64 {
    let t = (x ^ (x >> 7)) & 0x00AA_00AA_00AA_00AA; x ^= t ^ (t << 7);
    let t = (x ^ (x >> 14)) & 0x0000_CCCC_0000_CCCC; x ^= t ^ (t << 14);
    let t = (x ^ (x >> 28)) & 0x0000_0000_F0F0_F0F0; x ^= t ^ (t << 28);
    x
}

/// NEON version of [`pack_stripe_z_portable`]: two words (two 8x64 bit transposes) per vector.
#[cfg(target_arch = "aarch64")]
pub fn pack_stripe_z(zw: &[u64], out: &mut [u8]) {
    use core::arch::aarch64::*;
    const ZW: usize = CELLS_PER_BLOCK * 2;
    assert!(zw.len() >= 8 * ZW && out.len() >= STRIPE_BYTES);
    // SAFETY: indices stay inside zw (b*176 + w + 1 < 8*176) and out (w*64 + 64 <= 11264).
    unsafe {
        macro_rules! swap { ($a:expr, $b:expr, $sh:literal, $m:expr) => {{
            let t = vandq_u64(veorq_u64(vshrq_n_u64::<$sh>($a), $b), $m);
            ($a, $b) = (veorq_u64($a, vshlq_n_u64::<$sh>(t)), veorq_u64($b, t));
        }}; }
        let (m8, m16, m32) = (vdupq_n_u64(0x00FF_00FF_00FF_00FF), vdupq_n_u64(0x0000_FFFF_0000_FFFF), vdupq_n_u64(0x0000_0000_FFFF_FFFF));
        let (b1, b2, b4) = (vdupq_n_u64(0x00AA_00AA_00AA_00AA), vdupq_n_u64(0x0000_CCCC_0000_CCCC), vdupq_n_u64(0x0000_0000_F0F0_F0F0));
        let mut w = 0;
        while w < ZW {
            let mut x: [uint64x2_t; 8] = core::array::from_fn(|b| vld1q_u64(zw.as_ptr().add(b * ZW + w)));
            for i in [0usize, 2, 4, 6] { let (mut a, mut b) = (x[i], x[i + 1]); swap!(a, b, 8, m8); x[i] = a; x[i + 1] = b; }
            for i in [0usize, 1, 4, 5] { let (mut a, mut b) = (x[i], x[i + 2]); swap!(a, b, 16, m16); x[i] = a; x[i + 2] = b; }
            for i in [0usize, 1, 2, 3] { let (mut a, mut b) = (x[i], x[i + 4]); swap!(a, b, 32, m32); x[i] = a; x[i + 4] = b; }
            for k in 0..8 {
                let mut v = x[k];
                let t = vandq_u64(veorq_u64(v, vshrq_n_u64::<7>(v)), b1); v = veorq_u64(v, veorq_u64(t, vshlq_n_u64::<7>(t)));
                let t = vandq_u64(veorq_u64(v, vshrq_n_u64::<14>(v)), b2); v = veorq_u64(v, veorq_u64(t, vshlq_n_u64::<14>(t)));
                let t = vandq_u64(veorq_u64(v, vshrq_n_u64::<28>(v)), b4); v = veorq_u64(v, veorq_u64(t, vshlq_n_u64::<28>(t)));
                vst1q_lane_u64::<0>(out.as_mut_ptr().add(w * 64 + 8 * k) as *mut u64, v);
                vst1q_lane_u64::<1>(out.as_mut_ptr().add((w + 1) * 64 + 8 * k) as *mut u64, v);
            }
            w += 2;
        }
    }
}

/// Pack 8 consecutive blocks' compact z (`8 * 176` words, block-major) into one stripe (`STRIPE_BYTES` bytes).
#[cfg(not(target_arch = "aarch64"))]
pub fn pack_stripe_z(zw: &[u64], out: &mut [u8]) { pack_stripe_z_portable(zw, out) }

/// Portable stripe packer (also the oracle for the NEON one).
pub fn pack_stripe_z_portable(zw: &[u64], out: &mut [u8]) {
    const ZW: usize = CELLS_PER_BLOCK * 2; // 176 words per block
    debug_assert!(zw.len() >= 8 * ZW && out.len() >= STRIPE_BYTES);
    for w in 0..ZW {
        let rows: [u64; 8] = std::array::from_fn(|b| zw[b * ZW + w]);
        let y = transpose_bytes_8x8(rows);
        // y[k] byte b = byte k of block b's word -> bit-transpose gives byte j = bit (8k+j) of the 8 blocks
        let mut o = [0u8; 64];
        for k in 0..8 { o[8 * k..8 * k + 8].copy_from_slice(&transpose_bits_8x8(y[k]).to_le_bytes()); }
        out[w * 64..w * 64 + 64].copy_from_slice(&o);
    }
}

/// Lane-sliced generation that also emits the stripe layout, 8 blocks at a time while their z is cache-hot.
pub fn generate_simd_stripes_into(w: &mut TightWitness, stripes: &mut [u8], blocks: &[Block]) {
    let n = blocks.len();
    assert_eq!(w.n_blocks, n);
    assert!(n % 8 == 0 && stripes.len() == n / 8 * STRIPE_BYTES);
    const STRIDE: usize = BLOCK_STRIDE_BYTES / 16;
    const WS: usize = STRIDE * 2;
    const ZW: usize = CELLS_PER_BLOCK * 2;
    let TightWitness { a, b, c, z, .. } = w;
    let (aw, bw, cw, zw) = (words_of(a), words_of(b), words_of(c), words_of(z));
    aw.par_chunks_mut(8 * WS)
        .zip(bw.par_chunks_mut(8 * WS))
        .zip(cw.par_chunks_mut(8 * WS))
        .zip(zw.par_chunks_mut(8 * ZW))
        .zip(stripes.par_chunks_mut(STRIPE_BYTES))
        .zip(blocks.par_chunks(8))
        .for_each(|(((((ac, bc), cc), zc), sc), bl)| {
            for h in 0..2 {
                let bl4: &[Block; 4] = (&bl[4 * h..4 * h + 4]).try_into().unwrap();
                let (pa, pb, pc, pz) = (ac.as_mut_ptr(), bc.as_mut_ptr(), cc.as_mut_ptr(), zc.as_mut_ptr());
                // SAFETY: disjoint strides inside this chunk, each large enough (see generate_lanes_into).
                unsafe {
                    build_blocks_lanes::<BestLanes>(
                        bl4,
                        std::array::from_fn(|l| pa.add((4 * h + l) * WS)),
                        std::array::from_fn(|l| pb.add((4 * h + l) * WS)),
                        std::array::from_fn(|l| pc.add((4 * h + l) * WS)),
                        std::array::from_fn(|l| pz.add((4 * h + l) * ZW)),
                    );
                }
            }
            pack_stripe_z(zc, sc);
        });
}

/// Deterministic pseudo-random blocks for tests and benchmarks.
pub fn test_blocks(seed: u64, n: usize) -> Vec<Block> {
    let mut x = seed;
    let mut next = || {
        x = x.wrapping_add(0x9E3779B97F4A7C15);
        let mut z = x;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58476D1CE4E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D049BB133111EB);
        (z ^ (z >> 31)) as u32
    };
    (0..n)
        .map(|_| Block { cv: std::array::from_fn(|_| next()), m: std::array::from_fn(|_| next()), counter: ((next() as u64) << 32) | next() as u64 })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Plain reference compression (state after the 7 rounds and the final XORs).
    fn reference(blk: &Block) -> [u32; 16] {
        fn g(s: &mut [u32; 16], a: usize, b: usize, c: usize, d: usize, mx: u32, my: u32) {
            s[a] = s[a].wrapping_add(s[b]).wrapping_add(mx);
            s[d] = (s[d] ^ s[a]).rotate_right(16);
            s[c] = s[c].wrapping_add(s[d]);
            s[b] = (s[b] ^ s[c]).rotate_right(12);
            s[a] = s[a].wrapping_add(s[b]).wrapping_add(my);
            s[d] = (s[d] ^ s[a]).rotate_right(8);
            s[c] = s[c].wrapping_add(s[d]);
            s[b] = (s[b] ^ s[c]).rotate_right(7);
        }
        let ctr = blk.counter;
        let mut s = [blk.cv[0], blk.cv[1], blk.cv[2], blk.cv[3], blk.cv[4], blk.cv[5], blk.cv[6], blk.cv[7], IV[0], IV[1], IV[2], IV[3], ctr as u32, (ctr >> 32) as u32, BLOCK_LEN, FLAGS];
        let mut m = blk.m;
        for r in 0..7 {
            for (gi, l) in G_LANES.iter().enumerate() {
                g(&mut s, l[0], l[1], l[2], l[3], m[2 * gi], m[2 * gi + 1]);
            }
            if r < 6 {
                let mut p = [0u32; 16];
                for i in 0..16 {
                    p[i] = m[MSG_PERMUTATION[i]];
                }
                m = p;
            }
        }
        for i in 0..8 {
            s[i] ^= s[i + 8];
            s[i + 8] ^= blk.cv[i];
        }
        s
    }

    #[test]
    fn matches_reference_compression_and_row_identity() {
        for blk in test_blocks(1, 16) {
            let (mut a, mut b, mut c, mut zin) = (vec![0u64; 256], vec![0u64; 256], vec![0u64; 256], [0u64; 13]);
            let out = build_block(&blk, &mut a, &mut b, &mut c, &mut zin);
            assert_eq!(out, reference(&blk));
            for w in 0..LIVE_ROWS {
                assert_eq!(a[w] & b[w], c[w], "row identity a*b = c at row {w}");
            }
            for w in LIVE_ROWS..256 {
                assert_eq!((a[w], b[w], c[w]), (0, 0, 0));
            }
            // the 16 pad bits of the last carry row are zero
            assert_eq!(c[162] >> 48, 0);
        }
    }

    #[test]
    fn layout_sizes() {
        assert_eq!(CELLS_PER_BLOCK, 88);
        assert_eq!(LIVE_BYTES + 104, Z_BYTES_PER_BLOCK);
        let w = generate(&test_blocks(2, 8));
        assert_eq!(w.z.len(), 8 * CELLS_PER_BLOCK);
        assert_eq!(w.a.len() * 16, 8 * BLOCK_STRIDE_BYTES);
    }

    #[test]
    fn lane_generators_equal_scalar() {
        for (seed, n) in [(11u64, 8usize), (12, 16), (13, 64)] {
            let blocks = test_blocks(seed, n);
            let r = generate(&blocks);
            let mut wp = alloc_witness(n);
            generate_lanes_into::<PortableLanes>(&mut wp, &blocks);
            let mut ws = alloc_witness(n);
            generate_simd_into(&mut ws, &blocks);
            // regenerate into the (now dirty) buffers: assignment must overwrite, dead part stays zero
            generate_simd_into(&mut ws, &blocks);
            for (name, x) in [("portable", &wp), ("best", &ws)] {
                assert_eq!(bytes(&x.a), bytes(&r.a), "{name} a");
                assert_eq!(bytes(&x.b), bytes(&r.b), "{name} b");
                assert_eq!(bytes(&x.c), bytes(&r.c), "{name} c");
                assert_eq!(bytes(&x.z), bytes(&r.z), "{name} z");
            }
        }
    }

    #[test]
    fn stripe_layout_matches_definition() {
        let n = 16;
        let blocks = test_blocks(33, n);
        let mut w = alloc_witness(n);
        let mut st = vec![0u8; n / 8 * STRIPE_BYTES];
        generate_simd_stripes_into(&mut w, &mut st, &blocks);
        let r = generate(&blocks);
        assert_eq!(bytes(&w.z), bytes(&r.z));
        let zb = bytes(&r.z);
        let mut st2 = vec![0u8; n / 8 * STRIPE_BYTES];
        for s in 0..n / 8 {
            let zw: Vec<u64> = zb[s * 8 * Z_BYTES_PER_BLOCK..(s + 1) * 8 * Z_BYTES_PER_BLOCK].chunks(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect();
            pack_stripe_z_portable(&zw, &mut st2[s * STRIPE_BYTES..(s + 1) * STRIPE_BYTES]);
        }
        assert_eq!(st, st2, "NEON/best equals portable");
        for s in 0..n / 8 {
            for i in (0..COMMITTED_BITS).step_by(7).chain([COMMITTED_BITS - 1]) {
                let mut want = 0u8;
                for rr in 0..8 {
                    let blk = 8 * s + rr;
                    want |= ((zb[blk * Z_BYTES_PER_BLOCK + i / 8] >> (i % 8)) & 1) << rr;
                }
                assert_eq!(st[s * STRIPE_BYTES + i], want, "stripe {s} bit {i}");
            }
        }
    }
}
