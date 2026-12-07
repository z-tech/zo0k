// ntt_domain: subfield-twiddle (Cantor-basis) additive-NTT domain for the level-0 encoding, GFNI "plane-pair" kernels.
// Modes: check | micro | screen [reps]
//
// Domain: beta_0..beta_20 = Cantor basis (beta_0 = 1, beta_i^2 + beta_i = beta_{i-1}) in Flock's GHASH F128; then
// twiddle(l, b) = sum_j bit_j(b) beta_{j+1} (cantor.py), so layers 1..7 have GF(2^8) twiddles, 8..15 GF(2^16), 16..20 GF(2^32).
// Cells are held in tower coordinates (basis E[8k + i] = beta_i * beta_8^k0 beta_16^k1 beta_32^k2 beta_64^k3) where multiplying
// by a GF(2^32) element is block diagonal (4x4 blocks of 8x8 bit matrices, the same in all four 32-bit groups).
// Planar row layout: a row of 32 cells = 512 bytes = 16 planes x 32 bytes (plane p = tower byte p of the 32 cells);
// zmm j of the row = planes (2j, 2j+1). gf2p8affineqb takes one matrix per qword, so both planes of a zmm get their own matrix.
#![allow(clippy::needless_range_loop, clippy::too_many_arguments)]
use flock_core::field::F128;
use flock_core::ntt::AdditiveNttF128 as Ntt;
use rayon::prelude::*;
use std::arch::x86_64::*;
use std::time::Instant;

include!("/work/zx6-ntt/src/ntt_domain/cantor_consts.rs");
#[path = "/work/zx6-ntt/src/zc.rs"]
#[allow(dead_code, unused_imports, unused_variables, unused_mut)]
mod zc_mod;
use zc_mod::zc;

type V = __m512i;
const LANES: usize = 32;
const ROWB: usize = 512; // bytes per planar row
const LOG_D: usize = 21;
const B0: usize = 3 << 18;
const TAIL: usize = 326;

// ---------------------------------------------------------------------------------------------------------------------------
// scalar helpers
// ---------------------------------------------------------------------------------------------------------------------------
fn to_tower(v: F128) -> u128 {
    let mut c = 0u128;
    for a in 0..128 {
        let r = TOWER_L_ROWS[a];
        if ((v.lo & r.lo).count_ones() + (v.hi & r.hi).count_ones()) & 1 == 1 { c |= 1u128 << a; }
    }
    c
}
fn from_tower(c: u128) -> F128 {
    let mut v = F128::ZERO;
    let mut x = c;
    while x != 0 { let a = x.trailing_zeros() as usize; v += TOWER_E[a]; x &= x - 1; }
    v
}
fn u128_of(v: F128) -> u128 { (v.lo as u128) | ((v.hi as u128) << 64) }
fn f_of(x: u128) -> F128 { F128::new(x as u64, (x >> 64) as u64) }
/// planar row (512 bytes) from 32 GHASH cells
fn planar_of(row: &[F128]) -> [u8; ROWB] {
    let mut o = [0u8; ROWB];
    for c in 0..LANES { let t = to_tower(row[c]); for p in 0..16 { o[p * 32 + c] = (t >> (8 * p)) as u8; } }
    o
}
fn cells_of(pl: &[u8]) -> [F128; LANES] {
    let mut o = [F128::ZERO; LANES];
    for c in 0..LANES { let mut t = 0u128; for p in 0..16 { t |= (pl[p * 32 + c] as u128) << (8 * p); } o[c] = from_tower(t); }
    o
}
fn twid(b: usize) -> F128 { let mut t = F128::ZERO; for j in 0..21 { if (b >> j) & 1 == 1 { t += BETA[j + 1]; } } t }

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; self.0 }
    fn f(&mut self) -> F128 { F128::new(self.next(), self.next()) }
    fn sub(&mut self, bits: usize) -> F128 { let mut t = F128::ZERO; for j in 0..bits { if self.next() & 1 == 1 { t += BETA[j]; } } t }
}

// ---------------------------------------------------------------------------------------------------------------------------
// GFNI matrices
// ---------------------------------------------------------------------------------------------------------------------------
/// gf2p8affineqb matrix qword of an 8x8 block given its 8 input columns (column i = image byte of input bit i).
fn qword(cols: [u8; 8]) -> u64 {
    let mut m = 0u64;
    for i in 0..8 { for r in 0..8 { if (cols[i] >> r) & 1 == 1 { m |= 1u64 << ((7 - r) * 8 + i); } } }
    m
}
/// Eight zmm matrices of a butterfly twiddle t in GF(2^32) (also fine for GF(2^16), GF(2^8)):
/// M0=[A00|A11] M1=[A01|A10] M2=[A02|A13] M3=[A03|A12] M4=[A20|A31] M5=[A21|A30] M6=[A22|A33] M7=[A23|A32]
/// (A_rs = block from tower byte s to tower byte r of v -> t v; each half = 4 equal qwords).
#[repr(C, align(64))]
#[derive(Clone, Copy)]
struct Mats([[u64; 8]; 8]);
impl Mats {
    const ZERO: Mats = Mats([[0; 8]; 8]);
    fn of(t: F128) -> Mats {
        let mut cols = [0u128; 32];
        for a in 0..32 { cols[a] = to_tower(t * TOWER_E[a]); }
        let blk = |r: usize, s: usize| -> u64 {
            let mut c = [0u8; 8];
            for i in 0..8 { c[i] = (cols[8 * s + i] >> (8 * r)) as u8; }
            qword(c)
        };
        let pairs = [[(0, 0), (1, 1)], [(0, 1), (1, 0)], [(0, 2), (1, 3)], [(0, 3), (1, 2)], [(2, 0), (3, 1)], [(2, 1), (3, 0)], [(2, 2), (3, 3)], [(2, 3), (3, 2)]];
        let mut m = Mats::ZERO;
        for k in 0..8 {
            let (a, b) = (blk(pairs[k][0].0, pairs[k][0].1), blk(pairs[k][1].0, pairs[k][1].1));
            for q in 0..4 { m.0[k][q] = a; m.0[k][4 + q] = b; }
        }
        // sanity: only for t in GF(2^32) is the map 4-byte block diagonal; check the off-diagonal groups vanish
        m
    }
    fn xor(&self, o: &Mats) -> Mats { let mut r = *self; for k in 0..8 { for q in 0..8 { r.0[k][q] ^= o.0[k][q]; } } r }
    #[inline(always)]
    fn p(&self) -> *const V { self.0.as_ptr() as *const V }
}
/// Matrices of twiddle(l, b) = sum_j bit_j(b) beta_{j+1} from two 1024-entry tables (b < 2^20).
struct TwTab { lo: Vec<Mats>, hi: Vec<Mats> }
impl TwTab {
    fn new() -> Self {
        let base: Vec<Mats> = (0..20).map(|j| Mats::of(BETA[j + 1])).collect();
        let build = |off: usize| -> Vec<Mats> {
            let mut v = vec![Mats::ZERO; 1024];
            for b in 1..1024usize { let j = b.trailing_zeros() as usize; v[b] = v[b & (b - 1)].xor(&base[off + j]); }
            v
        };
        TwTab { lo: build(0), hi: build(10) }
    }
    #[inline(always)]
    fn get(&self, b: usize, out: &mut Mats) {
        unsafe {
            let (x, y, o) = (self.lo[b & 1023].p(), self.hi[b >> 10].p(), out.0.as_mut_ptr() as *mut V);
            for k in 0..8 { _mm512_store_si512(o.add(k).cast(), _mm512_xor_si512(_mm512_load_si512(x.add(k).cast()), _mm512_load_si512(y.add(k).cast()))); }
        }
    }
    /// the 15 matrix sets of a fused four-layer step at (layer l, absolute block abs)
    fn tw15(&self, abs: usize, out: &mut [Mats; 15]) {
        self.get(abs, &mut out[0]);
        for s in 0..2 { self.get(2 * abs + s, &mut out[1 + s]); }
        for s in 0..4 { self.get(4 * abs + s, &mut out[3 + s]); }
        for s in 0..8 { self.get(8 * abs + s, &mut out[7 + s]); }
    }
}

// ---------------------------------------------------------------------------------------------------------------------------
// kernels
// ---------------------------------------------------------------------------------------------------------------------------
#[inline(always)] unsafe fn ld(p: *const u8) -> V { unsafe { _mm512_load_si512(p.cast()) } }
#[inline(always)] unsafe fn st(p: *mut u8, v: V) { unsafe { _mm512_store_si512(p.cast(), v) } }
#[inline(always)] unsafe fn stnt(p: *mut u8, v: V) { unsafe { _mm512_stream_si512(p.cast(), v) } }
#[inline(always)] unsafe fn aff(x: V, m: *const V) -> V { unsafe { _mm512_gf2p8affine_epi64_epi8::<0>(x, _mm512_load_si512(m.cast())) } }
#[inline(always)] unsafe fn sw(x: V) -> V { unsafe { _mm512_shuffle_i64x2::<0x4E>(x, x) } }
#[inline(always)] unsafe fn x3(a: V, b: V, c: V) -> V { unsafe { _mm512_ternarylogic_epi64::<0x96>(a, b, c) } }
#[inline(always)] unsafe fn xr(a: V, b: V) -> V { unsafe { _mm512_xor_si512(a, b) } }

/// u += t v; v += u on one zmm (class 8: one matrix; class 16: plane pair).
#[inline(always)]
unsafe fn bf1<const C: u8>(u: &mut V, v: &mut V, m: *const V) {
    unsafe {
        if C == 8 { *u = xr(*u, aff(*v, m)); } else { *u = x3(*u, aff(*v, m), aff(sw(*v), m.add(1))); }
        *v = xr(*v, *u);
    }
}
/// class 32 on a quad (two zmm per row)
#[inline(always)]
unsafe fn bf2(u0: &mut V, u1: &mut V, v0: &mut V, v1: &mut V, m: *const V) {
    unsafe {
        let (s0, s1) = (sw(*v0), sw(*v1));
        *u0 = x3(x3(*u0, aff(*v0, m), aff(s0, m.add(1))), aff(*v1, m.add(2)), aff(s1, m.add(3)));
        *u1 = x3(x3(*u1, aff(*v0, m.add(4)), aff(s0, m.add(5))), aff(*v1, m.add(6)), aff(s1, m.add(7)));
        *v0 = xr(*v0, *u0);
        *v1 = xr(*v1, *u1);
    }
}
#[inline(always)]
unsafe fn bfw<const C: u8, const W: usize>(d: &mut [[V; W]; 16], i: usize, j: usize, m: *const V) {
    unsafe {
        if C == 0 { for w in 0..W { d[j][w] = xr(d[j][w], d[i][w]); } return; }
        if C == 32 {
            let (mut a0, mut a1, mut b0, mut b1) = (d[i][0], d[i][1], d[j][0], d[j][1]);
            bf2(&mut a0, &mut a1, &mut b0, &mut b1, m);
            d[i][0] = a0; d[i][1] = a1; d[j][0] = b0; d[j][1] = b1;
        } else {
            for w in 0..W { let (mut a, mut b) = (d[i][w], d[j][w]); bf1::<C>(&mut a, &mut b, m); d[i][w] = a; d[j][w] = b; }
        }
    }
}

/// Planar row-pair butterfly over `n` rows: top rows at `top`, bottom rows at `bot`.
#[inline(never)]
unsafe fn rows_bfly<const C: u8>(top: *mut u8, bot: *mut u8, n: usize, m: &Mats) {
    unsafe {
        let mp = m.p();
        for r in 0..n {
            let (t, b) = (top.add(r * ROWB), bot.add(r * ROWB));
            if C == 32 {
                for q in 0..4 {
                    let (mut u0, mut u1, mut v0, mut v1) = (ld(t.add(128 * q)), ld(t.add(128 * q + 64)), ld(b.add(128 * q)), ld(b.add(128 * q + 64)));
                    bf2(&mut u0, &mut u1, &mut v0, &mut v1, mp);
                    st(t.add(128 * q), u0); st(t.add(128 * q + 64), u1); st(b.add(128 * q), v0); st(b.add(128 * q + 64), v1);
                }
            } else {
                for j in 0..8 {
                    let (mut u, mut v) = (ld(t.add(64 * j)), ld(b.add(64 * j)));
                    bf1::<C>(&mut u, &mut v, mp);
                    st(t.add(64 * j), u); st(b.add(64 * j), v);
                }
            }
        }
    }
}
/// dst += t src over `n` planar rows (the add_scaled analogue).
#[inline(never)]
unsafe fn rows_madd<const C: u8>(dst: *mut u8, src: *const u8, n: usize, m: &Mats) {
    unsafe {
        let mp = m.p();
        for r in 0..n {
            let (d, s) = (dst.add(r * ROWB), src.add(r * ROWB));
            if C == 32 {
                for q in 0..4 {
                    let (v0, v1) = (ld(s.add(128 * q)), ld(s.add(128 * q + 64)));
                    let (s0, s1) = (sw(v0), sw(v1));
                    let u0 = x3(x3(ld(d.add(128 * q)), aff(v0, mp), aff(s0, mp.add(1))), aff(v1, mp.add(2)), aff(s1, mp.add(3)));
                    let u1 = x3(x3(ld(d.add(128 * q + 64)), aff(v0, mp.add(4)), aff(s0, mp.add(5))), aff(v1, mp.add(6)), aff(s1, mp.add(7)));
                    st(d.add(128 * q), u0); st(d.add(128 * q + 64), u1);
                }
            } else {
                for j in 0..8 {
                    let v = ld(s.add(64 * j));
                    let u = if C == 8 { xr(ld(d.add(64 * j)), aff(v, mp)) } else { x3(ld(d.add(64 * j)), aff(v, mp), aff(sw(v), mp.add(1))) };
                    st(d.add(64 * j), u);
                }
            }
        }
    }
}

/// Fused four layers on row groups r0..r1 of a planar block at `base` (16 sixteenths of `six` rows; group r = rows
/// {i six + r}); mats in the production kernel order (layer, 2 x layer+1, 4 x layer+2, 8 x layer+3). C0..C3: class of each layer
/// (8, 16, 32); W = zmm per row unit (2 iff a class is 32).
#[inline(never)]
unsafe fn fused4<const W: usize, const C0: u8, const C1: u8, const C2: u8, const C3: u8, const NT: bool>(
    base: *mut u8, m: &[Mats; 15], six: usize, r0: usize, r1: usize, z0: usize, z1: usize) {
    unsafe {
        for r in r0..r1 {
            for c in (z0 / W)..(z1 / W) {
                let mut d = [[_mm512_setzero_si512(); W]; 16];
                for i in 0..16 { let p = base.add((i * six + r) * ROWB + c * W * 64); for w in 0..W { d[i][w] = ld(p.add(64 * w)); } }
                for i in 0..8 { bfw::<C0, W>(&mut d, i, i + 8, m[0].p()); }
                for h in 0..2 { for i in 0..4 { bfw::<C1, W>(&mut d, 8 * h + i, 8 * h + i + 4, m[1 + h].p()); } }
                for q in 0..4 { for i in 0..2 { bfw::<C2, W>(&mut d, 4 * q + i, 4 * q + i + 2, m[3 + q].p()); } }
                for o in 0..8 { bfw::<C3, W>(&mut d, 2 * o, 2 * o + 1, m[7 + o].p()); }
                for i in 0..16 {
                    let p = base.add((i * six + r) * ROWB + c * W * 64);
                    for w in 0..W { if NT { stnt(p.add(64 * w), d[i][w]); } else { st(p.add(64 * w), d[i][w]); } }
                }
            }
        }
    }
}
/// dispatch on the first layer of the step (classes from the Cantor twiddle fields: l<=7 -> 8, l<=15 -> 16, else 32)
unsafe fn fused4_at(l: usize, base: *mut u8, m: &[Mats; 15], six: usize, r0: usize, r1: usize) { unsafe { fused4_cols(l, base, m, six, r0, r1, 0, 8) } }
/// as fused4_at on the zmm columns [z0, z1) of every row only (planes 2 z0 .. 2 z1; even bounds when l >= 13)
unsafe fn fused4_cols(l: usize, base: *mut u8, m: &[Mats; 15], six: usize, r0: usize, r1: usize, z0: usize, z1: usize) {
    unsafe {
        match l {
            1..=4 => fused4::<1, 8, 8, 8, 8, false>(base, m, six, r0, r1, z0, z1),
            5 => fused4::<1, 8, 8, 8, 16, false>(base, m, six, r0, r1, z0, z1),
            6 => fused4::<1, 8, 8, 16, 16, false>(base, m, six, r0, r1, z0, z1),
            7 => fused4::<1, 8, 16, 16, 16, false>(base, m, six, r0, r1, z0, z1),
            8..=12 => fused4::<1, 16, 16, 16, 16, false>(base, m, six, r0, r1, z0, z1),
            13 => fused4::<2, 16, 16, 16, 32, false>(base, m, six, r0, r1, z0, z1),
            14 => fused4::<2, 16, 16, 32, 32, false>(base, m, six, r0, r1, z0, z1),
            15 => fused4::<2, 16, 32, 32, 32, false>(base, m, six, r0, r1, z0, z1),
            _ => fused4::<2, 32, 32, 32, 32, false>(base, m, six, r0, r1, z0, z1),
        }
    }
}
unsafe fn rows_bfly_at(l: usize, top: *mut u8, bot: *mut u8, n: usize, m: &Mats) {
    unsafe { if l <= 7 { rows_bfly::<8>(top, bot, n, m) } else if l <= 15 { rows_bfly::<16>(top, bot, n, m) } else { rows_bfly::<32>(top, bot, n, m) } }
}

/// GHASH -> tower conversion matrices for the plane-pair layout: LD[j][m] = [L(2j<-2m) | L(2j+1<-2m+1)],
/// LO[j][m] = [L(2j<-2m+1) | L(2j+1<-2m)] (L(r<-s): tower byte r from GHASH byte s).
struct Conv { d: Vec<Mats>, perm_a: V, perm_b: V, i1: V, i2: V, j1: V, j2: V }
// d[j].0[m] = LD[j][m], d[8 + j].0[m] = LO[j][m]
impl Conv {
    fn new() -> Self {
        let blk = |r: usize, s: usize| -> u64 {
            let mut c = [0u8; 8];
            for i in 0..8 { let bit = 8 * s + i; let mut b = 0u8; for rr in 0..8 { let row = TOWER_L_ROWS[8 * r + rr]; let x = if bit < 64 { (row.lo >> bit) & 1 } else { (row.hi >> (bit - 64)) & 1 }; b |= (x as u8) << rr; } c[i] = b; }
            qword(c)
        };
        let mut d = vec![Mats::ZERO; 16];
        for j in 0..8 { for m in 0..8 {
            let (a, b) = (blk(2 * j, 2 * m), blk(2 * j + 1, 2 * m + 1));
            let (c, e) = (blk(2 * j, 2 * m + 1), blk(2 * j + 1, 2 * m));
            for q in 0..4 { d[j].0[m][q] = a; d[j].0[m][4 + q] = b; d[8 + j].0[m][q] = c; d[8 + j].0[m][4 + q] = e; }
        } }
        let mut pa = [0u8; 64]; let mut pb = [0u8; 64];
        for p in 0..8 { for c in 0..8 { pa[8 * p + c] = (c * 16 + p) as u8; pb[8 * p + c] = (c * 16 + p + 8) as u8; } }
        unsafe {
            Conv { d,
                perm_a: _mm512_loadu_si512(pa.as_ptr().cast()), perm_b: _mm512_loadu_si512(pb.as_ptr().cast()),
                i1: _mm512_setr_epi64(0, 8, 1, 9, 2, 10, 3, 11), i2: _mm512_setr_epi64(4, 12, 5, 13, 6, 14, 7, 15),
                j1: _mm512_setr_epi64(0, 1, 8, 9, 2, 3, 10, 11), j2: _mm512_setr_epi64(4, 5, 12, 13, 6, 7, 14, 15) }
        }
    }
    /// 32 GHASH cells at `src` -> one planar tower row at `dst`.
    #[inline(always)]
    unsafe fn row(&self, src: *const F128, dst: *mut u8, nt: bool) {
        unsafe {
            let s = src as *const u8;
            let mut ya = [_mm512_setzero_si512(); 4];
            let mut yb = [_mm512_setzero_si512(); 4];
            for g in 0..4 {
                let (xa, xb) = (_mm512_loadu_si512(s.add(128 * g).cast()), _mm512_loadu_si512(s.add(128 * g + 64).cast()));
                ya[g] = _mm512_permutex2var_epi8(xa, self.perm_a, xb);
                yb[g] = _mm512_permutex2var_epi8(xa, self.perm_b, xb);
            }
            let mut z = [_mm512_setzero_si512(); 8];
            for (h, y) in [ya, yb].iter().enumerate() {
                let a1 = _mm512_permutex2var_epi64(y[0], self.i1, y[1]);
                let b1 = _mm512_permutex2var_epi64(y[2], self.i1, y[3]);
                let a2 = _mm512_permutex2var_epi64(y[0], self.i2, y[1]);
                let b2 = _mm512_permutex2var_epi64(y[2], self.i2, y[3]);
                z[4 * h] = _mm512_permutex2var_epi64(a1, self.j1, b1);
                z[4 * h + 1] = _mm512_permutex2var_epi64(a1, self.j2, b1);
                z[4 * h + 2] = _mm512_permutex2var_epi64(a2, self.j1, b2);
                z[4 * h + 3] = _mm512_permutex2var_epi64(a2, self.j2, b2);
            }
            let zs: [V; 8] = std::array::from_fn(|m| sw(z[m]));
            for j in 0..8 {
                let (pd, po) = (self.d[j].p(), self.d[8 + j].p());
                let mut acc = x3(aff(z[0], pd), aff(zs[0], po), aff(z[1], pd.add(1)));
                acc = x3(acc, aff(zs[1], po.add(1)), aff(z[2], pd.add(2)));
                acc = x3(acc, aff(zs[2], po.add(2)), aff(z[3], pd.add(3)));
                acc = x3(acc, aff(zs[3], po.add(3)), aff(z[4], pd.add(4)));
                acc = x3(acc, aff(zs[4], po.add(4)), aff(z[5], pd.add(5)));
                acc = x3(acc, aff(zs[5], po.add(5)), aff(z[6], pd.add(6)));
                acc = x3(acc, aff(zs[6], po.add(6)), aff(z[7], pd.add(7)));
                acc = xr(acc, aff(zs[7], po.add(7)));
                if nt { stnt(dst.add(64 * j), acc); } else { st(dst.add(64 * j), acc); }
            }
        }
    }
}

// ---------------------------------------------------------------------------------------------------------------------------
// aligned buffers
// ---------------------------------------------------------------------------------------------------------------------------
#[repr(C, align(64))]
#[derive(Clone, Copy)]
struct Line([u8; 64]);
fn lines(n_bytes: usize) -> Vec<Line> { let n = n_bytes / 64; let mut v = Vec::with_capacity(n); unsafe { v.set_len(n); } v }
fn bp(v: &mut [Line]) -> *mut u8 { v.as_mut_ptr() as *mut u8 }
#[derive(Clone, Copy)]
struct P(*mut u8);
unsafe impl Send for P {}
unsafe impl Sync for P {}
impl P { #[inline(always)] fn ptr(&self) -> *mut u8 { self.0 } }

// ---------------------------------------------------------------------------------------------------------------------------
// check
// ---------------------------------------------------------------------------------------------------------------------------
fn check() {
    let mut rng = Rng(0x1234_5678_9abc_def1);
    // 1. production NTT object on the Cantor basis: twiddles match the closed form
    let ntt = Ntt::new(&BETA[..LOG_D]);
    for l in 0..LOG_D { for _ in 0..64 { let b = (rng.next() as usize) & ((1usize << l) - 1); assert_eq!(ntt.twiddle(l, b), twid(b)); } }
    println!("check 1: Ntt::new(cantor[..21]).twiddle(l, b) == sum_j bit_j(b) beta_(j+1): OK (64 samples per layer)");
    // 2. conversion: vector Conv::row == scalar planar_of
    let conv = Conv::new();
    let cells: Vec<F128> = (0..LANES * 64).map(|_| rng.f()).collect();
    let mut out = lines(ROWB * 64);
    for r in 0..64 { unsafe { conv.row(cells.as_ptr().add(r * LANES), bp(&mut out).add(r * ROWB), false); } }
    let ob = unsafe { std::slice::from_raw_parts(bp(&mut out), ROWB * 64) };
    for r in 0..64 { assert_eq!(&ob[r * ROWB..(r + 1) * ROWB], &planar_of(&cells[r * LANES..(r + 1) * LANES])[..]); assert_eq!(cells_of(&ob[r * ROWB..(r + 1) * ROWB])[..], cells[r * LANES..(r + 1) * LANES]); }
    println!("check 2: GFNI GHASH->planar-tower conversion of 64 rows == scalar; scalar inverse round-trips: OK");
    // 3. row butterflies per class vs F128 arithmetic
    for (bits, cls) in [(8usize, 8u8), (16, 16), (32, 32)] {
        for _ in 0..20 {
            let t = rng.sub(bits);
            let m = Mats::of(t);
            let u: Vec<F128> = (0..LANES * 4).map(|_| rng.f()).collect();
            let v: Vec<F128> = (0..LANES * 4).map(|_| rng.f()).collect();
            let mut buf = lines(ROWB * 8);
            let p = bp(&mut buf);
            for r in 0..4 { unsafe { std::ptr::copy_nonoverlapping(planar_of(&u[r * LANES..]).as_ptr(), p.add(r * ROWB), ROWB); std::ptr::copy_nonoverlapping(planar_of(&v[r * LANES..]).as_ptr(), p.add((4 + r) * ROWB), ROWB); } }
            unsafe { match cls { 8 => rows_bfly::<8>(p, p.add(4 * ROWB), 4, &m), 16 => rows_bfly::<16>(p, p.add(4 * ROWB), 4, &m), _ => rows_bfly::<32>(p, p.add(4 * ROWB), 4, &m) } }
            let b = unsafe { std::slice::from_raw_parts(p, ROWB * 8) };
            for r in 0..4 {
                let (gu, gv) = (cells_of(&b[r * ROWB..]), cells_of(&b[(4 + r) * ROWB..]));
                for c in 0..LANES { let nu = u[r * LANES + c] + v[r * LANES + c] * t; assert_eq!(gu[c], nu); assert_eq!(gv[c], v[r * LANES + c] + nu); }
            }
        }
    }
    println!("check 3: planar row butterflies, classes GF(2^8)/GF(2^16)/GF(2^32), 20 random twiddles each == F128 arithmetic: OK");
    // 4. fused four layers at every layer start 1..17 vs the production fused kernel with the same (Cantor) twiddles
    let tab = TwTab::new();
    for l in 1..=17usize {
        let six = 2usize;
        let abs = (rng.next() as usize) & ((1usize << l) - 1);
        let cells: Vec<F128> = (0..16 * six * LANES).map(|_| rng.f()).collect();
        let mut prod = cells.clone();
        let mut tw = [F128::ZERO; 15];
        tw[0] = ntt.twiddle(l, abs);
        for s in 0..2 { tw[1 + s] = ntt.twiddle(l + 1, 2 * abs + s); }
        for s in 0..4 { tw[3 + s] = ntt.twiddle(l + 2, 4 * abs + s); }
        for s in 0..8 { tw[7 + s] = ntt.twiddle(l + 3, 8 * abs + s); }
        unsafe { Ntt::zook_fused4_range(prod.as_mut_ptr(), &tw, six, LANES, 0, six); }
        let mut m = [Mats::ZERO; 15];
        tab.tw15(abs, &mut m);
        let mut buf = lines(ROWB * 16 * six);
        let p = bp(&mut buf);
        for r in 0..16 * six { unsafe { std::ptr::copy_nonoverlapping(planar_of(&cells[r * LANES..]).as_ptr(), p.add(r * ROWB), ROWB); } }
        unsafe { fused4_at(l, p, &m, six, 0, six); }
        let b = unsafe { std::slice::from_raw_parts(p, ROWB * 16 * six) };
        for r in 0..16 * six { assert_eq!(cells_of(&b[r * ROWB..])[..], prod[r * LANES..(r + 1) * LANES]); }
    }
    println!("check 4: planar fused four-layer step (layers l..l+3, l = 1..17, random block) == production zook_fused4_range: OK");
}

// ---------------------------------------------------------------------------------------------------------------------------
// micro (single core)
// ---------------------------------------------------------------------------------------------------------------------------
fn best<F: FnMut()>(mut f: F, work: f64) -> f64 {
    // returns ns per unit of work: best of 7 batches of >= 20 ms
    f();
    let mut iters = 1usize;
    loop { let t = Instant::now(); for _ in 0..iters { f(); } if t.elapsed().as_secs_f64() > 0.02 { break; } iters *= 2; assert!(iters < 1 << 32, "benchmark body optimized away"); }
    let mut b = f64::MAX;
    for _ in 0..7 { let t = Instant::now(); for _ in 0..iters { f(); } b = b.min(t.elapsed().as_secs_f64() * 1e9 / (iters as f64 * work)); }
    b
}
fn micro() {
    let mut rng = Rng(42);
    let tab = TwTab::new();
    println!("micro: single thread, ns per butterfly (per cell for add_scaled / conversion); best of 7 batches");
    // ---- row-pair butterfly, n rows top + n rows bottom ----
    for &n in &[8usize, 64, 512] {
        let kb = 2 * n * ROWB / 1024;
        let t = rng.f();
        let mut a: Vec<F128> = (0..2 * n * LANES).map(|_| rng.f()).collect();
        let (top, bot) = a.split_at_mut(n * LANES);
        let prod = best(|| Ntt::zook_butterfly(top, bot, t), (n * LANES) as f64);
        let mut buf = lines(2 * n * ROWB);
        for x in buf.iter_mut() { for y in x.0.iter_mut() { *y = rng.next() as u8; } }
        let p = bp(&mut buf);
        let mut res = vec![];
        for bits in [8usize, 16, 32] {
            let m = Mats::of(rng.sub(bits));
            let ns = best(|| unsafe { match bits { 8 => rows_bfly::<8>(p, p.add(n * ROWB), n, &m), 16 => rows_bfly::<16>(p, p.add(n * ROWB), n, &m), _ => rows_bfly::<32>(p, p.add(n * ROWB), n, &m) } }, (n * LANES) as f64);
            res.push(ns);
        }
        println!("  row butterfly   {:4} KiB  prod(dense F128) {:.3}  planar GF8 {:.3}  GF16 {:.3}  GF32 {:.3}   ratio prod/GF8,16,32 = {:.2} {:.2} {:.2}",
            kb, prod, res[0], res[1], res[2], prod / res[0], prod / res[1], prod / res[2]);
    }
    // ---- add_scaled: dst += t src over n rows ----
    for &n in &[16usize, 128] {
        let kb = 2 * n * ROWB / 1024;
        let t = rng.f();
        let mut d: Vec<F128> = (0..n * LANES).map(|_| rng.f()).collect();
        let s: Vec<F128> = (0..n * LANES).map(|_| rng.f()).collect();
        let prod = best(|| Ntt::zook_add_scaled(&mut d, &s, t), (n * LANES) as f64);
        let mut buf = lines(2 * n * ROWB);
        for x in buf.iter_mut() { for y in x.0.iter_mut() { *y = rng.next() as u8; } }
        let p = bp(&mut buf);
        let mut res = vec![];
        for bits in [8usize, 16, 32] {
            let m = Mats::of(rng.sub(bits));
            let ns = best(|| unsafe { match bits { 8 => rows_madd::<8>(p, p.add(n * ROWB), n, &m), 16 => rows_madd::<16>(p, p.add(n * ROWB), n, &m), _ => rows_madd::<32>(p, p.add(n * ROWB), n, &m) } }, (n * LANES) as f64);
            res.push(ns);
        }
        println!("  add_scaled      {:4} KiB  prod(dense F128) {:.3}  planar GF8 {:.3}  GF16 {:.3}  GF32 {:.3}   ratio = {:.2} {:.2} {:.2}",
            kb, prod, res[0], res[1], res[2], prod / res[0], prod / res[1], prod / res[2]);
    }
    // ---- fused four layers: block of 16 * six rows ----
    let stdn = Ntt::standard(LOG_D);
    for &six in &[1usize, 4, 16, 256] {
        let kb = 16 * six * ROWB / 1024;
        let mut a: Vec<F128> = (0..16 * six * LANES).map(|_| rng.f()).collect();
        let bfl = (4 * 8 * six * LANES) as f64;
        // production, dense random twiddles and the real standard-domain twiddles of a deep step (layers 17..20)
        let twr: [F128; 15] = std::array::from_fn(|_| rng.f());
        let prod = best(|| unsafe { Ntt::zook_fused4_range(a.as_mut_ptr(), &twr, six, LANES, 0, six) }, bfl);
        let abs = 12345usize & ((1 << 17) - 1);
        let mut tws = [F128::ZERO; 15];
        tws[0] = stdn.twiddle(17, abs);
        for s in 0..2 { tws[1 + s] = stdn.twiddle(18, 2 * abs + s); }
        for s in 0..4 { tws[3 + s] = stdn.twiddle(19, 4 * abs + s); }
        for s in 0..8 { tws[7 + s] = stdn.twiddle(20, 8 * abs + s); }
        let prod_std = best(|| unsafe { Ntt::zook_fused4_range(a.as_mut_ptr(), &tws, six, LANES, 0, six) }, bfl);
        let mut buf = lines(16 * six * ROWB);
        for x in buf.iter_mut() { for y in x.0.iter_mut() { *y = rng.next() as u8; } }
        let p = bp(&mut buf);
        let mut m = [Mats::ZERO; 15];
        let mut res = vec![];
        for (l, absl) in [(1usize, 1usize), (9, 300), (17, 70000)] {
            tab.tw15(absl, &mut m);
            res.push(best(|| unsafe { fused4_at(l, p, &m, six, 0, six) }, bfl));
        }
        // memory floor of the access pattern: the same loads and stores, no arithmetic
        let copy = best(|| unsafe { fused4::<1, 0, 0, 0, 0, false>(std::hint::black_box(p), &m, six, 0, six, 0, 8) }, bfl);
        // GF32 step including the matrix build (15 table lookups) per call, as in the deepest layers
        let with_build = best(|| unsafe { let mut mm = [Mats::ZERO; 15]; tab.tw15(70000, &mut mm); fused4_at(17, p, &mm, six, 0, six) }, bfl);
        println!("  fused 4 layers  {:4} KiB  prod dense {:.3}  prod std(l17-20) {:.3}  planar GF8(l1-4) {:.3}  GF16(l9-12) {:.3}  GF32(l17-20) {:.3}  GF32+build {:.3}  xor-only (twiddle 0) {:.3}   ratio prod/GF8,16,32 = {:.2} {:.2} {:.2}",
            kb, prod, prod_std, res[0], res[1], res[2], with_build, copy, prod / res[0], prod / res[1], prod / res[2]);
    }
    // ---- weighted schedule estimate (upper-half layers 1..20 as fused steps 1-4, 5-8, 9-12, 13-16, 17-20) ----
    {
        let six = 16usize;
        let bfl = (4 * 8 * six * LANES) as f64;
        let mut buf = lines(16 * six * ROWB);
        let p = bp(&mut buf);
        let mut m = [Mats::ZERO; 15];
        let mut tot = 0.0;
        for (l, absl) in [(1usize, 1usize), (5, 17), (9, 300), (13, 5000), (17, 70000)] { tab.tw15(absl, &mut m); let ns = best(|| unsafe { fused4_at(l, p, &m, six, 0, six) }, bfl); print!(" l{}:{:.3}", l, ns); tot += ns; }
        println!("\n  planar schedule mean over the five fused steps (128 KiB block): {:.3} ns/butterfly", tot / 5.0);
    }
    // ---- conversion GHASH -> planar tower ----
    {
        let conv = Conv::new();
        let n = 256usize;
        let cells: Vec<F128> = (0..n * LANES).map(|_| rng.f()).collect();
        let mut out = lines(n * ROWB);
        let p = bp(&mut out);
        let ns = best(|| unsafe { let p = std::hint::black_box(p); for r in 0..n { conv.row(std::hint::black_box(cells.as_ptr()).add(r * LANES), p.add(r * ROWB), false); } }, (n * LANES) as f64);
        std::hint::black_box(&out);
        println!("  conversion GHASH->tower planar (128 KiB in, L2): {:.3} ns/cell", ns);
    }
}

// ---------------------------------------------------------------------------------------------------------------------------
// screen (16 threads)
// ---------------------------------------------------------------------------------------------------------------------------
struct Planar { conv: Conv, tab: TwTab, m2: Mats, m3: Mats, m47: Mats }
impl Planar {
    fn new() -> Self {
        let tab = TwTab::new();
        Planar { conv: Conv::new(), m2: Mats::of(twid(1)), m3: Mats::of(twid(3)), m47: Mats::of(twid(7)), tab }
    }
    /// Pass 1: layers 1..8 of the upper half and layers 1..8 of sixteenth 7, on groups of rows congruent mod 2^12, in cache;
    /// output published with non-temporal stores. `convert`: GHASH input (else the input is taken as already planar tower).
    fn pass1(&self, body: &[F128], tail: &[F128], pbody: &[Line], data: P, convert: bool) { self.pass1x(body, tail, pbody, data, convert, false) }
    fn pass1x(&self, body: &[F128], tail: &[F128], pbody: &[Line], data: P, convert: bool, tiled: bool) {
        let zero = [F128::ZERO; LANES];
        (0..4096usize).into_par_iter().for_each(|g| {
            thread_local! { static ST: std::cell::RefCell<(Vec<Line>, Vec<Line>)> = std::cell::RefCell::new((lines(256 * ROWB), lines(32 * ROWB))); }
            ST.with(|cell| {
                let mut stg = cell.borrow_mut();
                let (u, lo) = &mut *stg;
                let (u, lo) = (bp(u), bp(lo));
                unsafe {
                    // load: staging row k = coefficient row g + k 2^12
                    for k in 0..256 {
                        let row = g + (k << 12);
                        if convert {
                            let src: *const F128 = if row < B0 { body.as_ptr().add(row * LANES) } else if row - B0 < TAIL { tail.as_ptr().add((row - B0) * LANES) } else { zero.as_ptr() };
                            self.conv.row(src, u.add(k * ROWB), false);
                        } else if row < B0 {
                            std::ptr::copy_nonoverlapping((pbody.as_ptr() as *const u8).add(row * ROWB), u.add(k * ROWB), ROWB);
                        } else {
                            let src: *const F128 = if row - B0 < TAIL { tail.as_ptr().add((row - B0) * LANES) } else { zero.as_ptr() };
                            self.conv.row(src, u.add(k * ROWB), false);
                        }
                    }
                    // lower sixteenth 7, rows r = g + m 2^12 (m < 32): x_k = staging row m + 32 k
                    for m in 0..32 {
                        let o = lo.add(m * ROWB);
                        let x = |k: usize| u.add((m + 32 * k) * ROWB);
                        // A = x4+x0, B = x5+x1, C = x6+x2, D = x7+x3 (layer 1, twiddle 0); layer 2 on (A,C), (B,D) with t2; layer 3 on (C,D) with t3
                        let mut a = [_mm512_setzero_si512(); 8]; let mut b = a; let mut c = a; let mut d = a;
                        for j in 0..8 {
                            a[j] = xr(ld(x(4).add(64 * j)), ld(x(0).add(64 * j))); b[j] = xr(ld(x(5).add(64 * j)), ld(x(1).add(64 * j)));
                            c[j] = xr(ld(x(6).add(64 * j)), ld(x(2).add(64 * j))); d[j] = xr(ld(x(7).add(64 * j)), ld(x(3).add(64 * j)));
                            bf1::<8>(&mut a[j], &mut c[j], self.m2.p());
                            bf1::<8>(&mut b[j], &mut d[j], self.m2.p());
                            bf1::<8>(&mut c[j], &mut d[j], self.m3.p());
                            st(o.add(64 * j), d[j]);
                        }
                    }
                    // upper half: layers 1..4 (abs block 1), then 5..8 on 16 sub-blocks of 16 rows
                    let mut m = [Mats::ZERO; 15];
                    if tiled {
                        // one zmm column (two planes, 256 rows = 16 KiB) at a time through all eight layers, in L1
                        thread_local! { static MS1: std::cell::RefCell<Vec<[Mats; 15]>> = std::cell::RefCell::new(vec![[Mats::ZERO; 15]; 17]); }
                        let mut msb = MS1.with(|c| std::mem::take(&mut *c.borrow_mut()));
                        if msb.len() != 17 { msb = vec![[Mats::ZERO; 15]; 17]; }
                        let ms = &mut msb[..];
                        self.tab.tw15(1, &mut ms[0]);
                        for s in 0..16 { self.tab.tw15(16 + s, &mut ms[1 + s]); }
                        for z in 0..8 {
                            fused4_cols(1, u, &ms[0], 16, 0, 16, z, z + 1);
                            for s in 0..16 { fused4_cols(5, u.add(s * 16 * ROWB), &ms[1 + s], 1, 0, 1, z, z + 1); }
                        }
                        MS1.with(|c| *c.borrow_mut() = msb);
                    } else {
                    self.tab.tw15(1, &mut m);
                    fused4_at(1, u, &m, 16, 0, 16);
                    for s in 0..16 { self.tab.tw15(16 + s, &mut m); fused4_at(5, u.add(s * 16 * ROWB), &m, 1, 0, 1); }
                    }
                    // lower: layer 4 (abs block 7: rows m, m+16), then 5..8 on two halves (abs 14, 15)
                    rows_bfly::<8>(lo, lo.add(16 * ROWB), 16, &self.m47);
                    for h in 0..2 { self.tab.tw15(14 + h, &mut m); fused4_at(5, lo.add(h * 16 * ROWB), &m, 1, 0, 1); }
                    // publish
                    let dp = data.ptr();
                    for k in 0..256 { let row = (1usize << 20) + g + (k << 12); for j in 0..8 { stnt(dp.add(row * ROWB + 64 * j), ld(u.add(k * ROWB + 64 * j))); } }
                    for mm in 0..32 { let row = (7usize << 17) + g + (mm << 12); for j in 0..8 { stnt(dp.add(row * ROWB + 64 * j), ld(lo.add(mm * ROWB + 64 * j))); } }
                }
            });
            _mm_sfence_safe();
        });
    }
    /// Pass 2: layers 9..20 on each 2 MiB block (layer-9 blocks of 4096 rows) of the upper half and of sixteenth 7, depth-first.
    /// Pass 2, column-tiled below the first step: each 256-row sub-block is finished one quad column (4 planes, 32 KiB) at a
    /// time through layers 13..20 in L1 (the planes of different quads never mix: subfield multiplication is block diagonal).
    fn pass2t(&self, data: P) {
        (0..288usize).into_par_iter().for_each(|i| {
            let abs = if i < 256 { 256 + i } else { 224 + (i - 256) };
            let base = unsafe { data.ptr().add(abs * 4096 * ROWB) };
            let mut ms = vec![[Mats::ZERO; 15]; 17];
            unsafe {
                self.tab.tw15(abs, &mut ms[0]);
                fused4_at(9, base, &ms[0], 256, 0, 256);
                for s in 0..16 {
                    let a1 = 16 * abs + s;
                    let b1 = base.add(s * 256 * ROWB);
                    self.tab.tw15(a1, &mut ms[0]);
                    for s2 in 0..16 { self.tab.tw15(16 * a1 + s2, &mut ms[1 + s2]); }
                    for q in 0..4 {
                        fused4_cols(13, b1, &ms[0], 16, 0, 16, 2 * q, 2 * q + 2);
                        for s2 in 0..16 { fused4_cols(17, b1.add(s2 * 16 * ROWB), &ms[1 + s2], 1, 0, 1, 2 * q, 2 * q + 2); }
                    }
                }
            }
        });
    }
    fn pass2(&self, data: P) {
        // blocks: upper half abs 256..512 (rows 2^20 + 4096 i), sixteenth 7 abs 224..256 (rows 7 2^17 + 4096 i)
        (0..288usize).into_par_iter().for_each(|i| {
            let abs = if i < 256 { 256 + i } else { 224 + (i - 256) };
            let base = unsafe { data.ptr().add(abs * 4096 * ROWB) };
            let mut m = [Mats::ZERO; 15];
            unsafe {
                self.tab.tw15(abs, &mut m);
                fused4_at(9, base, &m, 256, 0, 256);
                for s in 0..16 {
                    let a1 = 16 * abs + s;
                    let b1 = base.add(s * 256 * ROWB);
                    self.tab.tw15(a1, &mut m);
                    fused4_at(13, b1, &m, 16, 0, 16);
                    for s2 in 0..16 { self.tab.tw15(16 * a1 + s2, &mut m); fused4_at(17, b1.add(s2 * 16 * ROWB), &m, 1, 0, 1); }
                }
            }
        });
    }
}
fn _mm_sfence_safe() { unsafe { _mm_sfence() } }

fn median(v: &mut [f64]) -> f64 { v.sort_by(|a, b| a.partial_cmp(b).unwrap()); v[v.len() / 2] }

fn screen(reps: usize) {
    let threads = rayon::current_num_threads();
    println!("screen: {} threads, 2^21 x 32 ambient, message {} + {} rows, committed sixteenths 7..15", threads, B0, TAIL);
    let mut rng = Rng(7);
    let body: Vec<F128> = { let mut v = zc::uninit_cells(B0 * LANES); v.par_chunks_mut(1 << 16).enumerate().for_each(|(i, c)| { let mut r = Rng(0x9e37_79b9_7f4a_7c15 ^ (i as u64 + 1) * 0x1000_0001); for x in c.iter_mut() { *x = r.f(); } }); v };
    let tail: Vec<F128> = (0..TAIL * LANES).map(|_| rng.f()).collect();
    let n = (1usize << LOG_D) * LANES;
    let stdn = Ntt::standard(LOG_D);
    let can = Ntt::new(&BETA[..LOG_D]);
    let pl = Planar::new();
    // pre-converted body (for the "witness already in tower coordinates" variant)
    let mut pbody = lines(B0 * ROWB);
    { let pp = P(bp(&mut pbody)); let pp = &pp; (0..B0).into_par_iter().for_each(|r| unsafe { pl.conv.row(body.as_ptr().add(r * LANES), pp.ptr().add(r * ROWB), false) }); }
    let mut data = zc::zeroed_cells(n);
    let mut pdata = lines(n * 16);
    { let pp = P(bp(&mut pdata)); let pp = &pp; (0..(1usize << LOG_D)).into_par_iter().for_each(|r| unsafe { std::ptr::write_bytes(pp.ptr().add(r * ROWB), 0, ROWB) }); }

    let prod = |ntt: &Ntt, data: &mut Vec<F128>| -> (f64, f64) {
        let p1 = zc::P1::new(ntt, 6, LANES, LOG_D);
        let t = Instant::now();
        zc::p1_from_memory(ntt, &p1, &body, &tail, data);
        let a = t.elapsed().as_secs_f64();
        let t = Instant::now();
        let l0 = p1.next_layer();
        let h = 1usize << 20;
        let lo_rows = 1usize << 17;
        let (below, upper) = data.split_at_mut(h * LANES);
        let low7 = &mut below[7 * lo_rows * LANES..8 * lo_rows * LANES];
        let post = |_o: usize, _b: &[F128]| {};
        let par = 131072 / 16;
        rayon::join(|| zc::p2(ntt, upper, LANES, LOG_D, l0, 1usize << (l0 - 1), par, &post),
                    || zc::p2(ntt, low7, LANES, LOG_D, l0, 7usize << (l0 - 4), par, &post));
        (a, t.elapsed().as_secs_f64())
    };
    let planar = |pdata: &mut Vec<Line>, convert: bool, tiled: bool| -> (f64, f64) {
        let dp = P(bp(pdata));
        let t = Instant::now();
        pl.pass1x(&body, &tail, &pbody, dp, convert, tiled);
        let a = t.elapsed().as_secs_f64();
        let t = Instant::now();
        if tiled { pl.pass2t(dp) } else { pl.pass2(dp) }
        (a, t.elapsed().as_secs_f64())
    };

    // ---- correctness: scalar reference on the Cantor domain ----
    {
        let t = Instant::now();
        let mut refd = zc::zeroed_cells(n);
        refd[..B0 * LANES].copy_from_slice(&body);
        refd[B0 * LANES..(B0 + TAIL) * LANES].copy_from_slice(&tail);
        can.forward_transform_interleaved_scalar(&mut refd, LANES);
        println!("  scalar reference (Ntt::new(cantor).forward_transform_interleaved_scalar, 21 layers, 1 thread): {:.1} s", t.elapsed().as_secs_f64());
        for (convert, tiled) in [(true, false), (false, false), (true, true), (false, true)] {
            planar(&mut pdata, convert, tiled);
            let pb = unsafe { std::slice::from_raw_parts(bp(&mut pdata) as *const u8, n * 16) };
            let rows: Vec<usize> = ((7usize << 17)..(1usize << 21)).collect();
            let bad = rows.par_iter().filter(|&&r| cells_of(&pb[r * ROWB..(r + 1) * ROWB])[..] != refd[r * LANES..(r + 1) * LANES]).count();
            println!("  planar subfield-twiddle encode (convert={}, tiled={}) vs scalar reference, all {} committed rows x 32 lanes: {} mismatching rows", convert, tiled, rows.len(), bad);
            assert_eq!(bad, 0);
        }
        prod(&can, &mut data);
        let bad = ((7usize << 17)..(1usize << 21)).into_par_iter().filter(|&r| data[r * LANES..(r + 1) * LANES] != refd[r * LANES..(r + 1) * LANES]).count();
        println!("  production kernels with the Cantor Ntt vs scalar reference: {} mismatching rows", bad);
        assert_eq!(bad, 0);
    }

    // ---- timing: alternate A (production, standard domain), B (production kernels, Cantor domain), C (planar, convert), D (planar, pre-converted) ----
    const NV: usize = 6;
    let mut r: [[Vec<f64>; 2]; NV] = Default::default();
    for _ in 0..2 { prod(&stdn, &mut data); planar(&mut pdata, true, false); planar(&mut pdata, true, true); }
    for it in 0..reps {
        let order: [usize; NV] = if it % 2 == 0 { [0, 1, 2, 3, 4, 5] } else { [5, 4, 3, 2, 1, 0] };
        for &k in &order {
            let (a, b) = match k { 0 => prod(&stdn, &mut data), 1 => prod(&can, &mut data), 2 => planar(&mut pdata, true, false), 3 => planar(&mut pdata, false, false),
                                   4 => planar(&mut pdata, true, true), _ => planar(&mut pdata, false, true) };
            r[k][0].push(a * 1e3); r[k][1].push(b * 1e3);
        }
    }
    let names = ["A production kernels, standard domain", "B production kernels, Cantor domain", "C planar GFNI, Cantor, with GHASH->tower conversion", "D planar GFNI, Cantor, input already tower",
                 "E = C, column-tiled in L1", "F = D, column-tiled in L1"];
    println!("  medians of {} alternating runs (ms): pass 1 (layers 1..8 + load/convert + publish), pass 2 (layers 9..20, no hashing), sum", reps);
    let mut sums = [0.0; NV];
    for k in 0..NV {
        let (mut a, mut b) = (r[k][0].clone(), r[k][1].clone());
        let tot: Vec<f64> = r[k][0].iter().zip(&r[k][1]).map(|(x, y)| x + y).collect();
        let mut tot = tot;
        let (ma, mb, mt) = (median(&mut a), median(&mut b), median(&mut tot));
        sums[k] = mt;
        println!("    {:56} p1 {:6.2}  p2 {:6.2}  sum {:6.2}   (p1 min {:.2} max {:.2}; p2 min {:.2} max {:.2})", names[k], ma, mb, mt, a[0], a[a.len() - 1], b[0], b[b.len() - 1]);
    }
    for k in 2..NV { println!("  {}: sum ratio A/{} = {:.2}, saving A-{} = {:.2} ms", &names[k][..1], &names[k][..1], sums[0] / sums[k], &names[k][..1], sums[0] - sums[k]); }
}

fn main() {
    let mode = std::env::args().nth(1).unwrap_or_else(|| "check".into());
    match mode.as_str() {
        "check" => check(),
        "micro" => micro(),
        "screen" => screen(std::env::args().nth(2).and_then(|s| s.parse().ok()).unwrap_or(9)),
        _ => eprintln!("usage: ntt_domain check|micro|screen [reps]"),
    }
}
