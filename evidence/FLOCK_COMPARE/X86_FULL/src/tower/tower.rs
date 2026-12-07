// tower: planar subfield-twiddle (Cantor-domain) level-0 commitment kernels on tower-basis cells (TOWER_PACKING.md).
// Kernels ported from src/ntt_domain/ntt_domain.rs (checked there against the scalar Cantor reference on every committed row).
// A planar row = 32 cells = 16 planes x 32 bytes (plane p = tower byte p of the 32 cells); zmm j = planes (2j, 2j+1).
// ZC_TOWER (G1, timing only): 0 off (production), 1 planar kernels on the raw generator bytes (no transpose), 2 planar kernels
// after a per-row cell-major -> plane-major byte transpose in pass-1 staging.
#![allow(clippy::needless_range_loop, clippy::too_many_arguments, dead_code)]
use flock_core::field::F128;
use std::arch::x86_64::*;

include!("/work/zx6-tower/src/tower/cantor_consts.rs");

type V = __m512i;
pub const LANES: usize = 32;
pub const ROWB: usize = 512;

pub fn mode() -> u8 {
    static M: std::sync::LazyLock<u8> = std::sync::LazyLock::new(|| std::env::var("ZC_TOWER").ok().and_then(|s| s.parse().ok()).unwrap_or(0));
    *M
}

pub fn to_tower(v: F128) -> u128 {
    let mut c = 0u128;
    for a in 0..128 {
        let r = TOWER_L_ROWS[a];
        if ((v.lo & r.lo).count_ones() + (v.hi & r.hi).count_ones()) & 1 == 1 { c |= 1u128 << a; }
    }
    c
}
pub fn from_tower(c: u128) -> F128 {
    let mut v = F128::ZERO;
    let mut x = c;
    while x != 0 { let a = x.trailing_zeros() as usize; v += TOWER_E[a]; x &= x - 1; }
    v
}
/// Cantor-domain twiddle of block b (any layer): sum_j bit_j(b) beta_{j+1}
pub fn twid(b: usize) -> F128 { let mut t = F128::ZERO; for j in 0..21 { if (b >> j) & 1 == 1 { t += BETA[j + 1]; } } t }

fn qword(cols: [u8; 8]) -> u64 {
    let mut m = 0u64;
    for i in 0..8 { for r in 0..8 { if (cols[i] >> r) & 1 == 1 { m |= 1u64 << ((7 - r) * 8 + i); } } }
    m
}
#[repr(C, align(64))]
#[derive(Clone, Copy)]
pub struct Mats(pub [[u64; 8]; 8]);
impl Mats {
    pub const ZERO: Mats = Mats([[0; 8]; 8]);
    pub fn of(t: F128) -> Mats {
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
        m
    }
    fn xor(&self, o: &Mats) -> Mats { let mut r = *self; for k in 0..8 { for q in 0..8 { r.0[k][q] ^= o.0[k][q]; } } r }
    #[inline(always)]
    pub fn p(&self) -> *const V { self.0.as_ptr() as *const V }
}
pub struct TwTab { lo: Vec<Mats>, hi: Vec<Mats>, pub m2: Mats, pub m3: Mats, pub m23: Mats, pub m47: Mats }
impl TwTab {
    fn new() -> Self {
        let base: Vec<Mats> = (0..20).map(|j| Mats::of(BETA[j + 1])).collect();
        let build = |off: usize| -> Vec<Mats> {
            let mut v = vec![Mats::ZERO; 1024];
            for b in 1..1024usize { let j = b.trailing_zeros() as usize; v[b] = v[b & (b - 1)].xor(&base[off + j]); }
            v
        };
        let (s2, s3) = (F128::ONE + twid(1), F128::ONE + twid(3));
        TwTab { lo: build(0), hi: build(10), m2: Mats::of(s2), m3: Mats::of(s3), m23: Mats::of(s2 * s3), m47: Mats::of(twid(7)) }
    }
    #[inline(always)]
    pub fn get(&self, b: usize, out: &mut Mats) {
        unsafe {
            let (x, y, o) = (self.lo[b & 1023].p(), self.hi[b >> 10].p(), out.0.as_mut_ptr() as *mut V);
            for k in 0..8 { _mm512_store_si512(o.add(k).cast(), _mm512_xor_si512(_mm512_load_si512(x.add(k).cast()), _mm512_load_si512(y.add(k).cast()))); }
        }
    }
    pub fn tw15(&self, abs: usize, out: &mut [Mats; 15]) {
        self.get(abs, &mut out[0]);
        for s in 0..2 { self.get(2 * abs + s, &mut out[1 + s]); }
        for s in 0..4 { self.get(4 * abs + s, &mut out[3 + s]); }
        for s in 0..8 { self.get(8 * abs + s, &mut out[7 + s]); }
    }
}
pub fn tab() -> &'static TwTab {
    static T: std::sync::LazyLock<TwTab> = std::sync::LazyLock::new(TwTab::new);
    &T
}

#[inline(always)] unsafe fn ld(p: *const u8) -> V { unsafe { _mm512_load_si512(p.cast()) } }
#[inline(always)] unsafe fn st(p: *mut u8, v: V) { unsafe { _mm512_store_si512(p.cast(), v) } }
#[inline(always)] unsafe fn aff(x: V, m: *const V) -> V { unsafe { _mm512_gf2p8affine_epi64_epi8::<0>(x, _mm512_load_si512(m.cast())) } }
#[inline(always)] unsafe fn sw(x: V) -> V { unsafe { _mm512_shuffle_i64x2::<0x4E>(x, x) } }
#[inline(always)] unsafe fn x3(a: V, b: V, c: V) -> V { unsafe { _mm512_ternarylogic_epi64::<0x96>(a, b, c) } }
#[inline(always)] unsafe fn xr(a: V, b: V) -> V { unsafe { _mm512_xor_si512(a, b) } }

#[inline(always)]
unsafe fn bf1<const C: u8>(u: &mut V, v: &mut V, m: *const V) {
    unsafe {
        if C == 8 { *u = xr(*u, aff(*v, m)); } else { *u = x3(*u, aff(*v, m), aff(sw(*v), m.add(1))); }
        *v = xr(*v, *u);
    }
}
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
        if C == 32 {
            let (mut a0, mut a1, mut b0, mut b1) = (d[i][0], d[i][1], d[j][0], d[j][1]);
            bf2(&mut a0, &mut a1, &mut b0, &mut b1, m);
            d[i][0] = a0; d[i][1] = a1; d[j][0] = b0; d[j][1] = b1;
        } else {
            for w in 0..W { let (mut a, mut b) = (d[i][w], d[j][w]); bf1::<C>(&mut a, &mut b, m); d[i][w] = a; d[j][w] = b; }
        }
    }
}
#[inline(never)]
pub unsafe fn rows_bfly<const C: u8>(top: *mut u8, bot: *mut u8, n: usize, m: &Mats) {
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
pub unsafe fn rows_bfly_at(l: usize, top: *mut u8, bot: *mut u8, n: usize, m: &Mats) {
    unsafe { if l <= 7 { rows_bfly::<8>(top, bot, n, m) } else if l <= 15 { rows_bfly::<16>(top, bot, n, m) } else { rows_bfly::<32>(top, bot, n, m) } }
}
/// dst += t src over n planar rows, t in GF(2^8)
#[inline(never)]
pub unsafe fn rows_madd8(dst: *mut u8, src: *const u8, n: usize, m: &Mats) {
    unsafe {
        let mp = m.p();
        for r in 0..n {
            let (d, s) = (dst.add(r * ROWB), src.add(r * ROWB));
            for j in 0..8 { st(d.add(64 * j), xr(ld(d.add(64 * j)), aff(ld(s.add(64 * j)), mp))); }
        }
    }
}
#[inline(never)]
unsafe fn fused4<const W: usize, const C0: u8, const C1: u8, const C2: u8, const C3: u8>(base: *mut u8, m: &[Mats; 15], six: usize, r0: usize, r1: usize) {
    unsafe {
        for r in r0..r1 {
            for c in 0..(8 / W) {
                let mut d = [[_mm512_setzero_si512(); W]; 16];
                for i in 0..16 { let p = base.add((i * six + r) * ROWB + c * W * 64); for w in 0..W { d[i][w] = ld(p.add(64 * w)); } }
                for i in 0..8 { bfw::<C0, W>(&mut d, i, i + 8, m[0].p()); }
                for h in 0..2 { for i in 0..4 { bfw::<C1, W>(&mut d, 8 * h + i, 8 * h + i + 4, m[1 + h].p()); } }
                for q in 0..4 { for i in 0..2 { bfw::<C2, W>(&mut d, 4 * q + i, 4 * q + i + 2, m[3 + q].p()); } }
                for o in 0..8 { bfw::<C3, W>(&mut d, 2 * o, 2 * o + 1, m[7 + o].p()); }
                for i in 0..16 { let p = base.add((i * six + r) * ROWB + c * W * 64); for w in 0..W { st(p.add(64 * w), d[i][w]); } }
            }
        }
    }
}
/// Fused layers l..l+4 on the 16 sixteenths (six rows each) of a planar block; classes from the Cantor twiddle fields.
pub unsafe fn fused4_at(l: usize, base: *mut u8, m: &[Mats; 15], six: usize, r0: usize, r1: usize) {
    unsafe {
        match l {
            1..=4 => fused4::<1, 8, 8, 8, 8>(base, m, six, r0, r1),
            5 => fused4::<1, 8, 8, 8, 16>(base, m, six, r0, r1),
            6 => fused4::<1, 8, 8, 16, 16>(base, m, six, r0, r1),
            7 => fused4::<1, 8, 16, 16, 16>(base, m, six, r0, r1),
            8..=12 => fused4::<1, 16, 16, 16, 16>(base, m, six, r0, r1),
            13 => fused4::<2, 16, 16, 16, 32>(base, m, six, r0, r1),
            14 => fused4::<2, 16, 16, 32, 32>(base, m, six, r0, r1),
            15 => fused4::<2, 16, 32, 32, 32>(base, m, six, r0, r1),
            _ => fused4::<2, 32, 32, 32, 32>(base, m, six, r0, r1),
        }
    }
}
/// Depth-first layers l..stop on a planar block (absolute index abs at layer l), serial.
pub unsafe fn dfs4(blk: *mut u8, rows: usize, l: usize, stop: usize, abs: usize) {
    unsafe {
        let rem = stop - l;
        if rem == 0 { return; }
        let t = tab();
        if rem % 4 != 0 {
            let half = rows / 2;
            let mut m = Mats::ZERO;
            t.get(abs, &mut m);
            rows_bfly_at(l, blk, blk.add(half * ROWB), half, &m);
            dfs4(blk, half, l + 1, stop, 2 * abs);
            dfs4(blk.add(half * ROWB), half, l + 1, stop, 2 * abs + 1);
            return;
        }
        let six = rows / 16;
        let mut m = [Mats::ZERO; 15];
        t.tw15(abs, &mut m);
        fused4_at(l, blk, &m, six, 0, six);
        if rem > 4 { for s in 0..16 { dfs4(blk.add(s * six * ROWB), six, l + 4, stop, 16 * abs + s); } }
    }
}

/// In-place cell-major -> plane-major byte transpose of n rows (row = 32 cells x 16 bytes).
pub unsafe fn transpose_rows(p: *mut u8, n: usize) {
    unsafe {
        let mut pa = [0u8; 64]; let mut pb = [0u8; 64];
        for q in 0..8 { for c in 0..8 { pa[8 * q + c] = (c * 16 + q) as u8; pb[8 * q + c] = (c * 16 + q + 8) as u8; } }
        let (perm_a, perm_b) = (_mm512_loadu_si512(pa.as_ptr().cast()), _mm512_loadu_si512(pb.as_ptr().cast()));
        let (i1, i2) = (_mm512_setr_epi64(0, 8, 1, 9, 2, 10, 3, 11), _mm512_setr_epi64(4, 12, 5, 13, 6, 14, 7, 15));
        let (j1, j2) = (_mm512_setr_epi64(0, 1, 8, 9, 2, 3, 10, 11), _mm512_setr_epi64(4, 5, 12, 13, 6, 7, 14, 15));
        for r in 0..n {
            let s = p.add(r * ROWB);
            let mut ya = [_mm512_setzero_si512(); 4];
            let mut yb = [_mm512_setzero_si512(); 4];
            for g in 0..4 {
                let (xa, xb) = (ld(s.add(128 * g)), ld(s.add(128 * g + 64)));
                ya[g] = _mm512_permutex2var_epi8(xa, perm_a, xb);
                yb[g] = _mm512_permutex2var_epi8(xa, perm_b, xb);
            }
            for (h, y) in [ya, yb].iter().enumerate() {
                let a1 = _mm512_permutex2var_epi64(y[0], i1, y[1]);
                let b1 = _mm512_permutex2var_epi64(y[2], i1, y[3]);
                let a2 = _mm512_permutex2var_epi64(y[0], i2, y[1]);
                let b2 = _mm512_permutex2var_epi64(y[2], i2, y[3]);
                st(s.add(64 * (4 * h)), _mm512_permutex2var_epi64(a1, j1, b1));
                st(s.add(64 * (4 * h + 1)), _mm512_permutex2var_epi64(a1, j2, b1));
                st(s.add(64 * (4 * h + 2)), _mm512_permutex2var_epi64(a2, j1, b2));
                st(s.add(64 * (4 * h + 3)), _mm512_permutex2var_epi64(a2, j2, b2));
            }
        }
    }
}

/// Once: fused kernels vs production fused kernel on the Cantor Ntt (cells converted to planar tower form), and the transpose.
pub fn selfcheck() {
    static DONE: std::sync::Once = std::sync::Once::new();
    DONE.call_once(|| {
        let ntt = flock_core::ntt::AdditiveNttF128::new(&BETA[..21]);
        let mut s = 0x1234_5678_9abc_def1u64;
        let mut nx = || { s ^= s << 13; s ^= s >> 7; s ^= s << 17; s };
        let planar_of = |row: &[F128], o: &mut [u8]| { for c in 0..LANES { let t = to_tower(row[c]); for p in 0..16 { o[p * 32 + c] = (t >> (8 * p)) as u8; } } };
        let cells_of = |pl: &[u8]| -> Vec<F128> { (0..LANES).map(|c| { let mut t = 0u128; for p in 0..16 { t |= (pl[p * 32 + c] as u128) << (8 * p); } from_tower(t) }).collect() };
        #[repr(C, align(64))] struct Buf([u8; 32 * ROWB]);
        let mut buf = Box::new(Buf([0; 32 * ROWB]));
        for l in [1usize, 5, 9, 13, 17] {
            let six = 2usize;
            let abs = (nx() as usize) & ((1usize << l) - 1);
            let cells: Vec<F128> = (0..16 * six * LANES).map(|_| F128::new(nx(), nx())).collect();
            let mut prod = cells.clone();
            let mut tw = [F128::ZERO; 15];
            tw[0] = ntt.twiddle(l, abs);
            for k in 0..2 { tw[1 + k] = ntt.twiddle(l + 1, 2 * abs + k); }
            for k in 0..4 { tw[3 + k] = ntt.twiddle(l + 2, 4 * abs + k); }
            for k in 0..8 { tw[7 + k] = ntt.twiddle(l + 3, 8 * abs + k); }
            unsafe { flock_core::ntt::AdditiveNttF128::zook_fused4_range(prod.as_mut_ptr(), &tw, six, LANES, 0, six); }
            for r in 0..16 * six { planar_of(&cells[r * LANES..(r + 1) * LANES], &mut buf.0[r * ROWB..(r + 1) * ROWB]); }
            let mut m = [Mats::ZERO; 15];
            tab().tw15(abs, &mut m);
            unsafe { fused4_at(l, buf.0.as_mut_ptr(), &m, six, 0, six); }
            for r in 0..16 * six { assert!(cells_of(&buf.0[r * ROWB..(r + 1) * ROWB])[..] == prod[r * LANES..(r + 1) * LANES], "tower fused4 at layer {l}"); }
        }
        // transpose: plane p byte c == byte p of cell c
        let raw: Vec<u8> = (0..ROWB).map(|_| nx() as u8).collect();
        buf.0[..ROWB].copy_from_slice(&raw);
        unsafe { transpose_rows(buf.0.as_mut_ptr(), 1); }
        for c in 0..32 { for p in 0..16 { assert_eq!(buf.0[p * 32 + c], raw[c * 16 + p], "transpose"); } }
        println!("tower selfcheck: planar fused4 (layers 1,5,9,13,17) == production kernel on the Cantor Ntt; transpose OK");
    });
}
