//! Carry-aligned circuit generator/projection microkernel (X86_FULL, KS5_CARRY.md). NOT a prover, NOT a circuit change.
//! Compares, for the carry rows of BLAKE3 compressions only (input rows are identical in both layouts):
//!  cur: today's layout. 31 carry-delta slots per addition, packed back to back (4 compressions per lane stream, 41664 slots =
//!       651 rows of 64 slots). Generator = the production fast8 scheme (eight compressions in u32x8 lanes, 62-bit push,
//!       scatter into a cache-resident staging area). Projection = dense KS6 table projection of every 64-slot A and B row
//!       (8 byte images per row per arm, two collapsed table images as in qskip_screen.rs), windows of 8 rows weighted
//!       alpha^k, alpha = 2 in GF(256). Then copy-out of z, a, b rows to the large output arrays.
//!  ca:  carry-aligned layout (circuit-assessment.txt section 2). Every addition gets 32 slots, slot 31 = 0 (D_31 = 0, A and B
//!       projected to bits 0..30). Row r = additions 2r, 2r+1; 168 rows per compression, 672 per 4. Generator: one compression
//!       at a time, scalar u32 words, rows written directly. Projection from transformed state:
//!         U(w)  = 64 GF(256) LDE values of a 32-bit word padded to 64 slots = 4 byte images.
//!         U(W0||W1) = U(W0) + pi_32 U(W1);  U(ROR16 w) = pi_16 U(w);  pi_j = output index XOR j.
//!         per addition s = x + y, carry word C = x ^ y ^ s (one transform U(C)):
//!           U(A) = U(x) + U(C) + bit31(x ^ C) U(e31),  U(B) = U(y) + U(C) + bit31(y ^ C) U(e31),  U(s) = U(x) + U(y) + U(C).
//!         rotations 12, 8, 7: full transform of the rotated word; rotation 16: pi_16; IV words: constants.
//!         28 input words transformed per compression. Total 336 + 168 + 28 = 532 word transforms (2128 images).
//! Oracle: ca's projection output == the dense (cur) projection kernel applied to ca's explicit packed A, B rows
//! (the same witness values after the slot permutation), and the dense kernel == the scalar inverse-NTT reference.
//! Modes: check [n_groups] | time [reps] [lg_compressions]
use flock_core::field::F8;
use flock_core::ntt::{AdditiveNttGf8, InvNttTableByteSingleGf8};
use rayon::prelude::*;
use std::{hint::black_box, time::Instant};
#[cfg(target_arch = "x86_64")]
use core::arch::x86_64::*;

const IV: [u32; 8] = [0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19];
const PERM: [usize; 16] = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8];
const G_LANES: [[usize; 4]; 8] = [[0, 4, 8, 12], [1, 5, 9, 13], [2, 6, 10, 14], [3, 7, 11, 15], [0, 5, 10, 15], [1, 6, 11, 12], [2, 7, 8, 13], [3, 4, 9, 14]];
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
type Words = [u32; 28];
const CUR_ROWS: usize = 651; // 4 * 336 * 31 / 64
const CUR_WIN: usize = 82; // ceil(651 / 8)
const LS: usize = 680; // staging lane stride (u64), >= 8 * CUR_WIN and >= CA_ROWS
const CA_ROWS: usize = 672; // 4 * 168
const CA_WIN: usize = 84;

// ------------------------------------------------------------------------------------------------------------------------------
// Tables: KS6 inverse map, two collapsed images (image 1 = image 0 with output index XOR 8), as qskip_screen.rs.
// ------------------------------------------------------------------------------------------------------------------------------
struct Tables { data: Vec<u8>, inv: InvNttTableByteSingleGf8 }
impl Tables {
    fn new() -> Self {
        let ell = 64;
        let s = AdditiveNttGf8::new(6, F8::ZERO);
        let l = AdditiveNttGf8::new(6, F8(ell as u8));
        let inv = InvNttTableByteSingleGf8::new(&s, &l);
        let mut basis = vec![vec![F8::ZERO; ell]; 8];
        for j in 0..8 { basis[j][j] = F8::ONE; s.inverse(&mut basis[j]); l.forward(&mut basis[j]); }
        let mut data = vec![0u8; 2 * 256 * ell];
        for byte in 0..256 { for i in 0..ell {
            let mut v = 0;
            for j in 0..8 { if byte & (1 << j) != 0 { v ^= basis[j][i].0; } }
            data[byte * ell + i] = v;
            data[256 * ell + byte * ell + (i ^ 8)] = v;
        } }
        Self { data, inv }
    }
}

// ------------------------------------------------------------------------------------------------------------------------------
// Scalar reference: BLAKE3 additions in emission order, and the two layouts bit by bit.
// ------------------------------------------------------------------------------------------------------------------------------
/// (x, y) of the 336 additions of one compression, in the generator's order t0, a1, c1, t1, a2, c2 per G.
fn additions(w: &Words) -> Vec<(u32, u32)> {
    let mut s: [u32; 16] = [w[0], w[1], w[2], w[3], w[4], w[5], w[6], w[7], IV[0], IV[1], IV[2], IV[3], w[24], w[25], w[26], w[27]];
    let m: [u32; 16] = std::array::from_fn(|i| w[8 + i]);
    let mut out = Vec::with_capacity(336);
    for g in 0..56 {
        let [ia, ib, ic, id] = G_LANES[g % 8];
        let (mx, my) = (m[SCHED[g][0]], m[SCHED[g][1]]);
        let (a, b, c, d) = (s[ia], s[ib], s[ic], s[id]);
        out.push((a, b)); let t0 = a.wrapping_add(b);
        out.push((t0, mx)); let a1 = t0.wrapping_add(mx);
        let d1 = (d ^ a1).rotate_right(16);
        out.push((c, d1)); let c1 = c.wrapping_add(d1);
        let b1 = (b ^ c1).rotate_right(12);
        out.push((a1, b1)); let t1 = a1.wrapping_add(b1);
        out.push((t1, my)); let a2 = t1.wrapping_add(my);
        let d2 = (d1 ^ a2).rotate_right(8);
        out.push((c1, d2)); let c2 = c1.wrapping_add(d2);
        let b2 = (b1 ^ c2).rotate_right(7);
        s[ia] = a2; s[ib] = b2; s[ic] = c2; s[id] = d2;
    }
    out
}
fn ab_words(x: u32, y: u32) -> (u32, u32) { let c = x ^ y ^ x.wrapping_add(y); ((x ^ c) & 0x7fff_ffff, (y ^ c) & 0x7fff_ffff) }
/// cur layout of 4 compressions: (z, a, b) rows, 31 slots per addition back to back.
fn cur_rows_ref(ws: &[Words]) -> [Vec<u64>; 3] {
    let mut r = [vec![0u64; CUR_ROWS], vec![0u64; CUR_ROWS], vec![0u64; CUR_ROWS]];
    let mut pos = 0;
    for w in ws { for (x, y) in additions(w) {
        let (a, b) = ab_words(x, y);
        for i in 0..31 {
            let (ab, bb) = ((a >> i) & 1, (b >> i) & 1);
            let (q, o) = (pos / 64, pos % 64);
            r[0][q] |= ((ab & bb) as u64) << o; r[1][q] |= (ab as u64) << o; r[2][q] |= (bb as u64) << o;
            pos += 1;
        }
    } }
    assert_eq!(pos, 64 * CUR_ROWS);
    r
}
/// ca layout of 4 compressions.
fn ca_rows_ref(ws: &[Words]) -> [Vec<u64>; 3] {
    let mut r = [vec![0u64; CA_ROWS], vec![0u64; CA_ROWS], vec![0u64; CA_ROWS]];
    let mut k = 0;
    for w in ws { for (x, y) in additions(w) {
        let (a, b) = ab_words(x, y);
        let sh = 32 * (k % 2);
        r[0][k / 2] |= ((a & b) as u64) << sh; r[1][k / 2] |= (a as u64) << sh; r[2][k / 2] |= (b as u64) << sh;
        k += 1;
    } }
    r
}
/// Scalar weighted window: sum_k alpha^k M(A_k) M(B_k) over 8 rows via the inverse-NTT table (independent of the vector tables).
fn window_ref(t: &Tables, a: &[u64], b: &[u64]) -> [u8; 64] {
    let mut out = [F8::ZERO; 64];
    let mut aa = vec![F8::ZERO; 64]; let mut bb = aa.clone();
    let mut power = F8::ONE;
    for k in 0..8 {
        t.inv.apply_scalar(&a[k].to_le_bytes(), &mut aa);
        t.inv.apply_scalar(&b[k].to_le_bytes(), &mut bb);
        for i in 0..64 { out[i] += power * aa[i] * bb[i]; }
        power *= F8(2);
    }
    out.map(|v| v.0)
}

// ------------------------------------------------------------------------------------------------------------------------------
// Vector pieces shared by both kernels
// ------------------------------------------------------------------------------------------------------------------------------
#[inline(always)]
unsafe fn img(t: *const u8, image: usize, b: u8) -> __m512i { unsafe { _mm512_loadu_si512(t.add(image * 256 * 64 + b as usize * 64).cast()) } }
/// U of a 64-slot row (8 bytes): 8 images. Same instruction sequence as qskip_screen apply64part::<64>.
#[inline(always)]
unsafe fn u_row(t: *const u8, v: u64) -> __m512i {
    unsafe {
        let p = v.to_le_bytes();
        let u0 = _mm512_xor_si512(img(t, 0, p[0]), img(t, 1, p[1]));
        let u1 = _mm512_xor_si512(img(t, 0, p[2]), img(t, 1, p[3]));
        let u2 = _mm512_xor_si512(img(t, 0, p[4]), img(t, 1, p[5]));
        let u3 = _mm512_xor_si512(img(t, 0, p[6]), img(t, 1, p[7]));
        let even = _mm512_xor_si512(u0, _mm512_shuffle_i64x2::<0x4e>(u2, u2));
        let odd = _mm512_xor_si512(u1, _mm512_shuffle_i64x2::<0x4e>(u3, u3));
        _mm512_xor_si512(even, _mm512_shuffle_i64x2::<0xb1>(odd, odd))
    }
}
/// U of a 32-bit word (4 images).
#[inline(always)]
unsafe fn u_word(t: *const u8, w: u32) -> __m512i {
    unsafe {
        let p = w.to_le_bytes();
        let u0 = _mm512_xor_si512(img(t, 0, p[0]), img(t, 1, p[1]));
        let u1 = _mm512_xor_si512(img(t, 0, p[2]), img(t, 1, p[3]));
        _mm512_xor_si512(u0, _mm512_shuffle_i64x2::<0xb1>(u1, u1))
    }
}
#[inline(always)]
unsafe fn pi32(v: __m512i) -> __m512i { unsafe { _mm512_shuffle_i64x2::<0x4e>(v, v) } }
#[inline(always)]
unsafe fn pi16(v: __m512i) -> __m512i { unsafe { _mm512_shuffle_i64x2::<0xb1>(v, v) } }
#[inline(always)]
unsafe fn alphas() -> [__m512i; 8] { unsafe { let mut p = 1u8; std::array::from_fn(|_| { let v = _mm512_set1_epi8(p as i8); p = (F8(p) * F8(2)).0; v }) } }
/// Dense projection of `n_win` windows of rows (the cur kernel and the oracle for ca).
#[inline(always)]
unsafe fn project_dense(t: *const u8, al: &[__m512i; 8], a: *const u64, b: *const u64, n_win: usize, out: *mut u8) {
    unsafe {
        for w in 0..n_win {
            let mut acc = _mm512_setzero_si512();
            for k in 0..8 {
                let r = 8 * w + k;
                let p = _mm512_gf2p8mul_epi8(u_row(t, *a.add(r)), u_row(t, *b.add(r)));
                acc = _mm512_xor_si512(acc, _mm512_gf2p8mul_epi8(p, al[k]));
            }
            _mm512_storeu_si512(out.add(64 * w).cast(), acc);
        }
    }
}

// ------------------------------------------------------------------------------------------------------------------------------
// cur generator: the production fast8 scheme (eight lanes, 62-bit push, scatter into staging)
// ------------------------------------------------------------------------------------------------------------------------------
type V = __m256i;
struct Pk { z: __m512i, a: __m512i, b: __m512i, s: i64, w: usize, pz: *mut u64, pa: *mut u64, pb: *mut u64 }
#[inline(always)]
unsafe fn store(v: __m512i, p: *mut u64, w: usize) {
    unsafe {
        let idx = _mm512_setr_epi64(0, LS as i64, 2 * LS as i64, 3 * LS as i64, 4 * LS as i64, 5 * LS as i64, 6 * LS as i64, 7 * LS as i64);
        _mm512_i64scatter_epi64::<8>(p.add(w).cast(), idx, v);
    }
}
#[inline(always)]
unsafe fn zip(p0: V, p1: V) -> __m512i { unsafe { _mm512_or_si512(_mm512_cvtepu32_epi64(p0), _mm512_slli_epi64::<32>(_mm512_cvtepu32_epi64(p1))) } }
#[inline(always)]
unsafe fn push(pk: &mut Pk, z0: V, z1: V, a0: V, a1: V, b0: V, b1: V) {
    unsafe {
        let (z, a, b) = (zip(z0, z1), zip(a0, a1), zip(b0, b1));
        if pk.s >= 2 {
            let sl = _mm_cvtsi64_si128(pk.s - 1);
            let sr = _mm_cvtsi64_si128(65 - pk.s);
            store(_mm512_or_si512(pk.z, _mm512_sll_epi64(z, sl)), pk.pz, pk.w);
            store(_mm512_or_si512(pk.a, _mm512_sll_epi64(a, sl)), pk.pa, pk.w);
            store(_mm512_or_si512(pk.b, _mm512_sll_epi64(b, sl)), pk.pb, pk.w);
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
#[inline(always)]
unsafe fn addp(x: V, y: V) -> (V, V, V) { unsafe { let s = _mm256_add_epi32(x, y); (s, _mm256_xor_si256(y, s), _mm256_xor_si256(x, s)) } }
#[inline(always)]
unsafe fn pair(pk: &mut Pk, l0: V, r0: V, l1: V, r1: V) {
    unsafe {
        let m31 = _mm256_set1_epi32(0x7fff_ffff);
        let (a0, b0) = (_mm256_slli_epi32::<1>(l0), _mm256_slli_epi32::<1>(r0));
        let (a1, b1) = (_mm256_and_si256(l1, m31), _mm256_and_si256(r1, m31));
        push(pk, _mm256_and_si256(a0, b0), _mm256_and_si256(a1, b1), a0, a1, b0, b1);
    }
}
/// Aligned layout in the same eight-lane generator: one 64-slot row = two additions, no shifting push.
#[inline(always)]
unsafe fn pair_al(pk: &mut Pk, l0: V, r0: V, l1: V, r1: V) {
    unsafe {
        let m31 = _mm256_set1_epi32(0x7fff_ffff);
        let a = zip(_mm256_and_si256(l0, m31), _mm256_and_si256(l1, m31));
        let b = zip(_mm256_and_si256(r0, m31), _mm256_and_si256(r1, m31));
        store(_mm512_and_si512(a, b), pk.pz, pk.w); store(a, pk.pa, pk.w); store(b, pk.pb, pk.w);
        pk.w += 1;
    }
}
/// Eight lanes x four compressions (lane l = ws[4 l .. 4 l + 4]) into staging; then optional projection and copy-out.
/// AL = false: today's 31-slot packing (cur). AL = true: carry-aligned rows (al), dense projection, no transformed state.
#[inline(never)]
unsafe fn cur_group_g<const AL: bool>(ws: &[Words], st: &mut [u64], t: *const u8, al: &[__m512i; 8], proj: bool, copy: bool, oz: &mut [u64], oa: &mut [u64], ob: &mut [u64], oab: &mut [u8]) {
    unsafe {
        let (pz, pa, pb) = (st.as_mut_ptr(), st.as_mut_ptr().add(8 * LS), st.as_mut_ptr().add(16 * LS));
        let mut pk = Pk { z: _mm512_setzero_si512(), a: _mm512_setzero_si512(), b: _mm512_setzero_si512(), s: 0, w: 0, pz, pa, pb };
        for c in 0..4 {
            let g = |w: usize| { let x: [u32; 8] = std::array::from_fn(|l| ws[4 * l + c][w]); _mm256_loadu_si256(x.as_ptr().cast()) };
            let iv = |i: usize| _mm256_set1_epi32(IV[i] as i32);
            let mut s: [V; 16] = [g(0), g(1), g(2), g(3), g(4), g(5), g(6), g(7), iv(0), iv(1), iv(2), iv(3), g(24), g(25), g(26), g(27)];
            let m: [V; 16] = std::array::from_fn(|i| g(8 + i));
            for gi in 0..56 {
                let [ia, ib, ic, id] = G_LANES[gi % 8];
                let (mx, my) = (m[SCHED[gi][0]], m[SCHED[gi][1]]);
                let (a, b, c, d) = (s[ia], s[ib], s[ic], s[id]);
                let (t0, l0, r0) = addp(a, b);
                let (a1, l1, r1) = addp(t0, mx);
                if AL { pair_al(&mut pk, l0, r0, l1, r1) } else { pair(&mut pk, l0, r0, l1, r1) }
                let d1 = _mm256_ror_epi32::<16>(_mm256_xor_si256(d, a1));
                let (c1, l2, r2) = addp(c, d1);
                let b1 = _mm256_ror_epi32::<12>(_mm256_xor_si256(b, c1));
                let (t1, l3, r3) = addp(a1, b1);
                if AL { pair_al(&mut pk, l2, r2, l3, r3) } else { pair(&mut pk, l2, r2, l3, r3) }
                let (a2, l4, r4) = addp(t1, my);
                let d2 = _mm256_ror_epi32::<8>(_mm256_xor_si256(d1, a2));
                let (c2, l5, r5) = addp(c1, d2);
                let b2 = _mm256_ror_epi32::<7>(_mm256_xor_si256(b1, c2));
                if AL { pair_al(&mut pk, l4, r4, l5, r5) } else { pair(&mut pk, l4, r4, l5, r5) }
                s[ia] = a2; s[ib] = b2; s[ic] = c2; s[id] = d2;
            }
        }
        let (nr, nw) = if AL { (CA_ROWS, CA_WIN) } else { (CUR_ROWS, CUR_WIN) };
        debug_assert!(pk.s == 0 && pk.w == nr);
        for l in 0..8 { for r in nr..8 * nw { *pz.add(l * LS + r) = 0; *pa.add(l * LS + r) = 0; *pb.add(l * LS + r) = 0; } }
        for l in 0..8 {
            if proj { project_dense(t, al, pa.add(l * LS), pb.add(l * LS), nw, oab.as_mut_ptr().add(l * nw * 64)); }
            if !copy { continue; }
            std::ptr::copy_nonoverlapping(pz.add(l * LS), oz.as_mut_ptr().add(l * nr), nr);
            std::ptr::copy_nonoverlapping(pa.add(l * LS), oa.as_mut_ptr().add(l * nr), nr);
            std::ptr::copy_nonoverlapping(pb.add(l * LS), ob.as_mut_ptr().add(l * nr), nr);
        }
    }
}
unsafe fn cur_group(ws: &[Words], st: &mut [u64], t: *const u8, al: &[__m512i; 8], proj: bool, copy: bool, oz: &mut [u64], oa: &mut [u64], ob: &mut [u64], oab: &mut [u8]) {
    unsafe { cur_group_g::<false>(ws, st, t, al, proj, copy, oz, oa, ob, oab) }
}

// ------------------------------------------------------------------------------------------------------------------------------
// ca generator + transformed-state projection
// ------------------------------------------------------------------------------------------------------------------------------
struct Ca { t: *const u8, e31: __m512i, uiv: [__m512i; 4], al: [__m512i; 8] }
struct Em { r: usize, acc: __m512i, oz: *mut u64, oa: *mut u64, ob: *mut u64, oab: *mut u8 }
/// One addition: returns (sum, A word, B word, U(sum), U(A), U(B)).
#[inline(always)]
unsafe fn ca_add<const P: bool>(k: &Ca, x: u32, y: u32, ux: __m512i, uy: __m512i) -> (u32, u32, u32, __m512i, __m512i, __m512i) {
    unsafe {
        let s = x.wrapping_add(y);
        let c = x ^ y ^ s;
        let (xa, yb) = (x ^ c, y ^ c);
        if P {
            let uc = u_word(k.t, c);
            let ca = _mm512_maskz_mov_epi64(((xa >> 31) as u8).wrapping_neg(), k.e31);
            let cb = _mm512_maskz_mov_epi64(((yb >> 31) as u8).wrapping_neg(), k.e31);
            (s, xa & 0x7fff_ffff, yb & 0x7fff_ffff,
             _mm512_ternarylogic_epi64::<0x96>(ux, uy, uc), _mm512_ternarylogic_epi64::<0x96>(ux, uc, ca), _mm512_ternarylogic_epi64::<0x96>(uy, uc, cb))
        } else {
            let z = _mm512_setzero_si512();
            (s, xa & 0x7fff_ffff, yb & 0x7fff_ffff, z, z, z)
        }
    }
}
/// Emit one row from two additions (A0, B0, U(A0), U(B0)) and (A1, B1, ...).
#[inline(always)]
unsafe fn ca_row<const P: bool>(k: &Ca, e: &mut Em, a0: u32, b0: u32, ua0: __m512i, ub0: __m512i, a1: u32, b1: u32, ua1: __m512i, ub1: __m512i) {
    unsafe {
        let (a, b) = (a0 as u64 | (a1 as u64) << 32, b0 as u64 | (b1 as u64) << 32);
        *e.oz.add(e.r) = a & b; *e.oa.add(e.r) = a; *e.ob.add(e.r) = b;
        if P {
            let ua = _mm512_xor_si512(ua0, pi32(ua1));
            let ub = _mm512_xor_si512(ub0, pi32(ub1));
            let p = _mm512_gf2p8mul_epi8(ua, ub);
            let kk = e.r % 8;
            e.acc = _mm512_xor_si512(e.acc, _mm512_gf2p8mul_epi8(p, k.al[kk]));
            if kk == 7 { _mm512_storeu_si512(e.oab.add(64 * (e.r / 8)).cast(), e.acc); e.acc = _mm512_setzero_si512(); }
        }
        e.r += 1;
    }
}
#[inline(never)]
unsafe fn ca_group<const P: bool>(ws: &[Words], k: &Ca, oz: &mut [u64], oa: &mut [u64], ob: &mut [u64], oab: &mut [u8]) {
    unsafe {
        let mut e = Em { r: 0, acc: _mm512_setzero_si512(), oz: oz.as_mut_ptr(), oa: oa.as_mut_ptr(), ob: ob.as_mut_ptr(), oab: oab.as_mut_ptr() };
        let zero = _mm512_setzero_si512();
        let tw = |w: u32| if P { u_word(k.t, w) } else { zero };
        for w in ws {
            let mut s: [u32; 16] = [w[0], w[1], w[2], w[3], w[4], w[5], w[6], w[7], IV[0], IV[1], IV[2], IV[3], w[24], w[25], w[26], w[27]];
            let m: [u32; 16] = std::array::from_fn(|i| w[8 + i]);
            let mut us: [__m512i; 16] = std::array::from_fn(|i| if (8..12).contains(&i) { if P { k.uiv[i - 8] } else { zero } } else { tw(s[i]) });
            let um: [__m512i; 16] = std::array::from_fn(|i| tw(m[i]));
            for gi in 0..56 {
                let [ia, ib, ic, id] = G_LANES[gi % 8];
                let (jx, jy) = (SCHED[gi][0], SCHED[gi][1]);
                let (a, b, c, d) = (s[ia], s[ib], s[ic], s[id]);
                let (t0, xa0, xb0, ut0, ua0, ub0) = ca_add::<P>(k, a, b, us[ia], us[ib]);
                let (a1, xa1, xb1, ua1s, ua1, ub1) = ca_add::<P>(k, t0, m[jx], ut0, um[jx]);
                ca_row::<P>(k, &mut e, xa0, xb0, ua0, ub0, xa1, xb1, ua1, ub1);
                let d1 = (d ^ a1).rotate_right(16);
                let ud1 = if P { pi16(_mm512_xor_si512(us[id], ua1s)) } else { zero };
                let (c1, xa2, xb2, uc1, ua2, ub2) = ca_add::<P>(k, c, d1, us[ic], ud1);
                let b1 = (b ^ c1).rotate_right(12);
                let ub1w = tw(b1);
                let (t1, xa3, xb3, ut1, ua3, ub3) = ca_add::<P>(k, a1, b1, ua1s, ub1w);
                ca_row::<P>(k, &mut e, xa2, xb2, ua2, ub2, xa3, xb3, ua3, ub3);
                let (a2, xa4, xb4, ua2s, ua4, ub4) = ca_add::<P>(k, t1, m[jy], ut1, um[jy]);
                let d2 = (d1 ^ a2).rotate_right(8);
                let ud2 = tw(d2);
                let (c2, xa5, xb5, uc2, ua5, ub5) = ca_add::<P>(k, c1, d2, uc1, ud2);
                ca_row::<P>(k, &mut e, xa4, xb4, ua4, ub4, xa5, xb5, ua5, ub5);
                let b2 = (b1 ^ c2).rotate_right(7);
                s[ia] = a2; s[ib] = b2; s[ic] = c2; s[id] = d2;
                if P { us[ia] = ua2s; us[ib] = tw(b2); us[ic] = uc2; us[id] = ud2; }
            }
        }
        debug_assert_eq!(e.r, CA_ROWS);
    }
}
fn ca_ctx(t: &Tables) -> Ca {
    unsafe { Ca { t: t.data.as_ptr(), e31: u_word(t.data.as_ptr(), 1 << 31), uiv: std::array::from_fn(|i| u_word(t.data.as_ptr(), IV[i])), al: alphas() } }
}

// ------------------------------------------------------------------------------------------------------------------------------
fn random_words(n: usize, seed: u64) -> Vec<Words> {
    (0..n).into_par_iter().map(|i| {
        let mut s = seed ^ (i as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1;
        std::array::from_fn(|_| { s ^= s << 13; s ^= s >> 7; s ^= s << 17; s as u32 })
    }).collect()
}
fn median(v: &mut [f64]) -> f64 { v.sort_by(f64::total_cmp); v[v.len() / 2] }

fn check(n_groups: usize) {
    let t = Tables::new();
    let k = ca_ctx(&t);
    let al = unsafe { alphas() };
    let ws = random_words(32 * n_groups, 0xC0FFEE);
    let mut st = vec![0u64; 24 * LS];
    let (mut ref_win, mut cmp_rows, mut cmp_win) = (0usize, 0usize, 0usize);
    // Identities on random words (also implied by the window check below).
    let mut s = 0x1234_5678u32;
    for _ in 0..10_000 {
        s ^= s << 13; s ^= s >> 17; s ^= s << 5;
        let w = s;
        unsafe {
            let eq = |x: __m512i, y: __m512i| _mm512_cmpneq_epi64_mask(x, y) == 0;
            assert!(eq(u_word(k.t, w.rotate_right(16)), pi16(u_word(k.t, w))), "U(ror16) = pi16 U");
            let w1 = w.rotate_left(7);
            assert!(eq(u_row(k.t, w as u64 | (w1 as u64) << 32), _mm512_xor_si512(u_word(k.t, w), pi32(u_word(k.t, w1)))), "T64(W0||W1)");
            assert!(eq(u_word(k.t, w ^ w1), _mm512_xor_si512(u_word(k.t, w), u_word(k.t, w1))), "linearity");
            let x = w & 0x7fff_ffff;
            assert!(eq(u_word(k.t, x), _mm512_xor_si512(u_word(k.t, w), _mm512_maskz_mov_epi64(((w >> 31) as u8).wrapping_neg(), k.e31))), "bit31 correction");
        }
    }
    for gi in 0..n_groups {
        let g = &ws[32 * gi..32 * gi + 32];
        let (mut oz, mut oa, mut ob, mut oab) = (vec![0u64; 8 * CUR_ROWS], vec![0u64; 8 * CUR_ROWS], vec![0u64; 8 * CUR_ROWS], vec![0u8; 8 * CUR_WIN * 64]);
        unsafe { cur_group(g, &mut st, t.data.as_ptr(), &al, true, true, &mut oz, &mut oa, &mut ob, &mut oab); }
        for l in 0..8 {
            let r = cur_rows_ref(&g[4 * l..4 * l + 4]);
            assert_eq!(&oz[l * CUR_ROWS..(l + 1) * CUR_ROWS], &r[0][..], "cur z rows");
            assert_eq!(&oa[l * CUR_ROWS..(l + 1) * CUR_ROWS], &r[1][..], "cur a rows");
            assert_eq!(&ob[l * CUR_ROWS..(l + 1) * CUR_ROWS], &r[2][..], "cur b rows");
            cmp_rows += 3 * CUR_ROWS;
            // dense projection vs scalar reference on a few windows (last one has zero padding rows)
            for w in [0usize, 7, 40, CUR_WIN - 1] {
                let mut a = [0u64; 8]; let mut b = [0u64; 8];
                for kk in 0..8 { let r_ = 8 * w + kk; if r_ < CUR_ROWS { a[kk] = r[1][r_]; b[kk] = r[2][r_]; } }
                assert_eq!(&oab[(l * CUR_WIN + w) * 64..(l * CUR_WIN + w + 1) * 64], &window_ref(&t, &a, &b)[..], "cur window vs scalar");
                ref_win += 1;
            }
        }
        // al: aligned rows from the eight-lane generator, dense projection; must equal ca rows and ca projection
        let (mut lz, mut la, mut lb, mut lab) = (vec![0u64; 8 * CA_ROWS], vec![0u64; 8 * CA_ROWS], vec![0u64; 8 * CA_ROWS], vec![0u8; 8 * CA_WIN * 64]);
        unsafe { cur_group_g::<true>(g, &mut st, t.data.as_ptr(), &al, true, true, &mut lz, &mut la, &mut lb, &mut lab); }
        for q in 0..8 {
            let r = ca_rows_ref(&g[4 * q..4 * q + 4]);
            assert!(lz[q * CA_ROWS..(q + 1) * CA_ROWS] == r[0][..] && la[q * CA_ROWS..(q + 1) * CA_ROWS] == r[1][..] && lb[q * CA_ROWS..(q + 1) * CA_ROWS] == r[2][..], "al rows");
            let mut cab = vec![0u8; CA_WIN * 64]; let mut x = vec![0u64; 3 * CA_ROWS];
            let (z, rest) = x.split_at_mut(CA_ROWS); let (a, b) = rest.split_at_mut(CA_ROWS);
            unsafe { ca_group::<true>(&g[4 * q..4 * q + 4], &k, z, a, b, &mut cab); }
            assert_eq!(&lab[q * CA_WIN * 64..(q + 1) * CA_WIN * 64], &cab[..], "al dense projection vs ca transformed-state projection");
            cmp_rows += 3 * CA_ROWS;
        }
        // ca, eight groups of four
        for q in 0..8 {
            let g4 = &g[4 * q..4 * q + 4];
            let (mut cz, mut ca, mut cb, mut cab) = (vec![0u64; CA_ROWS], vec![0u64; CA_ROWS], vec![0u64; CA_ROWS], vec![0u8; CA_WIN * 64]);
            unsafe { ca_group::<true>(g4, &k, &mut cz, &mut ca, &mut cb, &mut cab); }
            let r = ca_rows_ref(g4);
            assert_eq!(cz, r[0], "ca z rows"); assert_eq!(ca, r[1], "ca a rows"); assert_eq!(cb, r[2], "ca b rows");
            cmp_rows += 3 * CA_ROWS;
            // Oracle: dense projection kernel on the explicit ca rows.
            let mut dense = vec![0u8; CA_WIN * 64];
            unsafe { project_dense(t.data.as_ptr(), &al, r[1].as_ptr(), r[2].as_ptr(), CA_WIN, dense.as_mut_ptr()); }
            assert_eq!(cab, dense, "ca transformed-state projection vs dense projection of the same rows");
            cmp_win += CA_WIN;
            for w in [0usize, 13, CA_WIN - 1] {
                assert_eq!(&cab[64 * w..64 * w + 64], &window_ref(&t, &r[1][8 * w..8 * w + 8], &r[2][8 * w..8 * w + 8])[..], "ca window vs scalar");
                ref_win += 1;
            }
            // gen-only variant writes the same rows
            let (mut gz, mut ga, mut gb, mut gab) = (vec![0u64; CA_ROWS], vec![0u64; CA_ROWS], vec![0u64; CA_ROWS], vec![0u8; CA_WIN * 64]);
            unsafe { ca_group::<false>(g4, &k, &mut gz, &mut ga, &mut gb, &mut gab); }
            assert!(gz == cz && ga == ca && gb == cb, "ca gen-only rows");
        }
    }
    println!("RESULT check: PASS compressions={} rows_compared={cmp_rows} ca_windows_vs_dense_oracle={cmp_win} windows_vs_scalar_reference={ref_win} identities=10000x4",
        32 * n_groups);
}

fn time(reps: usize, lg: usize) {
    let t = Tables::new();
    let k = ca_ctx(&t);
    let al = unsafe { alphas() };
    let n = 1usize << lg;
    assert!(n % 32 == 0);
    let ws = random_words(n, 0x5EED);
    let g4 = n / 4;
    let (mut cz, mut ca_, mut cb) = (vec![0u64; g4 * CUR_ROWS], vec![0u64; g4 * CUR_ROWS], vec![0u64; g4 * CUR_ROWS]);
    let mut cab = vec![0u8; g4 * CUR_WIN * 64];
    let (mut az, mut aa, mut ab) = (vec![0u64; g4 * CA_ROWS], vec![0u64; g4 * CA_ROWS], vec![0u64; g4 * CA_ROWS]);
    let mut aab = vec![0u8; g4 * CA_WIN * 64];
    println!("CARRY SCREEN compressions={n} threads={} reps={reps} cur rows/4 comps={CUR_ROWS} windows={CUR_WIN}; ca rows/4 comps={CA_ROWS} windows={CA_WIN}",
        rayon::current_num_threads());
    let tp = t.data.as_ptr() as usize;
    let kp = &k as *const Ca as usize;
    // "-nc": no copy-out of the z, a, b rows to the large arrays (cur: rows stay in staging; ca: rows go to a per-thread
    // L1/L2-resident scratch). Both still write the AB projection output to its large array.
    // "al": carry-aligned rows from the eight-lane generator, dense projection (alignment without transformed-state reuse).
    for variant in ["cur-gen", "cur-full", "ca-gen", "ca-full", "al-gen", "al-full", "cur-gen-nc", "cur-full-nc", "ca-gen-nc", "ca-full-nc", "al-gen-nc", "al-full-nc",
                    "cur-full", "ca-full", "al-full", "cur-full-nc", "ca-full-nc", "al-full-nc"] {
        let mut times = vec![];
        let proj = variant.contains("full");
        let copy = !variant.ends_with("-nc");
        for trial in 0..reps + 2 {
            let s = Instant::now();
            if variant.starts_with("cur") {
                let rows = 8 * CUR_ROWS;
                cz.par_chunks_mut(rows).zip(ca_.par_chunks_mut(rows)).zip(cb.par_chunks_mut(rows)).zip(cab.par_chunks_mut(8 * CUR_WIN * 64)).zip(ws.par_chunks(32))
                    .for_each_init(|| vec![0u64; 24 * LS], |st, ((((z, a), b), o), w)| unsafe {
                        cur_group(w, st, tp as *const u8, &al, proj, copy, z, a, b, o);
                    });
            } else if variant.starts_with("al") {
                let rows = 8 * CA_ROWS;
                az.par_chunks_mut(rows).zip(aa.par_chunks_mut(rows)).zip(ab.par_chunks_mut(rows)).zip(aab.par_chunks_mut(8 * CA_WIN * 64)).zip(ws.par_chunks(32))
                    .for_each_init(|| vec![0u64; 24 * LS], |st, ((((z, a), b), o), w)| unsafe {
                        cur_group_g::<true>(w, st, tp as *const u8, &al, proj, copy, z, a, b, o);
                    });
            } else if copy {
                az.par_chunks_mut(CA_ROWS).zip(aa.par_chunks_mut(CA_ROWS)).zip(ab.par_chunks_mut(CA_ROWS)).zip(aab.par_chunks_mut(CA_WIN * 64)).zip(ws.par_chunks(4))
                    .with_min_len(8)
                    .for_each(|((((z, a), b), o), w)| unsafe {
                        let k = &*(kp as *const Ca);
                        if proj { ca_group::<true>(w, k, z, a, b, o) } else { ca_group::<false>(w, k, z, a, b, o) }
                    });
            } else {
                aab.par_chunks_mut(CA_WIN * 64).zip(ws.par_chunks(4)).with_min_len(8)
                    .for_each_init(|| vec![0u64; 3 * CA_ROWS], |sc, (o, w)| unsafe {
                        let k = &*(kp as *const Ca);
                        let (z, rest) = sc.split_at_mut(CA_ROWS); let (a, b) = rest.split_at_mut(CA_ROWS);
                        if proj { ca_group::<true>(w, k, z, a, b, o) } else { ca_group::<false>(w, k, z, a, b, o) }
                    });
            }
            let e = s.elapsed().as_secs_f64() * 1e3;
            if trial >= 2 { times.push(e); }
        }
        let dig = |v: &[u8]| v.iter().step_by(4099).fold(0u64, |s, &x| s.wrapping_mul(131).wrapping_add(x as u64));
        println!("{variant:12} median_ms={:.3} min={:.3} max={:.3} ab_digest={:x}", median(&mut times.clone()), times.iter().cloned().fold(f64::MAX, f64::min), times.iter().cloned().fold(0.0, f64::max),
            if variant.starts_with("cur") { dig(&cab) } else { dig(&aab) });
        black_box((&cz, &az));
    }
}

fn main() {
    assert!(std::arch::is_x86_feature_detected!("avx512f") && std::arch::is_x86_feature_detected!("gfni"));
    let args: Vec<String> = std::env::args().collect();
    match args.get(1).map(String::as_str) {
        Some("check") => check(args.get(2).map(|x| x.parse().unwrap()).unwrap_or(64)),
        Some("time") => time(args.get(2).map(|x| x.parse().unwrap()).unwrap_or(7), args.get(3).map(|x| x.parse().unwrap()).unwrap_or(18)),
        _ => { eprintln!("usage: carry_screen check [groups] | time [reps] [lg_compressions]"); std::process::exit(2) }
    }
}
