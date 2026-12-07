//! AG skip, round-one suffix kernel (x86, AVX-512 VBMI + GFNI). EXPERIMENTAL (`~/zx6-agk`, Track 1 variant stream-nb-fused-def).
//! From the measured stage screen X86_TASKS/src/ag_screen.rs (`gfni` variant, equal to a bit-by-bit reference there).
//! Track 1 (X86_FULL/AG_KERNEL.md): streamed extension per byte position (unchecked matrix loads), output transposes of
//! both halves interleaved into F128x4 and accumulated with deferred reduction (one reduction per rayon chunk).
//! Input: packed a, b as u64 words; groups of 128 consecutive words (64 cells) with one weight w_g each.
//! Output: acc[t] = sum_g w_g * V_g[t], t < 158, V_g[t] bit j = suffix bit t of the AG product of word pair j of group g.
use flock_core::field::F128;
use rayon::prelude::*;
pub const NS: usize = 158;
const GW: usize = 128;
pub const R: [u64; 222] = [
    0x0000000000000001, 0x0000000000000002, 0x0000000000000004, 0x0000000000000008,
    0x0000000000000010, 0x0000000000000020, 0x0000000000000040, 0x0000000000000080,
    0x0000000000000100, 0x0000000000000200, 0x0000000000000400, 0x0000000000000800,
    0x0000000000001000, 0x0000000000002000, 0x0000000000004000, 0x0000000000008000,
    0x0000000000010000, 0x0000000000020000, 0x0000000000040000, 0x0000000000080000,
    0x0000000000100000, 0x0000000000200000, 0x0000000000400000, 0x0000000000800000,
    0x0000000001000000, 0x0000000002000000, 0x0000000004000000, 0x0000000008000000,
    0x0000000010000000, 0x0000000020000000, 0x0000000040000000, 0x0000000080000000,
    0x0000000100000000, 0x0000000200000000, 0x0000000400000000, 0x0000000800000000,
    0x0000001000000000, 0x0000002000000000, 0x0000004000000000, 0x0000008000000000,
    0x0000010000000000, 0x0000020000000000, 0x0000040000000000, 0x0000080000000000,
    0x0000100000000000, 0x0000200000000000, 0x0000400000000000, 0x0000800000000000,
    0x0001000000000000, 0x0002000000000000, 0x0004000000000000, 0x0008000000000000,
    0x0010000000000000, 0x0020000000000000, 0x0040000000000000, 0x0080000000000000,
    0x0100000000000000, 0x0200000000000000, 0x0400000000000000, 0x0800000000000000,
    0x1000000000000000, 0x2000000000000000, 0x4000000000000000, 0x8000000000000000,
    0x12524642a1f3a14e, 0x76d50d084b8d65ee, 0xf73d75bcaf36d76f, 0x9e68e02699537209,
    0x5b083dc890e78433, 0x845267390dbb374e, 0xa0e0dc4e833cdf6a, 0xa8519d5bc0472d03,
    0xa0acf147ed3c1bfe, 0xdf039dead59a9e8a, 0x987786f8322bd66e, 0xc9ac91b7e43a7d61,
    0x9e819bcd70937a1a, 0xded2c75fe805f35e, 0xcdeef1cb20a34f7f, 0xe0698a169dd8aef4,
    0x4ce510edee796eb6, 0x0834fea9c96429a8, 0x615bfe59c00b20a8, 0xd3ea80e42779f7d9,
    0x2af4458b9968197a, 0xa11a58ff114a6e97, 0xb1ef586886b5eb80, 0xdcf4bc14a098707c,
    0xedb536fd0b3cd73d, 0x4d83336da2f9e2fb, 0x6b133635c6959d70, 0x133e284ebe8716ad,
    0xbe8003e902d833ad, 0xc1759c715c484043, 0x814fff25a2273c92, 0x57d0f51b36d2dae9,
    0xa00d02a7322f1544, 0x09579bfe54ba8321, 0xeb8f2adfd0ce6866, 0x4dd54c89b9ab01f3,
    0x7da702e38c58bf99, 0xe61f7a5ac52577c6, 0x5c2629f1071031ed, 0x323e0eb2d1cda61d,
    0x99f2bb0469231fcf, 0xf18a308183a1d7a0, 0x6815a0888aa7be39, 0xc06127c29cd685aa,
    0x2707e4c29c8c042b, 0x4eaebda759196db2, 0xbb6182abcfbf321d, 0x868f6047e3545027,
    0x6ae400a5608a8541, 0xc430e42549972282, 0x667ec05ca01f4021, 0xc948c5ff05d9491b,
    0x3ef9d2545d6235a6, 0xc205e268019e3a95, 0x3d931d0808f85563, 0x27952b33fa0449b1,
    0x65b8e998c9701e6e, 0x6d0a9782d60bdc38, 0x2d0a0bbc8bf1a32c, 0x80edd00cfe20cb2f,
    0xb3397a82c7f42362, 0xe88d31f77d791732, 0x09f3492c5934554c, 0xbaa01582319d2304,
    0x03db7670a07f1021, 0x89d745db5b46f639, 0x5eac57a07c612ebd, 0xadac949c20aeddbd,
    0x9be41f7e62f1d7f5, 0xed1b201a9af701e1, 0xe300aecfd92c3611, 0xdb7d13d6399bc787,
    0x2df0d02c8fa1f3a5, 0x20d102c0fc499d63, 0xd027f4a9334f6d6c, 0x72fcdce5baadf65f,
    0x21b70e20c2b35595, 0xcb4208173fb386b4, 0x5ca91fcb8c914ed4, 0x27b801b0fbbcc50a,
    0xd81bfbb8ce5d105f, 0xdfa5896d8126e1f9, 0x327438bcc5cd6321, 0x953040397fb36772,
    0xdf000d3705349a14, 0xff5a57f937a4169a, 0x08b1b9234b16def5, 0x742e29bedc4368b1,
    0xc0cb49fcd8e51702, 0x7f671651bf70618a, 0x1f0789384f86678a, 0xdd1597db9c6efa4c,
    0x3d25320de597b515, 0x4eef040fe23e0032, 0x62ecf4924f6d4fdf, 0x7def0bfcee02333e,
    0xf5af4d40073e9fbf, 0x1424caaee5457134, 0x92213aafbdd3022a, 0x0ee403ffe425f8ef,
    0xb5b81d8830b58f8f, 0x35e47dda582fc938, 0x08a5af5377cecd9d, 0xfdc5006a179da1fd,
    0xf25bcb8f51f204f7, 0x11fea142cfad88b5, 0xb5b68c5419d313e0, 0x52ae584f64076e04,
    0xfd98086eb364e58f, 0x3d9bc752bc97eab3, 0xc83bfeae2a37bc83, 0xb1c732c58e31a55b,
    0x4cd4edf2ebdd6492, 0x5d9ca5dc5aaabad6, 0xaa7144ff2f877d26, 0xd3428b6424426402,
    0x424e4795fdc524a7, 0xf77287015acccd4f, 0xe421d89c5d05e198, 0x871b1dc0a700e792,
    0x339427131bbcdece, 0x4fc7448e83da674a, 0x71d6c062cc9d3c26, 0x693e1bb641767d0d,
    0x5875f6cc2ab99d91, 0x6664282f56920f57, 0x9a548e2cf05450f1, 0x5dda30c643e0a2a8,
    0x430dfb71df88cb91, 0x3391a8ef4bdd82d5, 0xc0a1f1ec1274247c, 0x874cd067c999a0a2,
    0x81b573527709cf3d, 0x70a85e8e5be1a207, 0xdfa2c2216182316b, 0xbeb61962446c5a58,
    0xc10e9d506eb47847, 0x3ef1916f3177b848, 0x93d94c7028ff4c7b, 0x6efb6e6fab271242,
    0x24cb1f1f4421103c, 0xe708e3d01421dff0, 0x001094023f6c6b18, 0x64ab1c48d92d6047,
    0x24b70eb317efa9cb, 0x422268e52d75c092, 0x924df2bbb61fb08f, 0x22de9e252179c63b,
    0x023938a6cdcedf51, 0x96b270e3788c28fd, 0x0bf6a7aa6d0e4f34, 0x4d39a4fe99c4a623,
    0x70f67229ae1f5434, 0x8744ccf04268a59e, 0xd141395fb76b5f62, 0x6a53242b6fb6e88c,
    0xe155882d033de134, 0x2aedc3a41a2c1a07,
];
/// MATS[(t-1) * 64 + r * 8 + k]: 8x8 GF(2) block mapping input byte k of a word to output byte r of u_t,
/// in the gf2p8affine layout (output bit kk is taken from matrix byte 7 - kk).
fn gfni_mats() -> Vec<u64> {
    let mut m = vec![0u64; 3 * 64];
    for t in 1..4 { for r in 0..8 { for k in 0..8 {
        let mut q = 0u64;
        for kk in 0..8 {
            let row = 64 * t + 8 * r + kk;
            let byte = if row < 222 && !(t == 3 && 8 * r + kk >= 30) { (R[row] >> (8 * k)) & 0xFF } else { 0 };
            q |= byte << (8 * (7 - kk));
        }
        m[(t - 1) * 64 + r * 8 + k] = q;
    } } }
    m
}
#[cfg(target_arch = "x86_64")]
mod g {
    use core::arch::x86_64::*;
    pub struct K { pub perm_in: __m512i, pub s1a: __m512i, pub s1b: __m512i, pub s2a: __m512i, pub s2b: __m512i,
                   pub s3a: __m512i, pub s3b: __m512i, pub eye: __m512i, pub perm_out: __m512i, pub m: Vec<__m512i> }
    impl K {
        pub fn new(mats: &[u64]) -> Self { unsafe {
            let mut pin = [0u8; 64]; let mut pout = [0u8; 64];
            for k in 0..8 { for c in 0..8 { pin[8 * k + c] = (8 * (7 - c) + k) as u8; pout[8 * k + c] = (8 * c + k) as u8; } }
            let v8 = |x: [i64; 8]| _mm512_loadu_epi64(x.as_ptr());
            let eye = _mm512_set1_epi64(0x8040201008040201u64 as i64);
            Self {
                perm_in: _mm512_loadu_epi64(pin.as_ptr().cast()), perm_out: _mm512_loadu_epi64(pout.as_ptr().cast()),
                s1a: v8([0, 8, 1, 9, 2, 10, 3, 11]), s1b: v8([4, 12, 5, 13, 6, 14, 7, 15]),
                s2a: v8([0, 1, 8, 9, 2, 3, 10, 11]), s2b: v8([4, 5, 12, 13, 6, 7, 14, 15]),
                s3a: v8([0, 1, 2, 3, 8, 9, 10, 11]), s3b: v8([4, 5, 6, 7, 12, 13, 14, 15]),
                eye, m: mats.iter().map(|&q| _mm512_set1_epi64(q as i64)).collect(),
            }
        } }
    }
    /// 64 words -> 8 byte planes: z[k] byte (8i + c) = byte k of word 8i + 7 - c.
    #[inline(always)]
    pub unsafe fn planes(k: &K, p: *const u64) -> [__m512i; 8] { unsafe {
        let t: [__m512i; 8] = core::array::from_fn(|i| _mm512_permutexvar_epi8(k.perm_in, _mm512_loadu_epi64(p.add(8 * i).cast())));
        let mut u = [_mm512_setzero_si512(); 8];
        for q in 0..4 { u[2 * q] = _mm512_permutex2var_epi64(t[2 * q], k.s1a, t[2 * q + 1]); u[2 * q + 1] = _mm512_permutex2var_epi64(t[2 * q], k.s1b, t[2 * q + 1]); }
        // u[2q] holds k = 0..3 of rows 2q, 2q+1; u[2q+1] holds k = 4..7
        let mut v = [_mm512_setzero_si512(); 8];
        for h in 0..2 { for q in 0..2 {
            let (x, y) = (u[4 * q + h], u[4 * q + 2 + h]);
            v[4 * h + 2 * q] = _mm512_permutex2var_epi64(x, k.s2a, y);      // k = 4h + 0, 1 of rows 4q..4q+3
            v[4 * h + 2 * q + 1] = _mm512_permutex2var_epi64(x, k.s2b, y);  // k = 4h + 2, 3
        } }
        let mut z = [_mm512_setzero_si512(); 8];
        for h in 0..2 { for j in 0..2 {
            let (x, y) = (v[4 * h + j], v[4 * h + 2 + j]);
            z[4 * h + 2 * j] = _mm512_permutex2var_epi64(x, k.s3a, y);
            z[4 * h + 2 * j + 1] = _mm512_permutex2var_epi64(x, k.s3b, y);
        } }
        z
    } }
    /// One extension byte r of u_{t+1} (t = 0, 1, 2) from the 8 byte planes: 8 affines, 7 XORs (two chains).
    #[inline(always)]
    unsafe fn ext1(k: &K, z: &[__m512i; 8], t: usize, r: usize) -> __m512i { unsafe {
        let m = k.m.as_ptr().add(t * 64 + r * 8);
        let mut x0 = _mm512_gf2p8affine_epi64_epi8::<0>(z[0], *m);
        let mut x1 = _mm512_gf2p8affine_epi64_epi8::<0>(z[1], *m.add(1));
        for j in (2..8).step_by(2) {
            x0 = _mm512_xor_si512(x0, _mm512_gf2p8affine_epi64_epi8::<0>(z[j], *m.add(j)));
            x1 = _mm512_xor_si512(x1, _mm512_gf2p8affine_epi64_epi8::<0>(z[j + 1], *m.add(j + 1)));
        }
        _mm512_xor_si512(x0, x1)
    } }
    #[inline(always)]
    fn and(x: __m512i, y: __m512i) -> __m512i { unsafe { _mm512_and_si512(x, y) } }
    #[inline(always)]
    fn xor(x: __m512i, y: __m512i) -> __m512i { unsafe { _mm512_xor_si512(x, y) } }
    /// product byte -> 8 suffix slices (qword i = slice 8o + i, bit m = word m)
    #[inline(always)]
    unsafe fn tr(k: &K, q: __m512i) -> __m512i { unsafe { _mm512_permutexvar_epi8(k.perm_out, _mm512_gf2p8affine_epi64_epi8::<0>(k.eye, q)) } }
    /// 64 words of a and b -> out[s] = 64-bit slice of suffix bit s (bit m = word m), s < 160. Streaming: per byte position
    /// r, only the 4-6 extension bytes it needs are computed and its 2-3 product bytes are emitted immediately.
    #[inline(always)]
    pub unsafe fn half(k: &K, a: *const u64, b: *const u64, out: *mut u64) { unsafe {
        let (za, zb) = (planes(k, a), planes(k, b));
        let m30 = _mm512_set1_epi8(0x3F);
        for r in 0..8 {
            let (a1, b1) = (ext1(k, &za, 0, r), ext1(k, &zb, 0, r));
            _mm512_storeu_epi64(out.add(8 * r).cast(), tr(k, xor(and(za[r], b1), and(a1, zb[r]))));
            let (a2, b2) = (ext1(k, &za, 1, r), ext1(k, &zb, 1, r));
            _mm512_storeu_epi64(out.add(8 * (8 + r)).cast(), tr(k, xor(xor(and(za[r], b2), and(a1, b1)), and(a2, zb[r]))));
            if r < 4 {
                let (a3, b3) = (ext1(k, &za, 2, r), ext1(k, &zb, 2, r));
                let x = xor(xor(and(za[r], b3), and(a1, b2)), xor(and(a2, b1), and(a3, zb[r])));
                _mm512_storeu_epi64(out.add(8 * (16 + r)).cast(), tr(k, if r == 3 { and(x, m30) } else { x }));
            }
        }
    } }
    /// Carry-save screen (T1, Gate C): `half` plus the 64 PREFIX slices (a AND b) at qwords 160..224 (slice s = bit s of a_m & b_m,
    /// bit m = word m). Same body as `half`; the prefix bytes are the plain products of the byte planes.
    #[inline(always)]
    pub unsafe fn half_pre(k: &K, a: *const u64, b: *const u64, out: *mut u64) { unsafe {
        let (za, zb) = (planes(k, a), planes(k, b));
        let m30 = _mm512_set1_epi8(0x3F);
        for r in 0..8 {
            _mm512_storeu_epi64(out.add(8 * (20 + r)).cast(), tr(k, and(za[r], zb[r])));
            let (a1, b1) = (ext1(k, &za, 0, r), ext1(k, &zb, 0, r));
            _mm512_storeu_epi64(out.add(8 * r).cast(), tr(k, xor(and(za[r], b1), and(a1, zb[r]))));
            let (a2, b2) = (ext1(k, &za, 1, r), ext1(k, &zb, 1, r));
            _mm512_storeu_epi64(out.add(8 * (8 + r)).cast(), tr(k, xor(xor(and(za[r], b2), and(a1, b1)), and(a2, zb[r]))));
            if r < 4 {
                let (a3, b3) = (ext1(k, &za, 2, r), ext1(k, &zb, 2, r));
                let x = xor(xor(and(za[r], b3), and(a1, b2)), xor(and(a2, b1), and(a3, zb[r])));
                _mm512_storeu_epi64(out.add(8 * (16 + r)).cast(), tr(k, if r == 3 { and(x, m30) } else { x }));
            }
        }
    } }
    /// 16 byte planes (64 bytes each) -> 16 registers of four 16-byte lanes; lane (r, l) holds bytes Y_0..Y_15 of one plane
    /// position (which one: `rand_lane_map`, found by a pattern at start-up and checked).
    #[inline(always)]
    pub unsafe fn transpose16(y: &[__m512i; 16]) -> [__m512i; 16] { unsafe {
        let z = _mm512_setzero_si512();
        let mut a = [z; 16];
        for p in 0..8 { a[2 * p] = _mm512_unpacklo_epi8(y[2 * p], y[2 * p + 1]); a[2 * p + 1] = _mm512_unpackhi_epi8(y[2 * p], y[2 * p + 1]); }
        let mut b = [z; 16];
        for p in 0..4 { for h in 0..2 { let (x, w) = (a[4 * p + h], a[4 * p + 2 + h]); b[4 * p + 2 * h] = _mm512_unpacklo_epi16(x, w); b[4 * p + 2 * h + 1] = _mm512_unpackhi_epi16(x, w); } }
        let mut c = [z; 16];
        for p in 0..2 { for h in 0..4 { let (x, w) = (b[8 * p + h], b[8 * p + 4 + h]); c[8 * p + 2 * h] = _mm512_unpacklo_epi32(x, w); c[8 * p + 2 * h + 1] = _mm512_unpackhi_epi32(x, w); } }
        let mut d = [z; 16];
        for h in 0..8 { let (x, w) = (c[h], c[8 + h]); d[2 * h] = _mm512_unpacklo_epi64(x, w); d[2 * h + 1] = _mm512_unpackhi_epi64(x, w); }
        d
    } }
    /// Random-point group: prefix + suffix slices of 128 words (hb: 2 x 256 qwords, entries 224..256 of each half stay zero),
    /// mapped by the F2-linear L (256 GFNI matrices mats[i * 16 + k]: input byte k -> output byte i), times w, accumulated
    /// unreduced into acc[2 * (16 ch + r)] (lo) / acc[2 * (16 ch + r) + 1] (hi), ch = 64-slice chunk, r = transposed register.
    #[inline(always)]
    pub unsafe fn group_rand<const PRE: bool>(k: &K, mats: &[__m512i], a: *const u64, b: *const u64, w: F128, hb: *mut u64, acc: *mut __m512i) { unsafe {
        // PRE = false (repair): suffix only (160 slices, 3 chunks); the 64 prefix values come from the folded W' vector instead
        if PRE { half_pre(k, a, b, hb); half_pre(k, a.add(64), b.add(64), hb.add(256)); } else { half(k, a, b, hb); half(k, a.add(64), b.add(64), hb.add(256)); }
        let t = _mm512_broadcast_i32x4(_mm_set_epi64x(w.hi as i64, w.lo as i64));
        let t64 = ghash_shift64_x4(t);
        let m = mats.as_ptr();
        for ch in 0..(if PRE { 4 } else { 3 }) {
            let xl = planes(k, hb.add(64 * ch));
            let xh = planes(k, hb.add(256 + 64 * ch));
            let mut y = [_mm512_setzero_si512(); 16];
            for i in 0..16 {
                let mi = m.add(16 * i);
                let mut s0 = _mm512_gf2p8affine_epi64_epi8::<0>(xl[0], *mi);
                let mut s1 = _mm512_gf2p8affine_epi64_epi8::<0>(xl[1], *mi.add(1));
                for j in (2..8).step_by(2) {
                    s0 = _mm512_xor_si512(s0, _mm512_gf2p8affine_epi64_epi8::<0>(xl[j], *mi.add(j)));
                    s1 = _mm512_xor_si512(s1, _mm512_gf2p8affine_epi64_epi8::<0>(xl[j + 1], *mi.add(j + 1)));
                }
                for j in (0..8).step_by(2) {
                    s0 = _mm512_xor_si512(s0, _mm512_gf2p8affine_epi64_epi8::<0>(xh[j], *mi.add(8 + j)));
                    s1 = _mm512_xor_si512(s1, _mm512_gf2p8affine_epi64_epi8::<0>(xh[j + 1], *mi.add(9 + j)));
                }
                y[i] = _mm512_xor_si512(s0, s1);
            }
            let v = transpose16(&y);
            for r in 0..16 {
                let i = 16 * ch + r;
                let lo = _mm512_xor_si512(_mm512_clmulepi64_epi128::<0x00>(v[r], t), _mm512_clmulepi64_epi128::<0x01>(v[r], t64));
                let hi = _mm512_xor_si512(_mm512_clmulepi64_epi128::<0x10>(v[r], t), _mm512_clmulepi64_epi128::<0x11>(v[r], t64));
                *acc.add(2 * i) = _mm512_xor_si512(*acc.add(2 * i), lo);
                *acc.add(2 * i + 1) = _mm512_xor_si512(*acc.add(2 * i + 1), hi);
            }
        }
    } }
    /// Trimmed suffix-only group (repair): chunks 0, 1 as in `group_rand`; the last 32 slices (128..160) of BOTH halves share
    /// one plane set (lanes 0-3: half 0, lanes 4-7: half 1) with per-lane matrices `mix[i * 8 + k]` (M_(i,k) | M_(i,8+k)),
    /// so the last chunk costs 128 affines instead of 256. Its 32 results sit in lanes 0-3 (positions 0..32).
    #[inline(always)]
    pub unsafe fn group_rand_trim(k: &K, mats: &[__m512i], mix: &[__m512i], a: *const u64, b: *const u64, w: F128, hb: *mut u64, acc: *mut __m512i) { unsafe {
        half(k, a, b, hb); half(k, a.add(64), b.add(64), hb.add(256));
        let t = _mm512_broadcast_i32x4(_mm_set_epi64x(w.hi as i64, w.lo as i64));
        let t64 = ghash_shift64_x4(t);
        let m = mats.as_ptr();
        let mut tmp = [0u64; 64];
        for ch in 0..3 {
            let mut y = [_mm512_setzero_si512(); 16];
            if ch < 2 {
                let xl = planes(k, hb.add(64 * ch));
                let xh = planes(k, hb.add(256 + 64 * ch));
                for i in 0..16 {
                    let mi = m.add(16 * i);
                    let mut s0 = _mm512_gf2p8affine_epi64_epi8::<0>(xl[0], *mi);
                    let mut s1 = _mm512_gf2p8affine_epi64_epi8::<0>(xl[1], *mi.add(1));
                    for j in (2..8).step_by(2) {
                        s0 = _mm512_xor_si512(s0, _mm512_gf2p8affine_epi64_epi8::<0>(xl[j], *mi.add(j)));
                        s1 = _mm512_xor_si512(s1, _mm512_gf2p8affine_epi64_epi8::<0>(xl[j + 1], *mi.add(j + 1)));
                    }
                    for j in (0..8).step_by(2) {
                        s0 = _mm512_xor_si512(s0, _mm512_gf2p8affine_epi64_epi8::<0>(xh[j], *mi.add(8 + j)));
                        s1 = _mm512_xor_si512(s1, _mm512_gf2p8affine_epi64_epi8::<0>(xh[j + 1], *mi.add(9 + j)));
                    }
                    y[i] = _mm512_xor_si512(s0, s1);
                }
            } else {
                core::ptr::copy_nonoverlapping(hb.add(128), tmp.as_mut_ptr(), 32);
                core::ptr::copy_nonoverlapping(hb.add(256 + 128), tmp.as_mut_ptr().add(32), 32);
                let xm = planes(k, tmp.as_ptr());
                let mm = mix.as_ptr();
                for i in 0..16 {
                    let mi = mm.add(8 * i);
                    let mut s0 = _mm512_gf2p8affine_epi64_epi8::<0>(xm[0], *mi);
                    let mut s1 = _mm512_gf2p8affine_epi64_epi8::<0>(xm[1], *mi.add(1));
                    for j in (2..8).step_by(2) {
                        s0 = _mm512_xor_si512(s0, _mm512_gf2p8affine_epi64_epi8::<0>(xm[j], *mi.add(j)));
                        s1 = _mm512_xor_si512(s1, _mm512_gf2p8affine_epi64_epi8::<0>(xm[j + 1], *mi.add(j + 1)));
                    }
                    let yy = _mm512_xor_si512(s0, s1);
                    // lanes 0-3 (half 0 part) + lanes 4-7 (half 1 part) of the same slices
                    y[i] = _mm512_maskz_xor_epi64(0x0F, yy, _mm512_shuffle_i64x2::<0b01_00_11_10>(yy, yy));
                }
            }
            let v = transpose16(&y);
            for r in 0..16 {
                let i = 16 * ch + r;
                let lo = _mm512_xor_si512(_mm512_clmulepi64_epi128::<0x00>(v[r], t), _mm512_clmulepi64_epi128::<0x01>(v[r], t64));
                let hi = _mm512_xor_si512(_mm512_clmulepi64_epi128::<0x10>(v[r], t), _mm512_clmulepi64_epi128::<0x11>(v[r], t64));
                *acc.add(2 * i) = _mm512_xor_si512(*acc.add(2 * i), lo);
                *acc.add(2 * i + 1) = _mm512_xor_si512(*acc.add(2 * i + 1), hi);
            }
        }
    } }
    pub unsafe fn reduce_pair(lo: __m512i, hi: __m512i) -> [F128; 4] { unsafe {
        let r = ghash_reduce_acc_x4(lo, hi, _mm512_setzero_si512());
        let mut q = [0u64; 8];
        _mm512_storeu_epi64(q.as_mut_ptr().cast(), r);
        core::array::from_fn(|l| F128 { lo: q[2 * l], hi: q[2 * l + 1] })
    } }
    use flock_core::field::F128;
    use flock_core::field::gf2_128::x86_64::{ghash_shift64_x4, ghash_reduce_acc_x4};
    /// Accumulator: [lo; 40] then [hi; 40]. Zmm i = 2o + j holds slots 8o + j + {0, 2, 4, 6} as F128x4, unreduced split
    /// product v.lo * w + v.hi * (w x^64) (reduction is linear: applied once in `finish`). Slots 158, 159 stay zero.
    pub const Z: usize = 40;
    #[inline(always)]
    pub unsafe fn group(k: &K, a: *const u64, b: *const u64, w: F128, acc: *mut __m512i) { unsafe {
        let mut hb = [_mm512_setzero_si512(); 40];
        let hp = hb.as_mut_ptr() as *mut u64;
        half(k, a, b, hp); half(k, a.add(64), b.add(64), hp.add(160));
        let t = _mm512_broadcast_i32x4(_mm_set_epi64x(w.hi as i64, w.lo as i64));
        let t64 = ghash_shift64_x4(t);
        for o in 0..20 {
            let (x, y) = (hb[o], hb[20 + o]);
            for (j, v) in [_mm512_unpacklo_epi64(x, y), _mm512_unpackhi_epi64(x, y)].into_iter().enumerate() {
                let i = 2 * o + j;
                let lo = _mm512_xor_si512(_mm512_clmulepi64_epi128::<0x00>(v, t), _mm512_clmulepi64_epi128::<0x01>(v, t64));
                let hi = _mm512_xor_si512(_mm512_clmulepi64_epi128::<0x10>(v, t), _mm512_clmulepi64_epi128::<0x11>(v, t64));
                *acc.add(i) = _mm512_xor_si512(*acc.add(i), lo);
                *acc.add(Z + i) = _mm512_xor_si512(*acc.add(Z + i), hi);
            }
        }
    } }
    /// acc -> 158 F128 in slot order.
    pub unsafe fn finish(acc: &[__m512i]) -> Vec<F128> { unsafe {
        let mut out = vec![F128::ZERO; 160];
        for i in 0..Z {
            let r = ghash_reduce_acc_x4(acc[i], acc[Z + i], _mm512_setzero_si512());
            let mut q = [0u64; 8];
            _mm512_storeu_epi64(q.as_mut_ptr().cast(), r);
            let (o, j) = (i / 2, i % 2);
            for l in 0..4 { out[8 * o + 2 * l + j] = F128 { lo: q[2 * l], hi: q[2 * l + 1] }; }
        }
        out.truncate(super::NS);
        out
    } }
}

#[inline(always)]
fn fx(x: F128, y: F128) -> F128 { F128 { lo: x.lo ^ y.lo, hi: x.hi ^ y.hi } }
fn kconst() -> &'static g::K {
    static K: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
    let p = *K.get_or_init(|| Box::into_raw(Box::new(g::K::new(&gfni_mats()))) as usize);
    unsafe { &*(p as *const g::K) }
}
#[derive(Clone, Copy)]
#[repr(C, align(64))]
struct Acc([core::arch::x86_64::__m512i; 2 * g::Z]);
/// `a`, `b`: at least 128 * w.len() words each. Groups with a zero weight are still processed (weights are random).
pub fn ag_suffix(a: &[u64], b: &[u64], w: &[F128]) -> Vec<F128> {
    use core::arch::x86_64::*;
    let k = kconst();
    assert!(a.len() >= GW * w.len() && b.len() >= GW * w.len());
    let zero = || Box::new(Acc(unsafe { [_mm512_setzero_si512(); 2 * g::Z] }));
    let r = (0..w.len()).into_par_iter().with_min_len(64).fold(zero,
        |mut acc, gi| {
            // SAFETY: gi < w.len(), so words gi * GW .. (gi + 1) * GW of a and b are in bounds (asserted above)
            unsafe { g::group(k, a.as_ptr().add(gi * GW), b.as_ptr().add(gi * GW), w[gi], acc.0.as_mut_ptr()); }
            acc
        }).reduce(zero, |mut x, y| { for i in 0..2 * g::Z { x.0[i] = unsafe { _mm512_xor_si512(x.0[i], y.0[i]) }; } x });
    unsafe { g::finish(&r.0) }
}
/// Scalar reference for checks: the same sum from the bit-by-bit product.
pub fn ag_suffix_ref(a: &[u64], b: &[u64], w: &[F128], prod: impl Fn(u64, u64) -> [u64; 3]) -> Vec<F128> {
    let mut acc = vec![F128::ZERO; NS];
    for gi in 0..w.len() {
        let ps: Vec<[u64; 3]> = (0..GW).map(|j| prod(a[gi * GW + j], b[gi * GW + j])).collect();
        for t in 0..NS {
            let mut v = F128::ZERO;
            for j in 0..GW { if (ps[j][t / 64] >> (t % 64)) & 1 == 1 { if j < 64 { v.lo |= 1 << j } else { v.hi |= 1 << (j - 64) } } }
            acc[t] = fx(acc[t], w[gi] * v);
        }
    }
    acc
}

// -------------------------------------------------------------------------------------------------------------------------------
// Carry-save screen (Round 5 T1 Gate C): the W' layer's round one at a VERIFIER-RANDOM point. The claim point has random
// coordinates on G bits 6..12 (no AG pins are possible there), so the in-group weight of word j is an arbitrary om[j] and a
// group's slice V is mapped by the F2-linear L(V) = sum_j bit_j(V) om[j] before the group weight. The prefix (a AND b) is part
// of the message because the claim is not zero. Output t < 64: prefix node t; t >= 64: suffix slot t - 64 (222 values).
pub const NFULL: usize = 222;
fn lin_tables(om: &[F128]) -> Vec<F128> {
    assert_eq!(om.len(), 128);
    let mut tab = vec![F128::ZERO; 16 * 256];
    for p in 0..16 { for v in 1..256usize { let low = v.trailing_zeros() as usize; tab[p * 256 + v] = fx(tab[p * 256 + (v & (v - 1))], om[8 * p + low]); } }
    tab
}
#[inline(always)]
fn lin_apply(tab: &[F128], lo: u64, hi: u64) -> F128 {
    let (mut x, mut y) = (F128::ZERO, F128::ZERO);
    for p in 0..8 {
        x = fx(x, unsafe { *tab.get_unchecked(p * 256 + ((lo >> (8 * p)) & 255) as usize) });
        y = fx(y, unsafe { *tab.get_unchecked((8 + p) * 256 + ((hi >> (8 * p)) & 255) as usize) });
    }
    fx(x, y)
}
pub fn ag_full_rand(a: &[u64], b: &[u64], w: &[F128], om: &[F128]) -> Vec<F128> {
    use flock_core::field::F256Unreduced;
    let k = kconst();
    assert!(a.len() >= GW * w.len() && b.len() >= GW * w.len());
    let tab = lin_tables(om);
    let zero = || vec![F256Unreduced::ZERO; NFULL];
    let r = (0..w.len()).into_par_iter().with_min_len(64).fold(zero, |mut acc, gi| {
        let mut hb = [0u64; 2 * 224];
        // SAFETY: as in ag_suffix; hb holds 224 qwords per half
        unsafe {
            g::half_pre(k, a.as_ptr().add(gi * GW), b.as_ptr().add(gi * GW), hb.as_mut_ptr());
            g::half_pre(k, a.as_ptr().add(gi * GW + 64), b.as_ptr().add(gi * GW + 64), hb.as_mut_ptr().add(224));
        }
        let wg = w[gi];
        for t in 0..NFULL {
            let src = if t < 64 { 160 + t } else { t - 64 };
            let v = lin_apply(&tab, hb[src], hb[224 + src]);
            acc[t] ^= v.mul_unreduced(wg);
        }
        acc
    }).reduce(zero, |mut x, y| { for i in 0..NFULL { x[i] ^= y[i]; } x });
    r.into_iter().map(|x| x.reduce()).collect()
}
/// Scalar reference of `ag_full_rand` from the bit-by-bit product.
pub fn ag_full_rand_ref(a: &[u64], b: &[u64], w: &[F128], om: &[F128], prod: impl Fn(u64, u64) -> [u64; 3]) -> Vec<F128> {
    let mut acc = vec![F128::ZERO; NFULL];
    for gi in 0..w.len() {
        let ws: Vec<(u64, [u64; 3])> = (0..GW).map(|j| (a[gi * GW + j] & b[gi * GW + j], prod(a[gi * GW + j], b[gi * GW + j]))).collect();
        for t in 0..NFULL {
            let mut v = F128::ZERO;
            for j in 0..GW {
                let bitv = if t < 64 { (ws[j].0 >> t) & 1 } else { let s = t - 64; (ws[j].1[s / 64] >> (s % 64)) & 1 };
                if bitv == 1 { v = fx(v, om[j]); }
            }
            acc[t] = fx(acc[t], w[gi] * v);
        }
    }
    acc
}

/// GFNI matrices of L: mats[i * 16 + k] maps input byte k (words 8k..8k+7) to output byte i (bits 8i..8i+7), gf2p8affine layout.
fn rand_mats(om: &[F128]) -> Vec<core::arch::x86_64::__m512i> {
    use core::arch::x86_64::*;
    let bitof = |x: F128, b: usize| if b < 64 { (x.lo >> b) & 1 } else { (x.hi >> (b - 64)) & 1 };
    (0..256).map(|ik| {
        let (i, k) = (ik / 16, ik % 16);
        let mut q = 0u64;
        for kk in 0..8 { let mut row = 0u64; for c in 0..8 { row |= bitof(om[8 * k + c], 8 * i + kk) << c; } q |= row << (8 * (7 - kk)); }
        unsafe { _mm512_set1_epi64(q as i64) }
    }).collect()
}
/// per-lane matrices for the trimmed last chunk: lanes 0-3 = M_(i,k), lanes 4-7 = M_(i,8+k)
fn rand_mats_mix(mats: &[core::arch::x86_64::__m512i]) -> Vec<core::arch::x86_64::__m512i> {
    use core::arch::x86_64::*;
    (0..128).map(|ik| unsafe {
        let (i, k) = (ik / 8, ik % 8);
        let mut q0 = [0u64; 8]; let mut q1 = [0u64; 8];
        _mm512_storeu_epi64(q0.as_mut_ptr().cast(), mats[16 * i + k]);
        _mm512_storeu_epi64(q1.as_mut_ptr().cast(), mats[16 * i + 8 + k]);
        let q = [q0[0], q0[0], q0[0], q0[0], q1[0], q1[0], q1[0], q1[0]];
        _mm512_loadu_epi64(q.as_ptr().cast())
    }).collect()
}
/// Trimmed repair: same output as `ag_suffix_rand_gfni`.
pub fn ag_suffix_rand_trim(a: &[u64], b: &[u64], w: &[F128], om: &[F128]) -> Vec<F128> {
    use core::arch::x86_64::*;
    let k = kconst();
    assert!(a.len() >= GW * w.len() && b.len() >= GW * w.len());
    let mats = rand_mats(om);
    let mix = rand_mats_mix(&mats);
    let map = rand_lane_map();
    struct St { acc: Vec<__m512i>, hb: Vec<u64> }
    let zero = || St { acc: vec![unsafe { _mm512_setzero_si512() }; 96], hb: vec![0u64; 512] };
    let r = (0..w.len()).into_par_iter().with_min_len(64).fold(zero, |mut st, gi| {
        unsafe { g::group_rand_trim(k, &mats, &mix, a.as_ptr().add(gi * GW), b.as_ptr().add(gi * GW), w[gi], st.hb.as_mut_ptr(), st.acc.as_mut_ptr()); }
        st
    }).reduce(zero, |mut x, y| { for i in 0..96 { x.acc[i] = unsafe { _mm512_xor_si512(x.acc[i], y.acc[i]) }; } x });
    let mut slices = vec![F128::ZERO; 192];
    for ch in 0..3 { for rr in 0..16 {
        let i = 16 * ch + rr;
        let v = unsafe { g::reduce_pair(r.acc[2 * i], r.acc[2 * i + 1]) };
        for l in 0..4 {
            let sl = map[4 * rr + l];
            if ch < 2 { slices[64 * ch + sl] = v[l]; } else if sl < 32 { slices[128 + sl] = v[l]; }
        }
    } }
    slices[..NS].to_vec()
}
/// slot within a 64-slice chunk held by transposed register r, lane l (pattern test at start-up)
fn rand_lane_map() -> [usize; 64] {
    use core::arch::x86_64::*;
    static MAP: std::sync::OnceLock<[usize; 64]> = std::sync::OnceLock::new();
    *MAP.get_or_init(|| unsafe {
        let mut y = [_mm512_setzero_si512(); 16];
        let mut pos = [0u8; 64];
        for q in 0..64 { pos[q] = q as u8; }
        for i in 0..16 { y[i] = _mm512_loadu_epi64(pos.as_ptr().cast()); }
        let d = g::transpose16(&y);
        let mut map = [usize::MAX; 64];
        for r in 0..16 {
            let mut bytes = [0u8; 64];
            _mm512_storeu_epi64(bytes.as_mut_ptr().cast(), d[r]);
            for l in 0..4 {
                let q = bytes[16 * l] as usize;
                assert!(bytes[16 * l..16 * l + 16].iter().all(|&b| b as usize == q), "transpose lane mixes positions");
                // plane byte q = 8i' + c holds word (slice) 8i' + 7 - c (`planes`)
                map[4 * r + l] = 8 * (q / 8) + 7 - (q % 8);
            }
        }
        // byte order inside a lane: Y_0 .. Y_15
        for i in 0..16 { y[i] = _mm512_set1_epi8(i as i8); }
        let d = g::transpose16(&y);
        for r in 0..16 {
            let mut bytes = [0u8; 64];
            _mm512_storeu_epi64(bytes.as_mut_ptr().cast(), d[r]);
            for l in 0..4 { for j in 0..16 { assert_eq!(bytes[16 * l + j] as usize, j, "transpose byte order"); } }
        }
        let mut seen = [false; 64];
        for &s in &map { assert!(s < 64 && !seen[s]); seen[s] = true; }
        map
    })
}
/// GFNI version of `ag_full_rand` (same output).
pub fn ag_full_rand_gfni(a: &[u64], b: &[u64], w: &[F128], om: &[F128]) -> Vec<F128> { ag_rand_gfni::<true>(a, b, w, om) }
/// Repair: suffix only (158 values = ag_full_rand_gfni(..)[64..]); slots 160..192 of hb stay zero.
pub fn ag_suffix_rand_gfni(a: &[u64], b: &[u64], w: &[F128], om: &[F128]) -> Vec<F128> { ag_rand_gfni::<false>(a, b, w, om)[64..].to_vec() }
fn ag_rand_gfni<const PRE: bool>(a: &[u64], b: &[u64], w: &[F128], om: &[F128]) -> Vec<F128> {
    use core::arch::x86_64::*;
    let k = kconst();
    assert!(a.len() >= GW * w.len() && b.len() >= GW * w.len());
    let mats = rand_mats(om);
    let map = rand_lane_map();
    struct St { acc: Vec<__m512i>, hb: Vec<u64> }
    let zero = || St { acc: vec![unsafe { _mm512_setzero_si512() }; 128], hb: vec![0u64; 512] };
    let r = (0..w.len()).into_par_iter().with_min_len(64).fold(zero, |mut st, gi| {
        // SAFETY: bounds asserted; hb has 512 qwords, acc 128 registers
        unsafe { g::group_rand::<PRE>(k, &mats, a.as_ptr().add(gi * GW), b.as_ptr().add(gi * GW), w[gi], st.hb.as_mut_ptr(), st.acc.as_mut_ptr()); }
        st
    }).reduce(zero, |mut x, y| { for i in 0..128 { x.acc[i] = unsafe { _mm512_xor_si512(x.acc[i], y.acc[i]) }; } x });
    let mut slices = vec![F128::ZERO; 256];
    for ch in 0..4 { for rr in 0..16 {
        let i = 16 * ch + rr;
        let v = unsafe { g::reduce_pair(r.acc[2 * i], r.acc[2 * i + 1]) };
        for l in 0..4 { slices[64 * ch + map[4 * rr + l]] = v[l]; }
    } }
    (0..NFULL).map(|t| if t < 64 { slices[160 + t] } else { slices[t - 64] }).collect()
}
