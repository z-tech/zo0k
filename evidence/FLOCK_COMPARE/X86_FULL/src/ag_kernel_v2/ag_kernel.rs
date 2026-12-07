//! AG skip, round-one suffix kernel (x86, AVX-512 VBMI + GFNI). EXPERIMENTAL (`~/zx6-agk`, Track 1 variants).
//! Superset of ~/zx6-ag/src/ag_kernel.rs: same constants, same incumbent algorithm (`ag_suffix` = variant "base"),
//! plus streaming / padded / fused / deferred-reduction variants selectable by name (`ag_suffix_variant`).
//! Input: packed a, b as u64 words; groups of 128 consecutive words (64 cells) with one weight w_g each.
//! Output: acc[t] = sum_g w_g * V_g[t], t < 158, V_g[t] bit j = suffix bit t of the AG product of word pair j of group g.
use flock_core::field::F128;
use flock_core::ntt::AdditiveNttF128;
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
pub mod g {
    use core::arch::x86_64::*;
    pub struct K { pub perm_in: __m512i, pub s1a: __m512i, pub s1b: __m512i, pub s2a: __m512i, pub s2b: __m512i,
                   pub s3a: __m512i, pub s3b: __m512i, pub eye: __m512i, pub perm_out: __m512i, pub m: Vec<__m512i>, pub mb: Vec<u64> }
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
                eye, m: mats.iter().map(|&q| _mm512_set1_epi64(q as i64)).collect(), mb: mats.to_vec(),
            }
        } }
    }
    /// 64 words -> 8 byte planes: z[k] byte (8i + c) = byte k of word 8i + 7 - c.
    #[inline(always)]
    pub unsafe fn planes(k: &K, p: *const u64) -> [__m512i; 8] { unsafe {
        let t: [__m512i; 8] = core::array::from_fn(|i| _mm512_permutexvar_epi8(k.perm_in, _mm512_loadu_epi64(p.add(8 * i).cast())));
        let mut u = [_mm512_setzero_si512(); 8];
        for q in 0..4 { u[2 * q] = _mm512_permutex2var_epi64(t[2 * q], k.s1a, t[2 * q + 1]); u[2 * q + 1] = _mm512_permutex2var_epi64(t[2 * q], k.s1b, t[2 * q + 1]); }
        let mut v = [_mm512_setzero_si512(); 8];
        for h in 0..2 { for q in 0..2 {
            let (x, y) = (u[4 * q + h], u[4 * q + 2 + h]);
            v[4 * h + 2 * q] = _mm512_permutex2var_epi64(x, k.s2a, y);
            v[4 * h + 2 * q + 1] = _mm512_permutex2var_epi64(x, k.s2b, y);
        } }
        let mut z = [_mm512_setzero_si512(); 8];
        for h in 0..2 { for j in 0..2 {
            let (x, y) = (v[4 * h + j], v[4 * h + 2 + j]);
            z[4 * h + 2 * j] = _mm512_permutex2var_epi64(x, k.s3a, y);
            z[4 * h + 2 * j + 1] = _mm512_permutex2var_epi64(x, k.s3b, y);
        } }
        z
    } }
    /// Incumbent: all 20 extension bytes of one arm at once.
    #[inline(always)]
    pub unsafe fn extend<const NB: bool>(k: &K, z: &[__m512i; 8]) -> [__m512i; 20] { unsafe {
        let mut e = [_mm512_setzero_si512(); 20];
        for o in 0..20 { e[o] = if NB { ext1u(k, z, o / 8, o % 8) } else { ext1(k, z, o / 8, o % 8) }; }
        e
    } }
    /// One extension byte r of u_{t+1} (t = 0, 1, 2) from the 8 byte planes: 8 affines, 7 XORs (two chains).
    #[inline(always)]
    pub unsafe fn ext1(k: &K, z: &[__m512i; 8], t: usize, r: usize) -> __m512i { unsafe {
        let base = t * 64 + r * 8;
        let mut x0 = _mm512_gf2p8affine_epi64_epi8::<0>(z[0], k.m[base]);
        let mut x1 = _mm512_gf2p8affine_epi64_epi8::<0>(z[1], k.m[base + 1]);
        for j in (2..8).step_by(2) {
            x0 = _mm512_xor_si512(x0, _mm512_gf2p8affine_epi64_epi8::<0>(z[j], k.m[base + j]));
            x1 = _mm512_xor_si512(x1, _mm512_gf2p8affine_epi64_epi8::<0>(z[j + 1], k.m[base + j + 1]));
        }
        _mm512_xor_si512(x0, x1)
    } }
    /// Same as ext1 without the Vec bounds checks (unchecked matrix loads).
    #[inline(always)]
    pub unsafe fn ext1u(k: &K, z: &[__m512i; 8], t: usize, r: usize) -> __m512i { unsafe {
        let m = k.m.as_ptr().add(t * 64 + r * 8);
        let mut x0 = _mm512_gf2p8affine_epi64_epi8::<0>(z[0], *m);
        let mut x1 = _mm512_gf2p8affine_epi64_epi8::<0>(z[1], *m.add(1));
        for j in (2..8).step_by(2) {
            x0 = _mm512_xor_si512(x0, _mm512_gf2p8affine_epi64_epi8::<0>(z[j], *m.add(j)));
            x1 = _mm512_xor_si512(x1, _mm512_gf2p8affine_epi64_epi8::<0>(z[j + 1], *m.add(j + 1)));
        }
        _mm512_xor_si512(x0, x1)
    } }
    /// Same, matrices as 8-byte embedded broadcasts (1.5 KiB of constants instead of 12 KiB).
    #[inline(always)]
    pub unsafe fn ext1b(k: &K, z: &[__m512i; 8], t: usize, r: usize) -> __m512i { unsafe {
        let base = t * 64 + r * 8;
        let mb = k.mb.as_ptr().add(base);
        let m = |j: usize| _mm512_set1_epi64(*mb.add(j) as i64);
        let mut x0 = _mm512_gf2p8affine_epi64_epi8::<0>(z[0], m(0));
        let mut x1 = _mm512_gf2p8affine_epi64_epi8::<0>(z[1], m(1));
        for j in (2..8).step_by(2) {
            x0 = _mm512_xor_si512(x0, _mm512_gf2p8affine_epi64_epi8::<0>(z[j], m(j)));
            x1 = _mm512_xor_si512(x1, _mm512_gf2p8affine_epi64_epi8::<0>(z[j + 1], m(j + 1)));
        }
        _mm512_xor_si512(x0, x1)
    } }
    #[inline(always)]
    fn and(x: __m512i, y: __m512i) -> __m512i { unsafe { _mm512_and_si512(x, y) } }
    #[inline(always)]
    fn xor(x: __m512i, y: __m512i) -> __m512i { unsafe { _mm512_xor_si512(x, y) } }
    /// product byte -> 8 suffix slices (qword i = slice 8o + i, bit m = word m)
    #[inline(always)]
    pub unsafe fn tr(k: &K, q: __m512i) -> __m512i { unsafe { _mm512_permutexvar_epi8(k.perm_out, _mm512_gf2p8affine_epi64_epi8::<0>(k.eye, q)) } }
    /// Incumbent: 64 words of a and b -> out[s] = 64-bit slice of suffix bit s (bit m = word m), s < 160.
    #[inline(always)]
    pub unsafe fn half<const NB: bool>(k: &K, a: *const u64, b: *const u64, out: *mut u64) { unsafe {
        let (za, zb) = (planes(k, a), planes(k, b));
        let (ua, ub) = (extend::<NB>(k, &za), extend::<NB>(k, &zb));
        let m30 = _mm512_set1_epi8(0x3F);
        for o in 0..20 {
            let r = o % 8;
            let q = match o / 8 {
                0 => xor(and(za[r], ub[r]), and(ua[r], zb[r])),
                1 => xor(xor(and(za[r], ub[8 + r]), and(ua[r], ub[r])), and(ua[8 + r], zb[r])),
                _ => {
                    let x = xor(xor(and(za[r], ub[16 + r]), and(ua[r], ub[8 + r])), xor(and(ua[8 + r], ub[r]), and(ua[16 + r], zb[r])));
                    if r == 3 { and(x, m30) } else { x }
                }
            };
            _mm512_storeu_epi64(out.add(8 * o).cast(), tr(k, q));
        }
    } }
    /// Streaming: per byte position r, compute only the 4-6 extension bytes it needs, form its 2-3 product bytes and
    /// emit them immediately (live: 16 planes + <= 6 extension bytes). Same output layout as `half`.
    #[inline(always)]
    /// M: 0 = checked zmm matrices (as incumbent), 1 = 8-byte broadcasts, 2 = unchecked zmm matrices.
    pub unsafe fn half_stream<const M: u8>(k: &K, a: *const u64, b: *const u64, out: *mut u64) { unsafe {
        let (za, zb) = (planes(k, a), planes(k, b));
        let e = |z: &[__m512i; 8], t: usize, r: usize| match M { 0 => ext1(k, z, t, r), 1 => ext1b(k, z, t, r), _ => ext1u(k, z, t, r) };
        let m30 = _mm512_set1_epi8(0x3F);
        for r in 0..8 {
            let (a1, b1) = (e(&za, 0, r), e(&zb, 0, r));
            _mm512_storeu_epi64(out.add(8 * r).cast(), tr(k, xor(and(za[r], b1), and(a1, zb[r]))));
            let (a2, b2) = (e(&za, 1, r), e(&zb, 1, r));
            _mm512_storeu_epi64(out.add(8 * (8 + r)).cast(), tr(k, xor(xor(and(za[r], b2), and(a1, b1)), and(a2, zb[r]))));
            if r < 4 {
                let (a3, b3) = (e(&za, 2, r), e(&zb, 2, r));
                let x = xor(xor(and(za[r], b3), and(a1, b2)), xor(and(a2, b1), and(a3, zb[r])));
                _mm512_storeu_epi64(out.add(8 * (16 + r)).cast(), tr(k, if r == 3 { and(x, m30) } else { x }));
            }
        }
    } }
}

#[inline(always)]
fn fx(x: F128, y: F128) -> F128 { F128 { lo: x.lo ^ y.lo, hi: x.hi ^ y.hi } }
pub fn kconst() -> &'static g::K {
    static K: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
    let p = *K.get_or_init(|| Box::into_raw(Box::new(g::K::new(&gfni_mats()))) as usize);
    unsafe { &*(p as *const g::K) }
}
/// Half kernels: 0 = incumbent `half`, 1 = streaming, 2 = streaming with broadcast matrices,
/// 3 = incumbent without bounds checks, 4 = streaming without bounds checks.
#[inline(always)]
unsafe fn halfk<const H: u8>(k: &g::K, a: *const u64, b: *const u64, out: *mut u64) { unsafe {
    match H {
        0 => g::half::<false>(k, a, b, out), 1 => g::half_stream::<0>(k, a, b, out), 2 => g::half_stream::<1>(k, a, b, out),
        3 => g::half::<true>(k, a, b, out), _ => g::half_stream::<2>(k, a, b, out),
    }
} }
/// Group values into v[..N] (N = 158 as incumbent, or 160 = internal padding; slots 158, 159 are zero).
#[inline(always)]
fn group_v<const H: u8, const N: usize>(k: &g::K, a: &[u64], b: &[u64], v: &mut [F128; N]) {
    let mut h0 = [0u64; 160]; let mut h1 = [0u64; 160];
    unsafe { halfk::<H>(k, a.as_ptr(), b.as_ptr(), h0.as_mut_ptr()); halfk::<H>(k, a.as_ptr().add(64), b.as_ptr().add(64), h1.as_mut_ptr()); }
    for s in 0..N { v[s] = F128 { lo: h0[s], hi: h1[s] }; }
}
fn sum_v<const H: u8, const N: usize>(a: &[u64], b: &[u64], w: &[F128]) -> Vec<F128> {
    let k = kconst();
    assert!(a.len() >= GW * w.len() && b.len() >= GW * w.len());
    let mut r = (0..w.len()).into_par_iter().with_min_len(64).fold(
        || vec![F128::ZERO; N],
        |mut acc, gi| {
            let mut v = [F128::ZERO; N];
            group_v::<H, N>(k, &a[gi * GW..(gi + 1) * GW], &b[gi * GW..(gi + 1) * GW], &mut v);
            AdditiveNttF128::zook_add_scaled(&mut acc, &v, w[gi]);
            acc
        }).reduce(|| vec![F128::ZERO; N], |mut x, y| { for i in 0..N { x[i] = fx(x[i], y[i]); } x });
    r.truncate(NS);
    r
}

/// Fused output + accumulation. Both halves' 20 transposed zmm are interleaved with unpacklo/hi into F128x4
/// (zmm 2o: slots 8o + {0,2,4,6}; zmm 2o + 1: slots 8o + {1,3,5,7}) and multiplied by the broadcast weight with the
/// split product v.lo * w + v.hi * (w x^64): `lo`/`hi` partial products. DEFER: accumulate lo and hi unreduced
/// (reduction is linear, applied once per chunk); else reduce per group (as add_scaled does).
#[cfg(target_arch = "x86_64")]
mod fz {
    use core::arch::x86_64::*;
    use flock_core::field::F128;
    use flock_core::field::gf2_128::x86_64::{ghash_shift64_x4, ghash_reduce_acc_x4};
    pub const Z: usize = 40;
    /// acc layout: [lo; 40] then [hi; 40] (DEFER) or [reduced; 40] (+40 unused).
    #[inline(always)]
    pub unsafe fn group<const H: u8, const DEFER: bool>(k: &super::g::K, a: *const u64, b: *const u64, w: F128, acc: *mut __m512i) { unsafe {
        let mut hb = [_mm512_setzero_si512(); 40];
        let hp = hb.as_mut_ptr() as *mut u64;
        super::halfk::<H>(k, a, b, hp); super::halfk::<H>(k, a.add(64), b.add(64), hp.add(160));
        let t = _mm512_broadcast_i32x4(_mm_set_epi64x(w.hi as i64, w.lo as i64));
        let t64 = ghash_shift64_x4(t);
        for o in 0..20 {
            let (x, y) = (hb[o], hb[20 + o]);
            for (j, v) in [_mm512_unpacklo_epi64(x, y), _mm512_unpackhi_epi64(x, y)].into_iter().enumerate() {
                let i = 2 * o + j;
                let lo = _mm512_xor_si512(_mm512_clmulepi64_epi128::<0x00>(v, t), _mm512_clmulepi64_epi128::<0x01>(v, t64));
                let hi = _mm512_xor_si512(_mm512_clmulepi64_epi128::<0x10>(v, t), _mm512_clmulepi64_epi128::<0x11>(v, t64));
                if DEFER {
                    *acc.add(i) = _mm512_xor_si512(*acc.add(i), lo);
                    *acc.add(Z + i) = _mm512_xor_si512(*acc.add(Z + i), hi);
                } else {
                    *acc.add(i) = _mm512_xor_si512(*acc.add(i), ghash_reduce_acc_x4(lo, hi, _mm512_setzero_si512()));
                }
            }
        }
    } }
    /// acc -> 158 F128 in slot order.
    pub unsafe fn finish<const DEFER: bool>(acc: &[__m512i]) -> Vec<F128> { unsafe {
        let mut out = vec![F128::ZERO; 160];
        for i in 0..Z {
            let r = if DEFER { ghash_reduce_acc_x4(acc[i], acc[Z + i], _mm512_setzero_si512()) } else { acc[i] };
            let mut q = [0u64; 8];
            _mm512_storeu_epi64(q.as_mut_ptr().cast(), r);
            let (o, j) = (i / 2, i % 2);
            for l in 0..4 { out[8 * o + 2 * l + j] = F128 { lo: q[2 * l], hi: q[2 * l + 1] }; }
        }
        out.truncate(super::NS);
        out
    } }
}
#[cfg(target_arch = "x86_64")]
#[derive(Clone, Copy)]
#[repr(C, align(64))]
struct Acc([core::arch::x86_64::__m512i; 80]);
#[cfg(target_arch = "x86_64")]
fn sum_fused<const H: u8, const DEFER: bool>(a: &[u64], b: &[u64], w: &[F128]) -> Vec<F128> {
    use core::arch::x86_64::*;
    let k = kconst();
    assert!(a.len() >= GW * w.len() && b.len() >= GW * w.len());
    let zero = || Box::new(Acc(unsafe { [_mm512_setzero_si512(); 80] }));
    let r = (0..w.len()).into_par_iter().with_min_len(64).fold(zero,
        |mut acc, gi| {
            unsafe { fz::group::<H, DEFER>(k, a.as_ptr().add(gi * GW), b.as_ptr().add(gi * GW), w[gi], acc.0.as_mut_ptr()); }
            acc
        }).reduce(zero, |mut x, y| { for i in 0..80 { x.0[i] = unsafe { _mm512_xor_si512(x.0[i], y.0[i]) }; } x });
    unsafe { fz::finish::<DEFER>(&r.0) }
}

/// Bit-sliced variants ("bitslice" = 300 shared gates; "-150", "-519" = other CSE caps): 4 groups (512 words) per block. Each arm is transposed to 64 bit planes (zmm lane L = bit i of
/// the 64 words of half L, bit m = word m; lane pair (2g, 2g + 1) = the F128 value layout of group g), the fixed
/// 158 x 64 map runs as a generated XOR circuit with shared gates (ag_bs_circuit.rs, Paar greedy CSE), products are
/// bitwise on planes and each product plane is already the F128x4 value V[s] of the 4 groups: no output transposes.
/// Accumulation: deferred split product with the 4 groups' weights in the 4 lanes; lanes are summed at the end.
#[cfg(target_arch = "x86_64")]
pub mod bs {
    use core::arch::x86_64::*;
    use flock_core::field::F128;
    use flock_core::field::gf2_128::x86_64::{ghash_shift64_x4, ghash_reduce_acc_x4};
    use super::g::{K, planes, tr};
    #[inline(always)] fn xor(x: __m512i, y: __m512i) -> __m512i { unsafe { _mm512_xor_si512(x, y) } }
    #[inline(always)] fn xor3(x: __m512i, y: __m512i, z: __m512i) -> __m512i { unsafe { _mm512_ternarylogic_epi64::<0x96>(x, y, z) } }
    #[inline(always)] fn and(x: __m512i, y: __m512i) -> __m512i { unsafe { _mm512_and_si512(x, y) } }
    /// acc[2s] ^= lo, acc[2s + 1] ^= hi of v * t (split form, unreduced)
    #[inline(always)]
    unsafe fn acc_s(acc: *mut __m512i, s: usize, v: __m512i, t: __m512i, t64: __m512i) { unsafe {
        let lo = _mm512_xor_si512(_mm512_clmulepi64_epi128::<0x00>(v, t), _mm512_clmulepi64_epi128::<0x01>(v, t64));
        let hi = _mm512_xor_si512(_mm512_clmulepi64_epi128::<0x10>(v, t), _mm512_clmulepi64_epi128::<0x11>(v, t64));
        *acc.add(2 * s) = _mm512_xor_si512(*acc.add(2 * s), lo);
        *acc.add(2 * s + 1) = _mm512_xor_si512(*acc.add(2 * s + 1), hi);
    } }
    include!("ag_bs_circuit.rs");
    /// 8x8 qword transpose: out[i] lane l = r[l] lane i.
    #[inline(always)]
    pub unsafe fn transpose8(r: [__m512i; 8]) -> [__m512i; 8] { unsafe {
        let v = |x: [i64; 8]| _mm512_loadu_epi64(x.as_ptr());
        let p = |a: __m512i, i: __m512i, b: __m512i| _mm512_permutex2var_epi64(a, i, b);
        let (i1a, i1b) = (v([0, 8, 2, 10, 4, 12, 6, 14]), v([1, 9, 3, 11, 5, 13, 7, 15]));
        let (i2a, i2b) = (v([0, 1, 8, 9, 4, 5, 12, 13]), v([2, 3, 10, 11, 6, 7, 14, 15]));
        let (i3a, i3b) = (v([0, 1, 2, 3, 8, 9, 10, 11]), v([4, 5, 6, 7, 12, 13, 14, 15]));
        let mut e = [_mm512_setzero_si512(); 8];
        for q in 0..4 { e[2 * q] = p(r[2 * q], i1a, r[2 * q + 1]); e[2 * q + 1] = p(r[2 * q], i1b, r[2 * q + 1]); }
        // e[0]: rows 0,1 lanes 0,2,4,6; e[1]: rows 0,1 lanes 1,3,5,7; e[2], e[3]: rows 2,3; ...
        let mut f = [_mm512_setzero_si512(); 8];
        for h in 0..2 { for j in 0..2 {
            let (x, y) = (e[4 * h + j], e[4 * h + 2 + j]);
            f[4 * h + j] = p(x, i2a, y);       // rows 4h..4h+3, lanes (j, j + 4)
            f[4 * h + 2 + j] = p(x, i2b, y);   // rows 4h..4h+3, lanes (j + 2, j + 6)
        } }
        let mut o = [_mm512_setzero_si512(); 8];
        for m in 0..4 {
            let lane = [0, 1, 2, 3][m]; // f[m] holds lanes (L, L + 4) with L = [0, 1, 2, 3] for m = 0, 1, 2, 3
            o[lane] = p(f[m], i3a, f[4 + m]);
            o[lane + 4] = p(f[m], i3b, f[4 + m]);
        }
        o
    } }
    /// 512 words -> 64 bit planes.
    #[inline(always)]
    pub unsafe fn bitplanes(k: &K, p: *const u64, x: &mut [__m512i; 64]) { unsafe {
        let mut tt = [[_mm512_setzero_si512(); 8]; 8];
        for l in 0..8 { let z = planes(k, p.add(64 * l)); for kk in 0..8 { tt[kk][l] = tr(k, z[kk]); } }
        for kk in 0..8 { let c = transpose8(tt[kk]); for i in 0..8 { x[8 * kk + i] = c[i]; } }
    } }
    /// Accumulate block bi (groups 4 bi .. 4 bi + 3).
    #[inline(always)]
    pub unsafe fn block<const C: u16>(k: &K, a: *const u64, b: *const u64, w: *const F128, acc: *mut __m512i) { unsafe {
        let mut xa = [_mm512_setzero_si512(); 64]; let mut xb = [_mm512_setzero_si512(); 64];
        bitplanes(k, a, &mut xa); bitplanes(k, b, &mut xb);
        let t = _mm512_loadu_si512(w as *const __m512i);
        let t64 = ghash_shift64_x4(t);
        match C { 150 => bs_block_150(&xa, &xb, t, t64, acc), 300 => bs_block_300(&xa, &xb, t, t64, acc), _ => bs_block_519(&xa, &xb, t, t64, acc) }
    } }
    pub unsafe fn finish(acc: &[__m512i]) -> Vec<F128> { unsafe {
        (0..super::NS).map(|s| {
            let r = ghash_reduce_acc_x4(acc[2 * s], acc[2 * s + 1], _mm512_setzero_si512());
            let mut q = [0u64; 8];
            _mm512_storeu_epi64(q.as_mut_ptr().cast(), r);
            F128 { lo: q[0] ^ q[2] ^ q[4] ^ q[6], hi: q[1] ^ q[3] ^ q[5] ^ q[7] }
        }).collect()
    } }
}
#[cfg(target_arch = "x86_64")]
#[derive(Clone, Copy)]
#[repr(C, align(64))]
struct AccBs([core::arch::x86_64::__m512i; 2 * NS]);
#[cfg(target_arch = "x86_64")]
fn sum_bs<const C: u16>(a: &[u64], b: &[u64], w: &[F128]) -> Vec<F128> {
    use core::arch::x86_64::*;
    const _: () = assert!(core::mem::size_of::<F128>() == 16);
    let k = kconst();
    assert!(a.len() >= GW * w.len() && b.len() >= GW * w.len());
    let nb = w.len() / 4;
    let zero = || Box::new(AccBs(unsafe { [_mm512_setzero_si512(); 2 * NS] }));
    let r = (0..nb).into_par_iter().with_min_len(16).fold(zero,
        |mut acc, bi| {
            unsafe { bs::block::<C>(k, a.as_ptr().add(bi * 4 * GW), b.as_ptr().add(bi * 4 * GW), w.as_ptr().add(4 * bi), acc.0.as_mut_ptr()); }
            acc
        }).reduce(zero, |mut x, y| { for i in 0..2 * NS { x.0[i] = unsafe { _mm512_xor_si512(x.0[i], y.0[i]) }; } x });
    let mut out = unsafe { bs::finish(&r.0) };
    if w.len() % 4 != 0 {
        let g0 = 4 * nb;
        let tail = sum_fused::<4, true>(&a[g0 * GW..], &b[g0 * GW..], &w[g0..]);
        for s in 0..NS { out[s] = fx(out[s], tail[s]); }
    }
    out
}

/// Variant names (bench/screen). "base" is the incumbent's algorithm (same code as ~/zx6-ag ag_kernel.rs).
pub const VARIANTS: [&str; 17] = ["bitslice", "bitslice-150", "bitslice-519", "base", "pad160", "base-nb", "stream", "stream-bc", "stream-nb", "stream-pad", "fused-red", "fused-def",
    "base-fused-def", "stream-bc-fused-def", "stream-nb-fused-def", "stream-nb-fused-red", "stream-nb-pad"];
pub fn ag_suffix_variant(name: &str, a: &[u64], b: &[u64], w: &[F128]) -> Vec<F128> {
    match name {
        "base" => sum_v::<0, 158>(a, b, w),
        "pad160" => sum_v::<0, 160>(a, b, w),
        "stream" => sum_v::<1, 158>(a, b, w),
        "stream-bc" => sum_v::<2, 158>(a, b, w),
        "stream-pad" => sum_v::<1, 160>(a, b, w),
        "fused-red" => sum_fused::<1, false>(a, b, w),
        "fused-def" => sum_fused::<1, true>(a, b, w),
        "base-fused-def" => sum_fused::<0, true>(a, b, w),
        "stream-bc-fused-def" => sum_fused::<2, true>(a, b, w),
        "base-nb" => sum_v::<3, 158>(a, b, w),
        "bitslice" => sum_bs::<300>(a, b, w),
        "bitslice-150" => sum_bs::<150>(a, b, w),
        "bitslice-519" => sum_bs::<519>(a, b, w),
        "stream-nb" => sum_v::<4, 158>(a, b, w),
        "stream-nb-pad" => sum_v::<4, 160>(a, b, w),
        "stream-nb-fused-def" => sum_fused::<4, true>(a, b, w),
        "stream-nb-fused-red" => sum_fused::<4, false>(a, b, w),
        _ => panic!("unknown variant {name}"),
    }
}
/// `a`, `b`: at least 128 * w.len() words each. Groups with a zero weight are still processed (weights are random).
pub fn ag_suffix(a: &[u64], b: &[u64], w: &[F128]) -> Vec<F128> { sum_v::<0, 158>(a, b, w) }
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
