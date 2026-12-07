//! Round 8 variants. AG skip, round-one suffix kernel (x86, AVX-512 VBMI + GFNI). EXPERIMENTAL (`~/zx6-agk`, Track 1 variant stream-nb-fused-def).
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

pub const VARIANTS: &[&str] = &["v3", "v3u", "v4", "v5", "v5n", "c0", "c2", "c4", "c6", "c4p"];
mod g {
    use core::arch::x86_64::*;
    #[repr(C, align(64))]
    pub struct K { pub perm_in: __m512i, pub s1a: __m512i, pub s1b: __m512i, pub s2a: __m512i, pub s2b: __m512i,
                   pub s3a: __m512i, pub s3b: __m512i, pub eye: __m512i, pub perm_out: __m512i, pub m: [u64; 192], pub km: [u64; 4] }
    impl K {
        pub fn new(mats: &[u64]) -> Self { unsafe {
            let mut pin = [0u8; 64]; let mut pout = [0u8; 64];
            for k in 0..8 { for c in 0..8 { pin[8 * k + c] = (8 * (7 - c) + k) as u8; pout[8 * k + c] = (8 * c + k) as u8; } }
            let v8 = |x: [i64; 8]| _mm512_loadu_epi64(x.as_ptr());
            let eye = _mm512_set1_epi64(0x8040201008040201u64 as i64);
            let mut m = [0u64; 192]; m.copy_from_slice(mats);
            Self {
                perm_in: _mm512_loadu_epi64(pin.as_ptr().cast()), perm_out: _mm512_loadu_epi64(pout.as_ptr().cast()),
                s1a: v8([0, 8, 1, 9, 2, 10, 3, 11]), s1b: v8([4, 12, 5, 13, 6, 14, 7, 15]),
                s2a: v8([0, 1, 8, 9, 2, 3, 10, 11]), s2b: v8([4, 5, 12, 13, 6, 7, 14, 15]),
                s3a: v8([0, 1, 2, 3, 8, 9, 10, 11]), s3b: v8([4, 5, 6, 7, 12, 13, 14, 15]),
                eye, m, km: [!0, !0, !0, 0x0000_FFFF_FFFF_FFFF],
            }
        } }
    }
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
    #[inline(always)] fn x3(a: __m512i, b: __m512i, c: __m512i) -> __m512i { unsafe { _mm512_ternarylogic_epi64::<0x96>(a, b, c) } }
    /// a ^ (b & c)
    #[inline(always)] fn xa(a: __m512i, b: __m512i, c: __m512i) -> __m512i { unsafe { _mm512_ternarylogic_epi64::<0x78>(a, b, c) } }
    #[inline(always)] fn and(x: __m512i, y: __m512i) -> __m512i { unsafe { _mm512_and_si512(x, y) } }
    #[inline(always)] fn xor(x: __m512i, y: __m512i) -> __m512i { unsafe { _mm512_xor_si512(x, y) } }
    #[inline(always)]
    unsafe fn ext1(k: &K, z: &[__m512i; 8], t: usize, r: usize) -> __m512i { unsafe {
        let m = k.m.as_ptr().add(t * 64 + r * 8);
        let g = |j: usize| _mm512_gf2p8affine_epi64_epi8::<0>(z[j], _mm512_set1_epi64(*m.add(j) as i64));
        x3(x3(g(0), g(1), g(2)), x3(g(3), g(4), g(5)), xor(g(6), g(7)))
    } }
    #[inline(always)]
    unsafe fn tr(k: &K, q: __m512i) -> __m512i { unsafe { _mm512_permutexvar_epi8(k.perm_out, _mm512_gf2p8affine_epi64_epi8::<0>(k.eye, q)) } }
    /// 64 words of a and b; emits (o, slices 8o..8o+7 as qwords) for o < 20, in the order r = 0..7 x (t = 0, 1, 2).
    #[inline(always)]
    pub unsafe fn half(k: &K, a: *const u64, b: *const u64, mut sink: impl FnMut(usize, __m512i)) { unsafe {
        let (za, zb) = (planes(k, a), planes(k, b));
        for r in 0..8 {
            let (a1, b1) = (ext1(k, &za, 0, r), ext1(k, &zb, 0, r));
            sink(r, tr(k, xa(and(za[r], b1), a1, zb[r])));
            let (a2, b2) = (ext1(k, &za, 1, r), ext1(k, &zb, 1, r));
            sink(8 + r, tr(k, xa(xa(and(za[r], b2), a1, b1), a2, zb[r])));
            if r < 4 {
                let (a3, b3) = (ext1(k, &za, 2, r), ext1(k, &zb, 2, r));
                let x = xa(xa(xa(and(za[r], b3), a1, b2), a2, b1), a3, zb[r]);
                let y = _mm512_gf2p8affine_epi64_epi8::<0>(k.eye, x);
                sink(16 + r, if r == 3 { _mm512_maskz_permutexvar_epi8(0x0000_FFFF_FFFF_FFFF, k.perm_out, y) } else { _mm512_permutexvar_epi8(k.perm_out, y) });
            }
        }
    } }
    use flock_core::field::F128;
    use flock_core::field::gf2_128::x86_64::{ghash_shift64_x4, ghash_reduce_acc_x4};
    /// Accumulator, 80 zmm, unreduced. For output byte o: [4o] even slots lo, [4o+1] even hi, [4o+2] odd lo, [4o+3] odd hi;
    /// lane l of the even pair is slot 8o + 2l, of the odd pair 8o + 2l + 1.
    pub const Z: usize = 40;
    /// MODE 0: clmuls inline in the second half; 1: second half stored, clmuls in a separate loop (no unpack either way).
    #[inline(always)]
    pub unsafe fn group<const MODE: usize>(k: &K, a: *const u64, b: *const u64, w: F128, acc: *mut __m512i) { unsafe {
        let mut hb = [_mm512_setzero_si512(); 40];
        let hp = hb.as_mut_ptr();
        half(k, a, b, |o, x| *hp.add(o) = x);
        let t = _mm512_broadcast_i32x4(_mm_set_epi64x(w.hi as i64, w.lo as i64));
        let t64 = ghash_shift64_x4(t);
        let mul = |o: usize, x: __m512i, y: __m512i| {
            let p = acc.add(4 * o);
            *p = x3(*p, _mm512_clmulepi64_epi128::<0x00>(x, t), _mm512_clmulepi64_epi128::<0x00>(y, t64));
            *p.add(1) = x3(*p.add(1), _mm512_clmulepi64_epi128::<0x10>(x, t), _mm512_clmulepi64_epi128::<0x10>(y, t64));
            *p.add(2) = x3(*p.add(2), _mm512_clmulepi64_epi128::<0x01>(x, t), _mm512_clmulepi64_epi128::<0x01>(y, t64));
            *p.add(3) = x3(*p.add(3), _mm512_clmulepi64_epi128::<0x11>(x, t), _mm512_clmulepi64_epi128::<0x11>(y, t64));
        };
        if MODE == 0 {
            half(k, a.add(64), b.add(64), |o, y| mul(o, *hp.add(o), y));
        } else {
            half(k, a.add(64), b.add(64), |o, y| *hp.add(20 + o) = y);
            for o in 0..20 { mul(o, *hp.add(o), *hp.add(20 + o)); }
        }
    } }
    include!("/work/zx11-ag/bench/half_gen.rs");
    /// `n` consecutive groups, software-pipelined (planes of the next half are built during the current one).
    pub unsafe fn chunk(k: &K, a: *const u64, b: *const u64, w: *const F128, n: usize, acc: *mut __m512i) { unsafe {
        let (mut za, mut zb) = (planes(k, a), planes(k, b));
        let mut hb = [_mm512_setzero_si512(); 20];
        let hp = hb.as_mut_ptr();
        for g in 0..n {
            let (pa, pb) = (a.add(128 * g), b.add(128 * g));
            half_e(k, &mut za, &mut zb, pa.add(64), pb.add(64), hp);
            let wg = *w.add(g);
            let t = _mm512_broadcast_i32x4(_mm_set_epi64x(wg.hi as i64, wg.lo as i64));
            let t64 = ghash_shift64_x4(t);
            // the last group has no successor: rebuild the planes of its own second half (unused) instead of reading past the end
            let nx = if g + 1 == n { 64 } else { 128 };
            half_o(k, &mut za, &mut zb, pa.add(nx), pb.add(nx), hp, t, t64, acc);
        }
    } }
    pub unsafe fn finish(acc: &[__m512i]) -> Vec<F128> { unsafe {
        let mut out = vec![F128::ZERO; 160];
        for o in 0..20 { for j in 0..2 {
            let r = ghash_reduce_acc_x4(acc[4 * o + 2 * j], acc[4 * o + 2 * j + 1], _mm512_setzero_si512());
            let mut q = [0u64; 8];
            _mm512_storeu_epi64(q.as_mut_ptr().cast(), r);
            for l in 0..4 { out[8 * o + 2 * l + j] = F128 { lo: q[2 * l], hi: q[2 * l + 1] }; }
        } }
        out.truncate(super::NS);
        out
    } }
}
fn kconst() -> &'static g::K {
    static K: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
    let p = *K.get_or_init(|| Box::into_raw(Box::new(g::K::new(&gfni_mats()))) as usize);
    unsafe { &*(p as *const g::K) }
}
#[derive(Clone, Copy)]
#[repr(C, align(64))]
struct Acc([core::arch::x86_64::__m512i; 2 * g::Z]);
fn run<const MODE: usize>(a: &[u64], b: &[u64], w: &[F128]) -> Vec<F128> {
    use core::arch::x86_64::*;
    let k = kconst();
    assert!(a.len() >= GW * w.len() && b.len() >= GW * w.len());
    let zero = || Box::new(Acc(unsafe { [_mm512_setzero_si512(); 2 * g::Z] }));
    let r = (0..w.len()).into_par_iter().with_min_len(64).fold(zero,
        |mut acc, gi| {
            unsafe { g::group::<MODE>(k, a.as_ptr().add(gi * GW), b.as_ptr().add(gi * GW), w[gi], acc.0.as_mut_ptr()); }
            acc
        }).reduce(zero, |mut x, y| { for i in 0..2 * g::Z { x.0[i] = unsafe { _mm512_xor_si512(x.0[i], y.0[i]) }; } x });
    unsafe { g::finish(&r.0) }
}
core::arch::global_asm!(include_str!("/work/zx11-ag/bench/ag_chunk.s"), options(raw));
core::arch::global_asm!(include_str!("/work/zx11-ag/bench/ag_chunk_ns.s"), options(raw));
core::arch::global_asm!(include_str!("/work/zx11-ag/bench/ag_c0.s"), options(raw));
core::arch::global_asm!(include_str!("/work/zx11-ag/bench/ag_c2.s"), options(raw));
core::arch::global_asm!(include_str!("/work/zx11-ag/bench/ag_c4.s"), options(raw));
core::arch::global_asm!(include_str!("/work/zx11-ag/bench/ag_c6.s"), options(raw));
core::arch::global_asm!(include_str!("/work/zx11-ag/bench/ag_c4p.s"), options(raw));
type ChunkFn = unsafe extern "C" fn(*const g::K, *const u64, *const u64, *const u64, usize, *mut core::arch::x86_64::__m512i);
fn chunk_fn(name: &str) -> ChunkFn { match name { "v5" => zook_ag_chunk_v1, "v5n" => zook_ag_chunk_ns, "c0" => zook_ag_chunk_c0, "c2" => zook_ag_chunk_c2, "c4" => zook_ag_chunk_c4, "c6" => zook_ag_chunk_c6, "c4p" => zook_ag_chunk_c4p, _ => panic!("unknown variant {name}") } }
unsafe extern "C" {
    fn zook_ag_chunk_c0(k: *const g::K, a: *const u64, b: *const u64, tw: *const u64, n: usize, acc: *mut core::arch::x86_64::__m512i);
    fn zook_ag_chunk_c2(k: *const g::K, a: *const u64, b: *const u64, tw: *const u64, n: usize, acc: *mut core::arch::x86_64::__m512i);
    fn zook_ag_chunk_c4(k: *const g::K, a: *const u64, b: *const u64, tw: *const u64, n: usize, acc: *mut core::arch::x86_64::__m512i);
    fn zook_ag_chunk_c6(k: *const g::K, a: *const u64, b: *const u64, tw: *const u64, n: usize, acc: *mut core::arch::x86_64::__m512i);
    fn zook_ag_chunk_c4p(k: *const g::K, a: *const u64, b: *const u64, tw: *const u64, n: usize, acc: *mut core::arch::x86_64::__m512i);
    fn zook_ag_chunk_v1(k: *const g::K, a: *const u64, b: *const u64, tw: *const u64, n: usize, acc: *mut core::arch::x86_64::__m512i);
    fn zook_ag_chunk_ns(k: *const g::K, a: *const u64, b: *const u64, tw: *const u64, n: usize, acc: *mut core::arch::x86_64::__m512i);
}
const _: () = assert!(core::mem::offset_of!(g::K, m) == 576 && core::mem::offset_of!(g::K, km) == 2112 && core::mem::offset_of!(g::K, eye) == 448 && core::mem::offset_of!(g::K, perm_out) == 512 && core::mem::offset_of!(g::K, s1a) == 64);
/// Per-group multiplier table for the assembly loop: [w.lo, w.hi, (w x^64).lo, (w x^64).hi].
#[inline(always)]
unsafe fn tw_fill(w: &[F128], tw: &mut [u64]) { unsafe {
    use core::arch::x86_64::*;
    use flock_core::field::gf2_128::x86_64::ghash_shift64_x4;
    for (i, x) in w.iter().enumerate() {
        let t = _mm_set_epi64x(x.hi as i64, x.lo as i64);
        let t64 = _mm512_castsi512_si128(ghash_shift64_x4(_mm512_broadcast_i32x4(t)));
        _mm_storeu_si128(tw.as_mut_ptr().add(4 * i).cast(), t);
        _mm_storeu_si128(tw.as_mut_ptr().add(4 * i + 2).cast(), t64);
    }
} }
fn run5(f: ChunkFn, a: &[u64], b: &[u64], w: &[F128]) -> Vec<F128> {
    use core::arch::x86_64::*;
    const CH: usize = 64;
    let k = kconst();
    let n = w.len();
    assert!(a.len() >= GW * n && b.len() >= GW * n);
    let zero = || Box::new(Acc(unsafe { [_mm512_setzero_si512(); 2 * g::Z] }));
    let r = (0..n.div_ceil(CH)).into_par_iter().fold(zero,
        |mut acc, c| {
            let g0 = c * CH; let m = CH.min(n - g0);
            let mut tw = [0u64; 4 * CH];
            unsafe {
                tw_fill(&w[g0..g0 + m], &mut tw);
                f(k, a.as_ptr().add(g0 * GW), b.as_ptr().add(g0 * GW), tw.as_ptr(), m, acc.0.as_mut_ptr());
            }
            acc
        }).reduce(zero, |mut x, y| { for i in 0..2 * g::Z { x.0[i] = unsafe { _mm512_xor_si512(x.0[i], y.0[i]) }; } x });
    unsafe { g::finish(&r.0) }
}
fn run4(a: &[u64], b: &[u64], w: &[F128]) -> Vec<F128> {
    use core::arch::x86_64::*;
    const CH: usize = 64;
    let k = kconst();
    let n = w.len();
    assert!(a.len() >= GW * n && b.len() >= GW * n);
    let zero = || Box::new(Acc(unsafe { [_mm512_setzero_si512(); 2 * g::Z] }));
    let r = (0..n.div_ceil(CH)).into_par_iter().fold(zero,
        |mut acc, c| {
            let g0 = c * CH;
            unsafe { g::chunk(k, a.as_ptr().add(g0 * GW), b.as_ptr().add(g0 * GW), w.as_ptr().add(g0), CH.min(n - g0), acc.0.as_mut_ptr()); }
            acc
        }).reduce(zero, |mut x, y| { for i in 0..2 * g::Z { x.0[i] = unsafe { _mm512_xor_si512(x.0[i], y.0[i]) }; } x });
    unsafe { g::finish(&r.0) }
}
/// One thread, no rayon (for the per-core probes).
pub fn seq(name: &str, a: &[u64], b: &[u64], w: &[F128]) -> Vec<F128> {
    use core::arch::x86_64::*;
    let k = kconst();
    let mut acc = Box::new(Acc(unsafe { [_mm512_setzero_si512(); 2 * g::Z] }));
    unsafe { match name {
        "v4" => g::chunk(k, a.as_ptr(), b.as_ptr(), w.as_ptr(), w.len(), acc.0.as_mut_ptr()),
        "v3" => for gi in 0..w.len() { g::group::<0>(k, a.as_ptr().add(gi * GW), b.as_ptr().add(gi * GW), w[gi], acc.0.as_mut_ptr()) },
        "v3u" => for gi in 0..w.len() { g::group::<1>(k, a.as_ptr().add(gi * GW), b.as_ptr().add(gi * GW), w[gi], acc.0.as_mut_ptr()) },
        _ => { let mut tw = vec![0u64; 4 * w.len()]; tw_fill(w, &mut tw); chunk_fn(name)(k, a.as_ptr(), b.as_ptr(), tw.as_ptr(), w.len(), acc.0.as_mut_ptr()) }
    } }
    unsafe { g::finish(&acc.0) }
}
pub fn ag_suffix_variant(name: &str, a: &[u64], b: &[u64], w: &[F128]) -> Vec<F128> {
    match name {
        "v3" => run::<0>(a, b, w),
        "v3u" => run::<1>(a, b, w),
        "v4" => run4(a, b, w),
        _ => run5(chunk_fn(name), a, b, w),
    }
}
