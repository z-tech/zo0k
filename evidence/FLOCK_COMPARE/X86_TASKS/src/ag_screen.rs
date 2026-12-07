//! AG skip stage screen (X86_TASKS T1). NOT a prover and NOT a protocol change.
//! Product rule and row masks: "Speeding up Sumcheck using Algebraic Geometry", explicit instance,
//! github.com/succinctlabs/AG-skip-Verification-Certificate (paper_instance.json, R_rows_u64).
//! For 64-bit words a, b: u_k = rows 64k..64k+63 of R applied to a (u_3: 30 rows), likewise v_k from b;
//! suffix p1 = u0 v1 + u1 v0, p2 = u0 v2 + u1 v1 + u2 v0, p3 = (u0 v3 + u1 v2 + u2 v1 + u3 v0) on bits 0..29.
//! Sum: groups of 128 words, weight w_g; acc[s] = sum_g w_g * V[g][s], V[g][s] bit j = suffix bit s of word j.
//! Modes: check | full [reps] | full-naive [reps] | gfni [reps] | stored [reps] | steps | steps-gfni
use flock_core::field::F128;
use flock_core::ntt::AdditiveNttF128;
use rayon::prelude::*;
use std::{hint::black_box, time::Instant};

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

const NS: usize = 158;
const GW: usize = 128;
const M30: u64 = (1u64 << 30) - 1;
const NGROUPS: usize = 393_216; // 50,331,648 words per arm

#[inline(always)]
fn fx(x: F128, y: F128) -> F128 { F128 { lo: x.lo ^ y.lo, hi: x.hi ^ y.hi } }

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E3779B97F4A7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58476D1CE4E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D049BB133111EB);
        z ^ (z >> 31)
    }
    fn f(&mut self) -> F128 { F128 { lo: self.next(), hi: self.next() } }
}

// ---------- scalar reference, bit by bit ----------
fn par(x: u64) -> u64 { (x.count_ones() & 1) as u64 }
fn ext_ref(a: u64) -> [u64; 4] {
    let mut u = [a, 0, 0, 0];
    for k in 1..4 {
        let n = if k == 3 { 30 } else { 64 };
        for i in 0..n { u[k] |= par(a & R[64 * k + i]) << i; }
    }
    u
}
fn ag_product(a: u64, b: u64) -> [u64; 3] {
    let (u, v) = (ext_ref(a), ext_ref(b));
    let mut p = [0u64; 3];
    for i in 0..64 {
        let bit = |x: u64| (x >> i) & 1;
        p[0] |= ((bit(u[0]) & bit(v[1])) ^ (bit(u[1]) & bit(v[0]))) << i;
        p[1] |= ((bit(u[0]) & bit(v[2])) ^ (bit(u[1]) & bit(v[1])) ^ (bit(u[2]) & bit(v[0]))) << i;
        if i < 30 {
            p[2] |= ((bit(u[0]) & bit(v[3])) ^ (bit(u[1]) & bit(v[2])) ^ (bit(u[2]) & bit(v[1])) ^ (bit(u[3]) & bit(v[0]))) << i;
        }
    }
    p
}
fn acc_ref(a: &[u64], b: &[u64], w: &[F128]) -> Vec<F128> {
    let mut acc = vec![F128::ZERO; NS];
    for g in 0..w.len() {
        let ps: Vec<[u64; 3]> = (0..GW).map(|j| ag_product(a[g * GW + j], b[g * GW + j])).collect();
        for s in 0..NS {
            let mut v = F128::ZERO;
            for j in 0..GW {
                if (ps[j][s / 64] >> (s % 64)) & 1 == 1 { if j < 64 { v.lo |= 1 << j } else { v.hi |= 1 << (j - 64) } }
            }
            acc[s] = fx(acc[s], w[g] * v);
        }
    }
    acc
}

// ---------- kernel ----------
/// Byte tables: TAB[k * 256 + byte] = (u1, u2, u3) contribution of byte k of the input word.
struct Tab(Vec<[u64; 3]>);
impl Tab {
    fn new() -> Self {
        let mut col = [[0u64; 3]; 64]; // col[j][t] = bits i with R[64(t+1)+i] having bit j
        for t in 0..3 { for i in 0..(if t == 2 { 30 } else { 64 }) { for j in 0..64 {
            if (R[64 * (t + 1) + i] >> j) & 1 == 1 { col[j][t] |= 1 << i; }
        } } }
        let mut v = vec![[0u64; 3]; 8 * 256];
        for k in 0..8 { for byte in 0..256 { for bit in 0..8 { if byte >> bit & 1 == 1 {
            for t in 0..3 { v[k * 256 + byte][t] ^= col[8 * k + bit][t]; }
        } } } }
        Tab(v)
    }
    #[inline(always)]
    fn ext(&self, a: u64) -> [u64; 3] {
        let t = &self.0;
        let mut r = [0u64; 3];
        for k in 0..8 {
            let e = unsafe { t.get_unchecked(k * 256 + ((a >> (8 * k)) & 0xFF) as usize) };
            r[0] ^= e[0]; r[1] ^= e[1]; r[2] ^= e[2];
        }
        r
    }
}
#[inline(always)]
fn prod(x: u64, u: [u64; 3], y: u64, v: [u64; 3]) -> [u64; 3] {
    [(x & v[0]) ^ (u[0] & y),
     (x & v[1]) ^ (u[0] & v[0]) ^ (u[1] & y),
     ((x & v[2]) ^ (u[0] & v[1]) ^ (u[1] & v[0]) ^ (u[2] & y)) & M30]
}
/// In-place 64x64 bit transpose, least significant bit first: out[s] bit j = in[j] bit s.
#[inline(always)]
fn tr64(m: &mut [u64; 64]) {
    let mut j = 32usize;
    let mut mask: u64 = 0x0000_0000_FFFF_FFFF;
    while j != 0 {
        let mut k = 0;
        while k < 64 {
            for r in k..k + j {
                let t = ((m[r] >> j) ^ m[r + j]) & mask;
                m[r] ^= t << j;
                m[r + j] ^= t;
            }
            k += 2 * j;
        }
        j >>= 1;
        mask ^= mask << j;
    }
}
fn tr64_naive(m: &mut [u64; 64]) {
    let src = *m;
    for s in 0..64 { let mut x = 0; for j in 0..64 { x |= ((src[j] >> s) & 1) << j; } m[s] = x; }
}
/// p[t][half][j] -> V[s]
#[inline(always)]
fn to_v(p: &mut [[[u64; 64]; 2]; 3], v: &mut [F128; NS], fast: bool) {
    for t in 0..3 { for h in 0..2 { if fast { tr64(&mut p[t][h]) } else { tr64_naive(&mut p[t][h]) } } }
    for s in 0..64 {
        v[s] = F128 { lo: p[0][0][s], hi: p[0][1][s] };
        v[64 + s] = F128 { lo: p[1][0][s], hi: p[1][1][s] };
    }
    for s in 0..30 { v[128 + s] = F128 { lo: p[2][0][s], hi: p[2][1][s] }; }
}
#[inline(always)]
fn group_products(tab: &Tab, a: &[u64], b: &[u64], p: &mut [[[u64; 64]; 2]; 3]) {
    for h in 0..2 { for j in 0..64 {
        let (x, y) = (a[h * 64 + j], b[h * 64 + j]);
        let q = prod(x, tab.ext(x), y, tab.ext(y));
        p[0][h][j] = q[0]; p[1][h][j] = q[1]; p[2][h][j] = q[2];
    } }
}

fn streamed(tab: &Tab, a: &[u64], b: &[u64], w: &[F128], fast: bool) -> Vec<F128> {
    (0..w.len()).into_par_iter().with_min_len(64).fold(
        || vec![F128::ZERO; NS],
        |mut acc, g| {
            let mut p = [[[0u64; 64]; 2]; 3];
            let mut v = [F128::ZERO; NS];
            group_products(tab, &a[g * GW..(g + 1) * GW], &b[g * GW..(g + 1) * GW], &mut p);
            to_v(&mut p, &mut v, fast);
            AdditiveNttF128::zook_add_scaled(&mut acc, &v, w[g]);
            acc
        }).reduce(|| vec![F128::ZERO; NS], |mut x, y| { for i in 0..NS { x[i] = fx(x[i], y[i]); } x })
}

/// Stored variant: phase 1 writes p1,p2,p3 for every word (per group: 3 x 128 u64); phase 2 transposes and accumulates.
fn stored_p1(tab: &Tab, a: &[u64], b: &[u64], out: &mut [u64]) {
    out.par_chunks_mut(3 * GW).enumerate().with_min_len(64).for_each(|(g, o)| {
        for j in 0..GW {
            let (x, y) = (a[g * GW + j], b[g * GW + j]);
            let q = prod(x, tab.ext(x), y, tab.ext(y));
            o[j] = q[0]; o[GW + j] = q[1]; o[2 * GW + j] = q[2];
        }
    });
}
fn stored_p2(st: &[u64], w: &[F128]) -> Vec<F128> {
    (0..w.len()).into_par_iter().with_min_len(64).fold(
        || vec![F128::ZERO; NS],
        |mut acc, g| {
            let o = &st[g * 3 * GW..(g + 1) * 3 * GW];
            let mut p = [[[0u64; 64]; 2]; 3];
            for t in 0..3 { for h in 0..2 { p[t][h].copy_from_slice(&o[t * GW + h * 64..t * GW + h * 64 + 64]); } }
            let mut v = [F128::ZERO; NS];
            to_v(&mut p, &mut v, true);
            AdditiveNttF128::zook_add_scaled(&mut acc, &v, w[g]);
            acc
        }).reduce(|| vec![F128::ZERO; NS], |mut x, y| { for i in 0..NS { x[i] = fx(x[i], y[i]); } x })
}


// ---------- variant "gfni": byte planes, affine extension, bit-transpose output (AVX-512 VBMI + GFNI) ----------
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
    /// u_t output bytes for t = 1, 2 (8 bytes each) and t = 3 (4 bytes): e[0..8], e[8..16], e[16..20].
    #[inline(always)]
    pub unsafe fn extend(k: &K, z: &[__m512i; 8]) -> [__m512i; 20] { unsafe {
        let mut e = [_mm512_setzero_si512(); 20];
        for o in 0..20 {
            let (t, r) = (o / 8, o % 8);
            let base = t * 64 + r * 8;
            let mut x0 = _mm512_gf2p8affine_epi64_epi8::<0>(z[0], k.m[base]);
            let mut x1 = _mm512_gf2p8affine_epi64_epi8::<0>(z[1], k.m[base + 1]);
            for j in (2..8).step_by(2) {
                x0 = _mm512_xor_si512(x0, _mm512_gf2p8affine_epi64_epi8::<0>(z[j], k.m[base + j]));
                x1 = _mm512_xor_si512(x1, _mm512_gf2p8affine_epi64_epi8::<0>(z[j + 1], k.m[base + j + 1]));
            }
            e[o] = _mm512_xor_si512(x0, x1);
        }
        e
    } }
    #[inline(always)]
    fn and(x: __m512i, y: __m512i) -> __m512i { unsafe { _mm512_and_si512(x, y) } }
    #[inline(always)]
    fn xor(x: __m512i, y: __m512i) -> __m512i { unsafe { _mm512_xor_si512(x, y) } }
    /// 64 words of a and b -> out[s] = 64-bit slice of suffix bit s (bit m = word m), s < 160.
    #[inline(always)]
    pub unsafe fn half(k: &K, a: *const u64, b: *const u64, out: *mut u64) { unsafe {
        let (za, zb) = (planes(k, a), planes(k, b));
        let (ua, ub) = (extend(k, &za), extend(k, &zb));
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
            let g = _mm512_gf2p8affine_epi64_epi8::<0>(k.eye, q);
            _mm512_storeu_epi64(out.add(8 * o).cast(), _mm512_permutexvar_epi8(k.perm_out, g));
        }
    } }
}
#[cfg(target_arch = "x86_64")]
fn group_v_gfni(k: &g::K, a: &[u64], b: &[u64], v: &mut [F128; NS]) {
    let mut h0 = [0u64; 160]; let mut h1 = [0u64; 160];
    unsafe { g::half(k, a.as_ptr(), b.as_ptr(), h0.as_mut_ptr()); g::half(k, a.as_ptr().add(64), b.as_ptr().add(64), h1.as_mut_ptr()); }
    for s in 0..NS { v[s] = F128 { lo: h0[s], hi: h1[s] }; }
}
#[cfg(target_arch = "x86_64")]
fn streamed_gfni(k: &g::K, a: &[u64], b: &[u64], w: &[F128]) -> Vec<F128> {
    (0..w.len()).into_par_iter().with_min_len(64).fold(
        || vec![F128::ZERO; NS],
        |mut acc, gi| {
            let mut v = [F128::ZERO; NS];
            group_v_gfni(k, &a[gi * GW..(gi + 1) * GW], &b[gi * GW..(gi + 1) * GW], &mut v);
            AdditiveNttF128::zook_add_scaled(&mut acc, &v, w[gi]);
            acc
        }).reduce(|| vec![F128::ZERO; NS], |mut x, y| { for i in 0..NS { x[i] = fx(x[i], y[i]); } x })
}

fn data(ng: usize, seed: u64) -> (Vec<u64>, Vec<u64>, Vec<F128>) {
    let n = ng * GW;
    let mut a = vec![0u64; n];
    let mut b = vec![0u64; n];
    a.par_chunks_mut(1 << 16).enumerate().for_each(|(i, c)| { let mut r = Rng(seed ^ (i as u64) << 20); for x in c { *x = r.next(); } });
    b.par_chunks_mut(1 << 16).enumerate().for_each(|(i, c)| { let mut r = Rng(!seed ^ (i as u64) << 21); for x in c { *x = r.next(); } });
    let mut r = Rng(seed.wrapping_mul(3));
    let w = (0..ng).map(|_| r.f()).collect();
    (a, b, w)
}
fn stats(mut v: Vec<f64>) -> String {
    v.sort_by(|x, y| x.partial_cmp(y).unwrap());
    format!("median {:.3} ms  min {:.3}  max {:.3}  (n={})", v[v.len() / 2] * 1e3, v[0] * 1e3, v[v.len() - 1] * 1e3, v.len())
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let mode = args.get(1).map(String::as_str).unwrap_or("check");
    let reps: usize = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(7);
    let tab = Tab::new();
    println!("AG STAGE SCREEN ONLY mode={mode} threads={}", rayon::current_num_threads());
    match mode {
        "check" => {
            let mut r = Rng(1);
            let mut ok = true;
            for _ in 0..10_000 {
                let (a1, a2, b) = (r.next(), r.next(), r.next());
                let p = ag_product(a1, b);
                ok &= p == ag_product(b, a1);
                let s = ag_product(a1 ^ a2, b); let q = ag_product(a2, b);
                ok &= (0..3).all(|t| s[t] == p[t] ^ q[t]);
                let s2 = ag_product(b, a1 ^ a2); let q2 = ag_product(b, a2);
                ok &= (0..3).all(|t| s2[t] == p[t] ^ q2[t]);
                let e = ext_ref(a1); let f = tab.ext(a1);
                ok &= e[1] == f[0] && e[2] == f[1] && e[3] == f[2];
                // product-systematic: low 64 output coordinates would be a & b (not part of the suffix)
            }
            println!("scalar reference: symmetric, bilinear, table extension equal on 10000 inputs: {ok}");
            let mut tr_ok = true;
            for _ in 0..1000 { let mut m = [0u64; 64]; for x in m.iter_mut() { *x = r.next(); } let mut n = m; tr64(&mut m); tr64_naive(&mut n); tr_ok &= m == n; }
            println!("fast transpose equals naive on 1000 matrices: {tr_ok}");
            let (a, b, w) = data(4096, 7);
            let t = Instant::now(); let reference = acc_ref(&a, &b, &w); let tr = t.elapsed().as_secs_f64();
            let k1 = streamed(&tab, &a, &b, &w, false);
            let k2 = streamed(&tab, &a, &b, &w, true);
            let mut st = vec![0u64; 3 * a.len()]; stored_p1(&tab, &a, &b, &mut st); let k3 = stored_p2(&st, &w);
            let gk = g::K::new(&gfni_mats());
            let k4 = streamed_gfni(&gk, &a, &b, &w);
            let eq = |k: &Vec<F128>| k.iter().zip(&reference).all(|(x, y)| x.lo == y.lo && x.hi == y.hi);
            println!("4096 groups vs scalar reference ({tr:.1} s): streamed/naive-transpose {}  streamed/fast {}  stored {}  gfni {}", eq(&k1), eq(&k2), eq(&k3), eq(&k4));
            let all = ok && tr_ok && eq(&k1) && eq(&k2) && eq(&k3) && eq(&k4);
            println!("RESULT check: {}", if all { "PASS" } else { "FAIL" });
        }
        "full" | "full-naive" => {
            let fast = mode == "full";
            let (a, b, w) = data(NGROUPS, 11);
            let mut times = vec![];
            for i in 0..reps + 2 {
                let t = Instant::now(); let acc = streamed(&tab, &a, &b, &w, fast); black_box(&acc);
                let e = t.elapsed().as_secs_f64(); if i >= 2 { times.push(e); }
            }
            println!("streamed ({}) words/arm {}: {}", if fast { "word transpose" } else { "naive transpose" }, a.len(), stats(times));
        }
        "gfni" => {
            let gk = g::K::new(&gfni_mats());
            let (a, b, w) = data(NGROUPS, 11);
            let mut times = vec![];
            for i in 0..reps + 2 {
                let t = Instant::now(); let acc = streamed_gfni(&gk, &a, &b, &w); black_box(&acc);
                let e = t.elapsed().as_secs_f64(); if i >= 2 { times.push(e); }
            }
            println!("streamed (gfni) words/arm {}: {}", a.len(), stats(times));
        }
        "steps-gfni" => {
            let gk = g::K::new(&gfni_mats());
            let ng = 64; let n = ng * GW; let rounds = 2000;
            let (a, b, w) = data(ng, 5);
            let mut vs = vec![[F128::ZERO; NS]; ng];
            let mut acc = vec![F128::ZERO; NS];
            let per = |e: f64| e / (rounds * n) as f64 * 1e9;
            let (mut t_ext, mut t_half, mut t_acc) = (vec![], vec![], vec![]);
            for _ in 0..7 {
                let t = Instant::now();
                for _ in 0..rounds { for h in 0..2 * ng { unsafe {
                    let za = g::planes(&gk, black_box(a.as_ptr().add(64 * h))); let zb = g::planes(&gk, black_box(b.as_ptr().add(64 * h)));
                    black_box(g::extend(&gk, &za)); black_box(g::extend(&gk, &zb));
                } } }
                t_ext.push(per(t.elapsed().as_secs_f64()));
                let t = Instant::now();
                for _ in 0..rounds { for gi in 0..ng { group_v_gfni(&gk, black_box(&a[gi * GW..(gi + 1) * GW]), &b[gi * GW..(gi + 1) * GW], &mut vs[gi]); } black_box(&vs); }
                t_half.push(per(t.elapsed().as_secs_f64()));
                let t = Instant::now();
                for _ in 0..rounds { for gi in 0..ng { AdditiveNttF128::zook_add_scaled(&mut acc, black_box(&vs[gi]), w[gi]); } black_box(&acc); }
                t_acc.push(per(t.elapsed().as_secs_f64()));
            }
            for (name, mut v) in [("planes + affine extension, a and b", t_ext), ("whole suffix incl. products and output transpose", t_half), ("accumulation (zook_add_scaled)", t_acc)] {
                v.sort_by(|x, y| x.partial_cmp(y).unwrap()); println!("one thread, in cache (gfni): {name:<50} {:.3} ns/word (median of 7; min {:.3})", v[3], v[0]);
            }
        }
        "stored" => {
            let (a, b, w) = data(NGROUPS, 11);
            let mut st = vec![0u64; 3 * a.len()];
            st.par_chunks_mut(1 << 16).for_each(|c| c.fill(1)); // touch
            let (mut t1, mut t2, mut tt) = (vec![], vec![], vec![]);
            for i in 0..reps + 2 {
                let t = Instant::now(); stored_p1(&tab, &a, &b, &mut st); let e1 = t.elapsed().as_secs_f64();
                let t = Instant::now(); let acc = stored_p2(&st, &w); black_box(&acc); let e2 = t.elapsed().as_secs_f64();
                if i >= 2 { t1.push(e1); t2.push(e2); tt.push(e1 + e2); }
            }
            println!("stored phase 1 (write suffix, {} MiB): {}", st.len() * 8 >> 20, stats(t1));
            println!("stored phase 2 (transpose + accumulate): {}", stats(t2));
            println!("stored total: {}", stats(tt));
        }
        "steps" => {
            // one thread, in cache: 64 groups = 8192 words per arm (128 KiB in a + b)
            let ng = 64; let n = ng * GW; let rounds = 400;
            let (a, b, w) = data(ng, 5);
            let mut ua = vec![[0u64; 3]; n]; let mut ub = vec![[0u64; 3]; n];
            let mut ps = vec![[[[0u64; 64]; 2]; 3]; ng];
            let mut vs = vec![[F128::ZERO; NS]; ng];
            let mut acc = vec![F128::ZERO; NS];
            let per = |e: f64| e / (rounds * n) as f64 * 1e9;
            let mut res: Vec<(&str, Vec<f64>)> = vec![("table step (u for a and b)", vec![]), ("products", vec![]), ("transpose (word method)", vec![]), ("transpose (naive bit loop)", vec![]), ("accumulation (zook_add_scaled)", vec![])];
            for _ in 0..7 {
                let t = Instant::now();
                for _ in 0..rounds { for i in 0..n { ua[i] = tab.ext(black_box(a[i])); ub[i] = tab.ext(black_box(b[i])); } black_box(&ua); black_box(&ub); }
                res[0].1.push(per(t.elapsed().as_secs_f64()));
                let t = Instant::now();
                for _ in 0..rounds { for g in 0..ng { for h in 0..2 { for j in 0..64 {
                    let i = g * GW + h * 64 + j; let q = prod(a[i], ua[i], b[i], ub[i]);
                    ps[g][0][h][j] = q[0]; ps[g][1][h][j] = q[1]; ps[g][2][h][j] = q[2];
                } } } black_box(&ps); }
                res[1].1.push(per(t.elapsed().as_secs_f64()));
                for (k, fast) in [(2, true), (3, false)] {
                    let t = Instant::now();
                    for _ in 0..rounds { for g in 0..ng { let mut p = black_box(ps[g]); to_v(&mut p, &mut vs[g], fast); } black_box(&vs); }
                    res[k].1.push(per(t.elapsed().as_secs_f64()));
                }
                let t = Instant::now();
                for _ in 0..rounds { for g in 0..ng { AdditiveNttF128::zook_add_scaled(&mut acc, black_box(&vs[g]), w[g]); } black_box(&acc); }
                res[4].1.push(per(t.elapsed().as_secs_f64()));
            }
            for (name, mut v) in res { v.sort_by(|x, y| x.partial_cmp(y).unwrap()); println!("one thread, in cache: {name:<32} {:.3} ns/word (median of 7; min {:.3})", v[3], v[0]); }
        }
        _ => eprintln!("modes: check | full | full-naive | gfni | stored | steps | steps-gfni"),
    }
}
