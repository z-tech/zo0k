//! Exact alternative to the 64-bit -> 64 GF(256) lookup transform.
//! T = FFT_{0x40} o IFFT_0. The adjacent size-64 root butterflies collapse.
//! This is an experimental prover-only scheduling change: no new algebra.

use flock_core::field::F8;
use flock_core::ntt::{AdditiveNttGf8, InvNttTableByteSingleGf8};

#[repr(C, align(64))]
pub struct DirectTPlan {
    inv: [[u8; 64]; 5],
    fwd: [[u8; 64]; 5],
    root: [u8; 64],
    perm: [[u8; 64]; 4],
    affine: Option<&'static AffineTPlan>,
}

impl DirectTPlan {
    fn new() -> Self {
        let s = AdditiveNttGf8::new(6, F8::ZERO);
        let l = AdditiveNttGf8::new(6, F8(0x40));
        assert_eq!(s.twiddles()[0], F8::ZERO);
        static AFFINE: std::sync::LazyLock<AffineTPlan> = std::sync::LazyLock::new(AffineTPlan::new);
        let affine = if matches!(std::env::var("ZC_AB_DIRECT").ok().as_deref(), Some("2" | "3")) { Some(&*AFFINE) } else { None };
        let mut p = Self { inv: [[0; 64]; 5], fwd: [[0; 64]; 5], root: [l.twiddles()[0].0; 64], perm: [[0; 64]; 4], affine };
        for stage in 0..5 {
            let h = 1 << stage;
            for i in 0..64 {
                let idx = 64 / (2 * h) + i / (2 * h) - 1;
                p.inv[stage][i] = s.twiddles()[idx].0;
                // Forward outputs are low + lambda*high, low + (lambda+1)*high.
                p.fwd[stage][i] = l.twiddles()[idx].0 ^ ((i & h != 0) as u8);
                if stage < 4 { p.perm[stage][i] = ((i ^ h) & 15) as u8; }
            }
        }
        p
    }

    /// Independent scalar evaluation of this exact factorization, also usable
    /// on non-x86 hosts. Intended for the startup oracle, not timed generation.
    pub fn scalar(&self, bits: u64) -> [u8; 64] {
        let mut v: [u8; 64] = std::array::from_fn(|i| ((bits >> i) & 1) as u8);
        for stage in 0..5 {
            let h = 1 << stage;
            for base in (0..64).step_by(2 * h) { for i in 0..h {
                let lo = base + i; let hi = lo + h;
                v[hi] ^= v[lo];
                v[lo] ^= (F8(v[hi]) * F8(self.inv[stage][lo])).0;
            } }
        }
        for i in 0..32 {
            let p = (F8(v[i] ^ v[i + 32]) * F8(self.root[i])).0;
            v[i] ^= p; v[i + 32] ^= p;
        }
        for stage in (0..5).rev() {
            let h = 1 << stage;
            for base in (0..64).step_by(2 * h) { for i in 0..h {
                let lo = base + i; let hi = lo + h;
                v[lo] ^= (F8(v[hi]) * F8(self.fwd[stage][lo])).0;
                v[hi] ^= v[lo];
            } }
        }
        v
    }

    /// Check the complete binary-linear map, not a sampled witness. On the
    /// target CPU also check the vector implementation against every column.
    pub fn validate(&self, inv: &InvNttTableByteSingleGf8) {
        assert_eq!((inv.k, inv.ell, inv.n_chunks), (6, 64, 8));
        for i in 0..64 {
            let bits = 1u64 << i;
            let mut want = [F8::ZERO; 64];
            inv.apply_scalar(&bits.to_le_bytes(), &mut want);
            let want = want.map(|x| x.0);
            assert_eq!(self.scalar(bits), want, "direct T scalar column {i}");
            #[cfg(target_arch = "x86_64")]
            unsafe {
                use core::arch::x86_64::*;
                let mut got = [0u8; 64];
                _mm512_storeu_si512(got.as_mut_ptr().cast(), self.apply(bits));
                assert_eq!(got, want, "direct T vector column {i}");
            }
        }
        if let Some(p) = self.affine { p.validate(inv); }
    }

    #[cfg(target_arch = "x86_64")]
    #[inline(always)]
    unsafe fn apply(&self, bits: u64) -> core::arch::x86_64::__m512i {
        use core::arch::x86_64::*;
        unsafe {
            let mut v = _mm512_maskz_set1_epi8(bits, 1);
            macro_rules! inverse { ($s:literal, $h:literal, $mask:expr) => {{
                let sw = permute::<$h>(v, self.perm.as_ptr().cast::<u8>().add($s * 64));
                let sum = _mm512_xor_si512(v, sw);
                let lam = _mm512_load_si512(self.inv[$s].as_ptr().cast());
                let lo = _mm512_xor_si512(v, _mm512_gf2p8mul_epi8(sum, lam));
                v = _mm512_mask_blend_epi8($mask, lo, sum);
            }}; }
            inverse!(0, 1, 0xaaaa_aaaa_aaaa_aaaau64);
            inverse!(1, 2, 0xcccc_cccc_cccc_ccccu64);
            inverse!(2, 4, 0xf0f0_f0f0_f0f0_f0f0u64);
            inverse!(3, 8, 0xff00_ff00_ff00_ff00u64);
            inverse!(4, 16, 0xffff_0000_ffff_0000u64);
            let sw = _mm512_shuffle_i64x2::<0x4e>(v, v);
            let lam = _mm512_load_si512(self.root.as_ptr().cast());
            v = _mm512_xor_si512(v, _mm512_gf2p8mul_epi8(_mm512_xor_si512(v, sw), lam));
            macro_rules! forward { ($s:literal, $h:literal, $mask:expr) => {{
                let sw = permute::<$h>(v, self.perm.as_ptr().cast::<u8>().add($s * 64));
                let lo = _mm512_mask_blend_epi8($mask, v, sw);
                let hi = _mm512_mask_blend_epi8($mask, sw, v);
                let lam = _mm512_load_si512(self.fwd[$s].as_ptr().cast());
                v = _mm512_xor_si512(lo, _mm512_gf2p8mul_epi8(hi, lam));
            }}; }
            forward!(4, 16, 0xffff_0000_ffff_0000u64);
            forward!(3, 8, 0xff00_ff00_ff00_ff00u64);
            forward!(2, 4, 0xf0f0_f0f0_f0f0_f0f0u64);
            forward!(1, 2, 0xcccc_cccc_cccc_ccccu64);
            forward!(0, 1, 0xaaaa_aaaa_aaaa_aaaau64);
            v
        }
    }

    /// The same eight K-row products and polynomial-basis weighting as the
    /// incumbent dense kernel. Output uses its existing non-temporal contract.
    #[cfg(target_arch = "x86_64")]
    #[inline(never)]
    #[target_feature(enable = "avx512f,avx512bw,gfni")]
    pub unsafe fn project(&self, a: &[u8; 64], b: &[u8; 64], out: &mut [u8; 64]) {
        use core::arch::x86_64::*;
        unsafe {
            if let Some(p) = self.affine { p.project(a, b, out); return; }
            let read = |p: &[u8; 64], k: usize| (p.as_ptr().add(8*k) as *const u64).read_unaligned();
            let mut acc = _mm512_gf2p8mul_epi8(self.apply(read(a, 7)), self.apply(read(b, 7)));
            let x = _mm512_set1_epi8(2);
            for k in (0..7).rev() {
                let p = _mm512_gf2p8mul_epi8(self.apply(read(a, k)), self.apply(read(b, k)));
                acc = _mm512_xor_si512(_mm512_gf2p8mul_epi8(acc, x), p);
            }
            assert_eq!(out.as_ptr() as usize % 64, 0);
            _mm512_stream_si512(out.as_mut_ptr().cast(), acc);
        }
    }
}

#[cfg(target_arch = "x86_64")]
#[inline(always)]
unsafe fn permute<const H: usize>(v: core::arch::x86_64::__m512i, p: *const u8) -> core::arch::x86_64::__m512i {
    use core::arch::x86_64::*;
    unsafe {
        if H == 16 { _mm512_shuffle_i64x2::<0xb1>(v, v) }
        else { _mm512_shuffle_epi8(v, _mm512_load_si512(p.cast())) }
    }
}

/// Call once before the generator, then thread the returned shared plan into
/// its compact-window loop. The table is checked once for every caller;
/// callers must not pass an unvalidated arbitrary inverse table afterward.
pub fn prepare(inv: &InvNttTableByteSingleGf8) -> Option<&'static DirectTPlan> {
    if !matches!(std::env::var("ZC_AB_DIRECT").ok().as_deref(), Some("1" | "2" | "3")) { return None; }
    #[cfg(target_arch = "x86_64")]
    {
        assert!(is_x86_feature_detected!("avx512f") && is_x86_feature_detected!("avx512bw") && is_x86_feature_detected!("gfni"));
        if matches!(std::env::var("ZC_AB_DIRECT").ok().as_deref(), Some("2" | "3")) { assert!(is_x86_feature_detected!("avx512vbmi")); }
    }
    static P: std::sync::LazyLock<DirectTPlan> = std::sync::LazyLock::new(DirectTPlan::new);
    static VERIFIED: std::sync::Once = std::sync::Once::new();
    VERIFIED.call_once(|| P.validate(inv));
    Some(&P)
}

/// Eight K rows occupy the eight bytes of each qword. Every affine
/// instruction applies eight distinct 8x8 matrices, one per output lane j,
/// to all eight K bytes simultaneously. No witness-indexed table read.
#[repr(C, align(64))]
struct AffineTPlan {
    matrix: [[u64; 8]; 64], // [group of 8 output lanes * 8 + input byte][lane]
    broadcast: [[u8; 64]; 8],
    weight: [u8; 64],
    pack: [u8; 64],
    kara: [[u64; 8]; 27],
    karatsuba: bool,
}

impl AffineTPlan {
    fn new() -> Self {
        let s = AdditiveNttGf8::new(6, F8::ZERO);
        let l = AdditiveNttGf8::new(6, F8(0x40));
        let mut columns = [[0u8; 64]; 64];
        for bit in 0..64 {
            let mut v = [F8::ZERO; 64]; v[bit] = F8::ONE;
            s.inverse(&mut v); l.forward(&mut v);
            columns[bit] = v.map(|x| x.0);
        }
        let mut p = Self { matrix: [[0; 8]; 64], broadcast: [[0; 64]; 8], weight: [0; 64], pack: [0; 64], kara: [[0; 8]; 27], karatsuba: std::env::var("ZC_AB_DIRECT").ok().as_deref() == Some("3") };
        for g in 0..8 { for b in 0..8 { for lane in 0..8 {
            // Intel GFNI: output bit r is parity(input & matrix.byte[7-r]).
            for r in 0..8 { for c in 0..8 {
                p.matrix[g * 8 + b][lane] |= (((columns[b * 8 + c][g * 8 + lane] >> r) & 1) as u64) << (8 * (7-r) + c);
            } }
        } } }
        for b in 0..8 { for i in 0..64 { p.broadcast[b][i] = (8 * (i % 8) + b) as u8; } }
        for i in 0..64 { p.weight[i] = 1 << (i % 8); p.pack[i] = (8 * (i % 8)) as u8; }
        // XOR-circulant in the byte index: this assertion exhausts all 64
        // matrix blocks, independently of the input or subsequent tests.
        for g in 0..8 { for b in 0..8 { assert_eq!(p.matrix[g*8+b], p.matrix[(g^b)*8]); } }
        fn leaves(m: &[[u64; 8]], out: &mut Vec<[u64; 8]>) {
            if m.len() == 1 { out.push(m[0]); return; }
            let h = m.len()/2;
            leaves(&m[..h], out); leaves(&m[h..], out);
            let sum: Vec<[u64; 8]> = (0..h).map(|i| std::array::from_fn(|j| m[i][j] ^ m[h+i][j])).collect();
            leaves(&sum, out);
        }
        let mut coeff = Vec::new(); let base: [[u64; 8]; 8] = std::array::from_fn(|g| p.matrix[g*8]);
        leaves(&base, &mut coeff); p.kara.copy_from_slice(&coeff);
        p
    }

    fn validate(&self, inv: &InvNttTableByteSingleGf8) {
        fn affine(x: u8, m: u64) -> u8 {
            (0..8).fold(0u8, |y, r| y | (((((m >> (8*(7-r))) as u8) & x).count_ones() as u8 & 1) << r))
        }
        fn conv(v: &[u8], m: &[u64]) -> Vec<u8> {
            if v.len() == 1 { return vec![affine(v[0], m[0])]; }
            let h = v.len()/2; let third = m.len()/3;
            let p = conv(&v[..h], &m[..third]); let q = conv(&v[h..], &m[third..2*third]);
            let sum: Vec<u8> = (0..h).map(|i| v[i]^v[h+i]).collect();
            let s = conv(&sum, &m[2*third..]);
            (0..2*h).map(|i| p[i%h]^q[i%h]^if i<h {0} else {s[i%h]}).collect()
        }
        for bit in 0..64 {
            let mut want = [F8::ZERO; 64];
            inv.apply_scalar(&(1u64 << bit).to_le_bytes(), &mut want);
            for j in 0..64 {
                let m = self.matrix[(j / 8) * 8 + bit / 8][j % 8];
                let got = (0..8).fold(0u8, |x, r| x | ((((m >> (8 * (7-r))) as u8 & (1 << (bit % 8))).count_ones() as u8 & 1) << r));
                assert_eq!(got, want[j].0, "affine T column {bit}, lane {j}");
            }
            if self.karatsuba {
                let mut bytes = [0u8; 8]; bytes[bit/8] = 1 << (bit%8);
                for lane in 0..8 {
                    let m: Vec<u64> = self.kara.iter().map(|row| row[lane]).collect();
                    let got = conv(&bytes, &m);
                    for g in 0..8 { assert_eq!(got[g], want[g*8+lane].0, "Karatsuba scalar column {bit}, output {g}/{lane}"); }
                }
            }
        }
        #[cfg(target_arch = "x86_64")]
        unsafe {
            if self.karatsuba {
                use core::arch::x86_64::*;
                // Eight batches cover all 64 basis columns, with the eight
                // K rows exercised independently within each vector byte.
                for batch in 0..8 {
                    let mut a = [0u8; 64];
                    for k in 0..8 { a[k*8..k*8+8].copy_from_slice(&(1u64 << (batch*8+k)).to_le_bytes()); }
                    let got = self.transform_kara(&a);
                    let mut want = [[F8::ZERO; 64]; 8];
                    for k in 0..8 { inv.apply_scalar(&a[k*8..k*8+8], &mut want[k]); }
                    for g in 0..8 { let mut bytes = [0u8; 64]; _mm512_storeu_si512(bytes.as_mut_ptr().cast(), got[g]);
                        for j in 0..8 { for k in 0..8 { assert_eq!(bytes[j*8+k], want[k][g*8+j].0, "Karatsuba basis batch {batch}, output {g}/{j}, K{k}"); } }
                    }
                }
            }
            // This verifies the hardware affine operand orientation and the
            // full bilinear weighted reduction, including K-row transposes.
            #[repr(C, align(64))] struct Out([u8; 64]);
            let mut seed = 0x8e5b_701d_928f_3ac7u64;
            for trial in 0..32 {
                let mut a = [0u8; 64]; let mut b = [0u8; 64];
                for v in a.iter_mut().chain(b.iter_mut()) {
                    seed ^= seed << 13; seed ^= seed >> 7; seed ^= seed << 17; *v = seed as u8;
                }
                let mut want = [F8::ZERO; 64];
                for k in 0..8 {
                    let mut av = [F8::ZERO; 64]; let mut bv = av;
                    inv.apply_scalar(&a[k*8..k*8+8], &mut av);
                    inv.apply_scalar(&b[k*8..k*8+8], &mut bv);
                    for j in 0..64 { want[j] += F8(1 << k) * av[j] * bv[j]; }
                }
                let mut got = Out([0; 64]); self.project(&a, &b, &mut got.0);
                core::arch::x86_64::_mm_sfence();
                assert_eq!(got.0, want.map(|x| x.0), "affine AB window {trial}");
            }
        }
    }

    #[cfg(target_arch = "x86_64")]
    #[inline(never)]
    #[target_feature(enable = "avx512f,avx512bw,avx512vbmi,gfni")]
    unsafe fn project(&self, a: &[u8; 64], b: &[u8; 64], out: &mut [u8; 64]) {
        use core::arch::x86_64::*;
        unsafe {
            if self.karatsuba { self.project_kara(a, b, out); return; }
            let a = _mm512_loadu_si512(a.as_ptr().cast());
            let b = _mm512_loadu_si512(b.as_ptr().cast());
            macro_rules! expand { ($n:literal) => {{
                let ix = _mm512_load_si512(self.broadcast[$n].as_ptr().cast());
                (_mm512_permutexvar_epi8(ix, a), _mm512_permutexvar_epi8(ix, b))
            }}; }
            let (a0, b0) = expand!(0); let (a1, b1) = expand!(1);
            let (a2, b2) = expand!(2); let (a3, b3) = expand!(3);
            let (a4, b4) = expand!(4); let (a5, b5) = expand!(5);
            let (a6, b6) = expand!(6); let (a7, b7) = expand!(7);
            let weights = _mm512_load_si512(self.weight.as_ptr().cast());
            let pack = _mm512_load_si512(self.pack.as_ptr().cast());
            let mut result = _mm512_setzero_si512();
            for g in 0..8 {
                let m = _mm512_load_si512(self.matrix[g*8].as_ptr().cast());
                let mut xa = _mm512_gf2p8affine_epi64_epi8::<0>(a0, m);
                let mut xb = _mm512_gf2p8affine_epi64_epi8::<0>(b0, m);
                macro_rules! step { ($n:literal, $av:ident, $bv:ident) => {{
                    let m = _mm512_load_si512(self.matrix[g*8+$n].as_ptr().cast());
                    xa = _mm512_xor_si512(xa, _mm512_gf2p8affine_epi64_epi8::<0>($av, m));
                    xb = _mm512_xor_si512(xb, _mm512_gf2p8affine_epi64_epi8::<0>($bv, m));
                }}; }
                step!(1, a1, b1); step!(2, a2, b2); step!(3, a3, b3);
                step!(4, a4, b4); step!(5, a5, b5); step!(6, a6, b6); step!(7, a7, b7);
                let product = _mm512_gf2p8mul_epi8(xa, xb);
                let mut sum = _mm512_gf2p8mul_epi8(product, weights);
                sum = _mm512_xor_si512(sum, _mm512_srli_epi64::<32>(sum));
                sum = _mm512_xor_si512(sum, _mm512_srli_epi64::<16>(sum));
                sum = _mm512_xor_si512(sum, _mm512_srli_epi64::<8>(sum));
                let packed = _mm512_permutexvar_epi8(pack, sum);
                result = _mm512_mask_mov_epi64(result, 1 << g, packed);
            }
            assert_eq!(out.as_ptr() as usize % 64, 0);
            _mm512_stream_si512(out.as_mut_ptr().cast(), result);
        }
    }

    #[cfg(target_arch = "x86_64")]
    #[inline(never)]
    #[target_feature(enable = "avx512f,avx512bw,avx512vbmi,gfni")]
    unsafe fn transform_kara(&self, a: &[u8; 64]) -> [core::arch::x86_64::__m512i; 8] {
        use core::arch::x86_64::*;
        unsafe {
            let av = _mm512_loadu_si512(a.as_ptr().cast());
            let v: [__m512i; 8] = std::array::from_fn(|i| _mm512_permutexvar_epi8(_mm512_load_si512(self.broadcast[i].as_ptr().cast()), av));
            let p = self.kara.as_ptr().cast::<__m512i>();
            let lo = conv4([v[0],v[1],v[2],v[3]], p);
            let hi = conv4([v[4],v[5],v[6],v[7]], p.add(9));
            let sum = conv4([
                _mm512_xor_si512(v[0],v[4]), _mm512_xor_si512(v[1],v[5]),
                _mm512_xor_si512(v[2],v[6]), _mm512_xor_si512(v[3],v[7]),
            ], p.add(18));
            let r0 = _mm512_xor_si512(lo[0],hi[0]); let r1 = _mm512_xor_si512(lo[1],hi[1]);
            let r2 = _mm512_xor_si512(lo[2],hi[2]); let r3 = _mm512_xor_si512(lo[3],hi[3]);
            [r0,r1,r2,r3, _mm512_xor_si512(sum[0],r0),_mm512_xor_si512(sum[1],r1),_mm512_xor_si512(sum[2],r2),_mm512_xor_si512(sum[3],r3)]
        }
    }

    #[cfg(target_arch = "x86_64")]
    #[inline(never)]
    #[target_feature(enable = "avx512f,avx512bw,avx512vbmi,gfni")]
    unsafe fn project_kara(&self, a: &[u8; 64], b: &[u8; 64], out: &mut [u8; 64]) {
        use core::arch::x86_64::*;
        unsafe {
            let av = self.transform_kara(a); let bv = self.transform_kara(b);
            let weights = _mm512_load_si512(self.weight.as_ptr().cast());
            let pack = _mm512_load_si512(self.pack.as_ptr().cast());
            let mut result = _mm512_setzero_si512();
            macro_rules! reduce { ($g:literal) => {{
                let product = _mm512_gf2p8mul_epi8(av[$g], bv[$g]);
                let mut sum = _mm512_gf2p8mul_epi8(product, weights);
                sum = _mm512_xor_si512(sum, _mm512_srli_epi64::<32>(sum));
                sum = _mm512_xor_si512(sum, _mm512_srli_epi64::<16>(sum));
                sum = _mm512_xor_si512(sum, _mm512_srli_epi64::<8>(sum));
                let packed = _mm512_permutexvar_epi8(pack, sum);
                result = _mm512_mask_mov_epi64(result, 1 << $g, packed);
            }}; }
            reduce!(0); reduce!(1); reduce!(2); reduce!(3); reduce!(4); reduce!(5); reduce!(6); reduce!(7);
            assert_eq!(out.as_ptr() as usize % 64, 0);
            _mm512_stream_si512(out.as_mut_ptr().cast(), result);
        }
    }
}

#[cfg(target_arch = "x86_64")]
#[inline(always)]
unsafe fn conv2(v: [core::arch::x86_64::__m512i; 2], m: *const core::arch::x86_64::__m512i) -> [core::arch::x86_64::__m512i; 2] {
    let lo; let hi; let _tmp: core::arch::x86_64::__m512i;
    unsafe {
        core::arch::asm!(
            "vpxorq {tmp}, {a}, {b}",
            "vgf2p8affineqb {lo}, {a}, [{m}], 0",
            "vgf2p8affineqb {hi}, {b}, [{m} + 64], 0",
            "vpxorq {lo}, {lo}, {hi}",
            "vgf2p8affineqb {hi}, {tmp}, [{m} + 128], 0",
            "vpxorq {hi}, {hi}, {lo}",
            a = in(zmm_reg) v[0], b = in(zmm_reg) v[1], m = in(reg) m,
            lo = out(zmm_reg) lo, hi = out(zmm_reg) hi, tmp = out(zmm_reg) _tmp,
            options(pure, readonly, nostack, preserves_flags));
        [lo, hi]
    }
}

#[cfg(target_arch = "x86_64")]
#[inline(always)]
unsafe fn conv4(v: [core::arch::x86_64::__m512i; 4], m: *const core::arch::x86_64::__m512i) -> [core::arch::x86_64::__m512i; 4] {
    use core::arch::x86_64::*;
    unsafe {
        let p = conv2([v[0],v[1]], m);
        let q = conv2([v[2],v[3]], m.add(3));
        let s = conv2([_mm512_xor_si512(v[0],v[2]), _mm512_xor_si512(v[1],v[3])], m.add(6));
        let lo0 = _mm512_xor_si512(p[0],q[0]); let lo1 = _mm512_xor_si512(p[1],q[1]);
        [lo0,lo1,_mm512_xor_si512(s[0],lo0),_mm512_xor_si512(s[1],lo1)]
    }
}

