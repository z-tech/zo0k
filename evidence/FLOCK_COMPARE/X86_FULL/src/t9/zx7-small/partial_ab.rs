//! Fixed canonical-residual A-row pruning for compact q4 round-one AB.
//!
//! Windows 2 and 29 are enabled by default; ZC_AB_PARTIAL=0 disables them. Add
//! ZC_AB_PARTIAL30=1 to select window 30 too. Window 30 is separate because
//! the incumbent checked-static-B dispatcher already specializes this window.
//! No B mask, witness distribution, or secret-dependent sparsity is assumed.

use flock_core::ntt::inv_table::InvNttTableByteSingleGf8;

#[derive(Clone, Copy)]
pub struct Plan {
    inv: &'static InvNttTableByteSingleGf8,
    include30: bool,
}

pub fn prepare(inv: &'static InvNttTableByteSingleGf8) -> Option<Plan> {
    if !std::env::var("ZC_AB_PARTIAL").map(|v| v != "0").unwrap_or(true) {
        return None;
    }
    supported(inv).then(|| Plan {
        inv,
        include30: std::env::var_os("ZC_AB_PARTIAL30").as_deref()
            == Some(std::ffi::OsStr::new("1")),
    })
}

fn supported(inv: &'static InvNttTableByteSingleGf8) -> bool {
    // The shared table is constructed with InvNttTableByteSingleGf8::new,
    // which installs at least two images on x86. Pointer identity avoids
    // assuming that a different table constructor supplied the second image.
    if !std::ptr::eq(inv, flock_core::zerocheck::shared_urm_inv_table())
        || (inv.k, inv.ell, inv.n_chunks) != (6, 64, 8)
    {
        return false;
    }
    #[cfg(target_arch = "x86_64")]
    {
        std::is_x86_feature_detected!("avx512f")
            && std::is_x86_feature_detected!("avx512bw")
            && std::is_x86_feature_detected!("gfni")
    }
    #[cfg(not(target_arch = "x86_64"))]
    false
}

impl Plan {
    /// Returns false without changing output when this fixed window/shape is
    /// ineligible. The caller must then run its existing complete projection.
    ///
    /// A successful call uses a non-temporal store. The caller MUST invoke
    /// abinner_publish_fence() on this producing thread before exposing output
    /// to a reader, exactly as with the existing compact projection kernel.
    #[inline]
    pub fn project(&self, win: usize, a: &[u8; 64], b: &[u8; 64], out: &mut [u8; 64]) -> bool {
        if out.as_ptr() as usize % 64 != 0 {
            return false;
        }
        // These ranges are fixed by the circuit layout. Checking them preserves
        // full-kernel semantics for malformed or non-canonical inputs too.
        let keep = match win {
            2 if a[..16].iter().all(|&x| x == 0) => 0xfc,
            29 if a[32..].iter().all(|&x| x == 0) => 0x0f,
            30 if self.include30 && a[8..].iter().all(|&x| x == 0) => 0x01,
            _ => return false,
        };
        #[cfg(target_arch = "x86_64")]
        // SAFETY: Plan can only be constructed after the CPU/table checks;
        // arrays provide the read/write bounds; output alignment was checked.
        // Inactive A rows are zero, so their transform products are zero.
        unsafe {
            let images = self.inv.image_ptrs();
            match keep {
                0xfc => project_rows::<2, 8>(a, b, out, images),
                0x0f => project_rows::<0, 4>(a, b, out, images),
                0x01 => project_rows::<0, 1>(a, b, out, images),
                _ => unreachable!(),
            }
            true
        }
        #[cfg(not(target_arch = "x86_64"))]
        {
            let _ = (keep, a, b, out);
            false
        }
    }
}

#[cfg(target_arch = "x86_64")]
#[inline]
#[target_feature(enable = "avx512f,avx512bw,gfni")]
unsafe fn project_rows<const FIRST: usize, const END: usize>(
    a: &[u8; 64],
    b: &[u8; 64],
    out: &mut [u8; 64],
    images: (*const u8, *const u8),
) {
    use core::arch::x86_64::*;
    // Explicit alpha^k weights retain the original K index. In particular,
    // window 2's first retained product is weighted by alpha^2, not alpha^0.
    unsafe {
        let mut sum = _mm512_setzero_si512();
        for k in FIRST..END {
            let x = apply(a.as_ptr().add(8 * k), images);
            let y = apply(b.as_ptr().add(8 * k), images);
            let xy = _mm512_gf2p8mul_epi8(x, y);
            let weighted = if k == 0 {
                xy
            } else {
                _mm512_gf2p8mul_epi8(xy, _mm512_set1_epi8((1u8 << k) as i8))
            };
            sum = _mm512_xor_si512(sum, weighted);
        }
        _mm512_stream_si512(out.as_mut_ptr().cast(), sum);
    }
}

#[cfg(target_arch = "x86_64")]
#[inline]
#[target_feature(enable = "avx512f")]
unsafe fn apply(bytes: *const u8, images: (*const u8, *const u8)) -> core::arch::x86_64::__m512i {
    use core::arch::x86_64::*;
    // Eight source bytes, two 256-row images, 64 bytes per row. The sigma_8
    // image absorbs odd-byte permutations; the remaining XOR permutations are
    // sigma_32 (0x4e) and sigma_16 (0xb1). Same public table as the incumbent.
    unsafe {
        let row = |img: *const u8, b: usize| {
            _mm512_loadu_si512(img.add(*bytes.add(b) as usize * 64).cast())
        };
        let u0 = _mm512_xor_si512(row(images.0, 0), row(images.1, 1));
        let u1 = _mm512_xor_si512(row(images.0, 2), row(images.1, 3));
        let u2 = _mm512_xor_si512(row(images.0, 4), row(images.1, 5));
        let u3 = _mm512_xor_si512(row(images.0, 6), row(images.1, 7));
        let even = _mm512_xor_si512(u0, _mm512_shuffle_i64x2::<0x4e>(u2, u2));
        let odd = _mm512_xor_si512(u1, _mm512_shuffle_i64x2::<0x4e>(u3, u3));
        _mm512_xor_si512(even, _mm512_shuffle_i64x2::<0xb1>(odd, odd))
    }
}

/// Public normal-build oracle, so an example can call this without compiling
/// unrelated library test modules. Checks the vector output against all eight
/// scalar K-row transforms, including arbitrary B in the omitted A rows.
pub fn selfcheck() -> Result<usize, String> {
    use flock_core::field::F8;
    use flock_core::zerocheck::univariate_skip_optimized::abinner_publish_fence;
    let inv = flock_core::zerocheck::shared_urm_inv_table();
    if !supported(inv) {
        return Err("partial AB oracle requires the shared x86 AVX-512/GFNI table".into());
    }
    let plan = Plan {
        inv,
        include30: true,
    };
    #[repr(align(64))]
    struct Guarded([u8; 192]);
    let mut seed = 0x8ebc_6af0_9c88_c6e3u64;
    let mut rand_byte = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed as u8
    };
    let mut count = 0;
    for (win, first, end) in [(2, 2, 8), (29, 0, 4), (30, 0, 1)] {
        let mut check = |a: &[u8; 64], b: &[u8; 64]| -> Result<(), String> {
            let mut reference = [F8::ZERO; 64];
            let mut ta = [F8::ZERO; 64];
            let mut tb = [F8::ZERO; 64];
            for k in 0..8 {
                inv.apply_scalar(&a[8 * k..8 * (k + 1)], &mut ta);
                inv.apply_scalar(&b[8 * k..8 * (k + 1)], &mut tb);
                for j in 0..64 {
                    reference[j] += ta[j] * tb[j] * F8(1u8 << k);
                }
            }
            let mut got = Guarded([0xa5; 192]);
            let dst: &mut [u8; 64] = (&mut got.0[64..128]).try_into().unwrap();
            if !plan.project(win, a, b, dst) {
                return Err(format!("window {win} unexpectedly ineligible"));
            }
            abinner_publish_fence();
            if got.0[..64] != [0xa5; 64] || got.0[128..] != [0xa5; 64] {
                return Err("output guard changed".into());
            }
            for j in 0..64 {
                if got.0[64 + j] != reference[j].0 {
                    return Err(format!("window {win}, case {count}, lane {j} differs"));
                }
            }
            count += 1;
            Ok(())
        };
        // Dense random live A rows; random B in every row, even omitted rows.
        for _ in 0..64 {
            let mut a = [0u8; 64];
            let mut b = [0u8; 64];
            for x in &mut a[8 * first..8 * end] {
                *x = rand_byte();
            }
            for x in &mut b {
                *x = rand_byte();
            }
            check(&a, &b)?;
        }
        // Every individual live A and B bit, with the other side dense/random.
        for side in 0..2 {
            for bit in first * 64..end * 64 {
                let mut a = [0u8; 64];
                let mut b = [0u8; 64];
                if side == 0 {
                    a[bit / 8] = 1 << (bit % 8);
                    for x in &mut b {
                        *x = rand_byte();
                    }
                } else {
                    for x in &mut a[8 * first..8 * end] {
                        *x = rand_byte();
                    }
                    b[bit / 8] = 1 << (bit % 8);
                }
                check(&a, &b)?;
            }
        }
        check(&[0; 64], &[0xff; 64])?;
        let mut a = [0u8; 64];
        a[8 * first..8 * end].fill(0xff);
        check(&a, &[0xff; 64])?;
        drop(check);
        // Rejected geometry/structural mismatch must not write anything.
        let mut got = Guarded([0xa5; 192]);
        let bad_byte = if first > 0 { 0 } else { 8 * end };
        a[bad_byte] = 1;
        let dst: &mut [u8; 64] = (&mut got.0[64..128]).try_into().unwrap();
        if plan.project(win, &a, &[0xff; 64], dst) {
            return Err("nonzero omitted row accepted".into());
        }
        if got.0 != [0xa5; 192] {
            return Err("rejected input changed output".into());
        }
        a[bad_byte] = 0;
        let dst: &mut [u8; 64] = (&mut got.0[65..129]).try_into().unwrap();
        if plan.project(win, &a, &[0xff; 64], dst) {
            return Err("unaligned output accepted".into());
        }
        let dst: &mut [u8; 64] = (&mut got.0[64..128]).try_into().unwrap();
        if plan.project(3, &a, &[0xff; 64], dst) {
            return Err("non-special window accepted".into());
        }
        if got.0 != [0xa5; 192] {
            return Err("rejected geometry changed output".into());
        }
    }
    Ok(count)
}
