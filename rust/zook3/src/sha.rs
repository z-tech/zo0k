//! SHA-256 helpers. `sha256` is the plain `sha2` crate. `sha256_many` computes
//! the same standard SHA-256 for a batch of equal-length messages, running four
//! independent hash states through the ARMv8 SHA instructions at once; tests
//! compare it byte-for-byte with the crate. `Rng` expands 32 bytes of OS
//! entropy with SHA-256 in counter mode.
use crate::field::F128;
use sha2::{Digest, Sha256};

pub type Hash = [u8; 32];

pub fn sha256(parts: &[&[u8]]) -> Hash {
    let mut h = Sha256::new();
    for p in parts {
        h.update(p);
    }
    h.finalize().into()
}

#[cfg(all(target_arch = "aarch64", target_feature = "sha2"))]
mod neon {
    use core::arch::aarch64::*;
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4,
        0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe,
        0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f,
        0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
        0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc,
        0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b,
        0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116,
        0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7,
        0xc67178f2,
    ];
    const IV: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
        0x5be0cd19,
    ];
    pub const LANES: usize = 4;
    /// Standard SHA-256 of LANES messages whose padded forms (each `blocks`
    /// 64-byte blocks) sit back to back in `padded`.
    pub unsafe fn hash_padded(padded: &[u8], blocks: usize, out: &mut [[u8; 32]]) {
        debug_assert!(padded.len() == LANES * blocks * 64 && out.len() == LANES);
        let iv = [vld1q_u32(IV.as_ptr()), vld1q_u32(IV.as_ptr().add(4))];
        let mut st = [iv; LANES];
        for b in 0..blocks {
            let mut w = [[vdupq_n_u32(0); 4]; LANES];
            for l in 0..LANES {
                let p = padded.as_ptr().add((l * blocks + b) * 64);
                for i in 0..4 {
                    w[l][i] = vreinterpretq_u32_u8(vrev32q_u8(vld1q_u8(p.add(16 * i))));
                }
            }
            let mut cur = st;
            for i in 0..16 {
                let k = vld1q_u32(K.as_ptr().add(4 * i));
                for l in 0..LANES {
                    let t = vaddq_u32(w[l][i & 3], k);
                    let save = cur[l][0];
                    cur[l][0] = vsha256hq_u32(cur[l][0], cur[l][1], t);
                    cur[l][1] = vsha256h2q_u32(cur[l][1], save, t);
                    if i < 12 {
                        w[l][i & 3] = vsha256su1q_u32(
                            vsha256su0q_u32(w[l][i & 3], w[l][(i + 1) & 3]),
                            w[l][(i + 2) & 3],
                            w[l][(i + 3) & 3],
                        );
                    }
                }
            }
            for l in 0..LANES {
                st[l] = [
                    vaddq_u32(st[l][0], cur[l][0]),
                    vaddq_u32(st[l][1], cur[l][1]),
                ];
            }
        }
        for l in 0..LANES {
            vst1q_u8(
                out[l].as_mut_ptr(),
                vrev32q_u8(vreinterpretq_u8_u32(st[l][0])),
            );
            vst1q_u8(
                out[l].as_mut_ptr().add(16),
                vrev32q_u8(vreinterpretq_u8_u32(st[l][1])),
            );
        }
    }
}

/// Standard SHA-256 of `out.len()` messages of identical length `len`.
/// `fill(i, buf)` must write message `i` into `buf` (exactly `len` bytes).
pub fn sha256_many(len: usize, mut fill: impl FnMut(usize, &mut [u8]), out: &mut [Hash]) {
    #[cfg(all(target_arch = "aarch64", target_feature = "sha2"))]
    {
        const L: usize = neon::LANES;
        let blocks = (len + 9 + 63) / 64;
        let padded = blocks * 64;
        let mut buf = vec![0u8; L * padded];
        for l in 0..L {
            buf[l * padded + len] = 0x80;
            buf[(l + 1) * padded - 8..(l + 1) * padded]
                .copy_from_slice(&((len as u64) * 8).to_be_bytes());
        }
        let count = out.len();
        let mut i = 0;
        while i < count {
            // The last group repeats its final message so every lane is defined.
            for l in 0..L {
                fill(
                    (i + l).min(count - 1),
                    &mut buf[l * padded..l * padded + len],
                );
            }
            let mut digests = [[0u8; 32]; L];
            // SAFETY: SHA-2 target feature is enabled at compile time; sizes checked above.
            unsafe { neon::hash_padded(&buf, blocks, &mut digests) };
            for l in 0..L.min(count - i) {
                out[i + l] = digests[l];
            }
            i += L;
        }
    }
    #[cfg(not(all(target_arch = "aarch64", target_feature = "sha2")))]
    {
        let mut buf = vec![0u8; len];
        for (i, o) in out.iter_mut().enumerate() {
            fill(i, &mut buf);
            *o = sha256(&[&buf]);
        }
    }
}

/// OS-seeded generator: block j is SHA-256("bz3-drbg" || seed || j).
pub struct Rng {
    seed: [u8; 32],
    counter: u64,
}
impl Rng {
    /// Fresh 32-byte seed from the operating system.
    pub fn from_os() -> Result<Self, String> {
        use std::io::Read;
        let mut seed = [0u8; 32];
        std::fs::File::open("/dev/urandom")
            .and_then(|mut f| f.read_exact(&mut seed))
            .map_err(|e| format!("OS randomness: {e}"))?;
        Ok(Self { seed, counter: 0 })
    }
    /// Deterministic stream for tests and benchmarks only.
    pub fn from_seed(seed: [u8; 32]) -> Self {
        Self { seed, counter: 0 }
    }
    pub fn fields(&mut self, n: usize) -> Vec<F128> {
        let mut digests = vec![[0u8; 32]; n.div_ceil(2)];
        let (seed, base) = (self.seed, self.counter);
        sha256_many(
            48,
            |i, buf| {
                buf[..8].copy_from_slice(b"bz3-drbg");
                buf[8..40].copy_from_slice(&seed);
                buf[40..48].copy_from_slice(&(base + i as u64).to_le_bytes());
            },
            &mut digests,
        );
        self.counter += digests.len() as u64;
        let mut out = Vec::with_capacity(n);
        for d in &digests {
            out.push(F128::from_bytes(d[..16].try_into().unwrap()));
            if out.len() < n {
                out.push(F128::from_bytes(d[16..].try_into().unwrap()));
            }
        }
        out
    }
    pub fn field(&mut self) -> F128 {
        self.fields(1)[0]
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn batched_hash_equals_plain_sha256() {
        for len in [0usize, 1, 47, 48, 55, 56, 63, 64, 72, 119, 120, 272, 300] {
            for count in [1usize, 2, 3, 4, 5, 9] {
                let msg = |i: usize| -> Vec<u8> {
                    (0..len).map(|j| (i * 131 + j * 7 + len) as u8).collect()
                };
                let mut out = vec![[0u8; 32]; count];
                sha256_many(len, |i, b| b.copy_from_slice(&msg(i)), &mut out);
                for (i, o) in out.iter().enumerate() {
                    assert_eq!(*o, sha256(&[&msg(i)]), "len {len} count {count} index {i}");
                }
            }
        }
        // Known answer: SHA-256("abc").
        assert_eq!(
            sha256(&[b"abc"])[..4],
            [0xba, 0x78, 0x16, 0xbf],
            "sha2 crate sanity"
        );
    }
    #[test]
    fn generator_is_a_forward_stream() {
        let mut a = Rng::from_seed([7; 32]);
        let mut b = Rng::from_seed([7; 32]);
        let x = a.fields(5);
        let mut y = b.fields(3);
        y.extend(b.fields(3));
        // Each call starts on a fresh block: x = b0a b0b b1a b1b b2a, y = b0a b0b b1a | b2a b2b b3a.
        assert_eq!(x[..3], y[..3]);
        assert_eq!(x[4], y[3]);
        assert_eq!(
            x[0],
            F128::from_bytes(
                sha256(&[b"bz3-drbg", &[7; 32], &0u64.to_le_bytes()])[..16]
                    .try_into()
                    .unwrap()
            )
        );
        let all: std::collections::HashSet<_> = x.iter().chain(&y).collect();
        assert_eq!(all.len(), 7);
        assert_ne!(
            Rng::from_os().unwrap().field(),
            Rng::from_os().unwrap().field()
        );
    }
}
