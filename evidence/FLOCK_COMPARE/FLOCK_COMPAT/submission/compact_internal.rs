use flock_core::lincheck::pack_z_lincheck_from_packed;
use flock_core::{challenger::Challenger, field::F128};
use super::{Blake3Setup, Compression};


const K: usize = 16384;
const TRIPLE_BYTES: usize = 3 * K / 8;
const LANES: [[usize; 4]; 8] = [
    [0, 4, 8, 12],
    [1, 5, 9, 13],
    [2, 6, 10, 14],
    [3, 7, 11, 15],
    [0, 5, 10, 15],
    [1, 6, 11, 12],
    [2, 7, 8, 13],
    [3, 4, 9, 14],
];
const PERM: [usize; 16] = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8];
const IV: [u32; 4] = [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a];

fn bits(z: &[u8], start: usize, n: usize) -> u32 {
    let p = start / 8;
    let mut word = 0u64;
    for j in 0..((start % 8 + n + 7) / 8) { word |= (z[p+j] as u64) << (j*8); }
    ((word >> (start % 8)) & ((1u64 << n)-1)) as u32
}
fn input_slot(c: usize, w: usize) -> usize {
    if c < 3 {
        c * K
            + if w < 8 {
                32 * w
            } else if w < 24 {
                513 + 32 * (w - 8)
            } else {
                1025 + 32 * (w - 24)
            }
    } else if w < 8 {
        256 + 32 * w
    } else if w < 16 {
        15153 + 32 * (w - 8)
    } else if w < 24 {
        K + 256 + 32 * (w - 16)
    } else {
        K + 15153 + 32 * (w - 24)
    }
}
fn carry_slot(c: usize, g: usize, a: usize) -> usize {
    if c < 3 {
        c * K + 1153 + 186 * g + 31 * a
    } else {
        let (b, g0) = if g < 19 {
            (0, 0)
        } else if g < 38 {
            (1, 19)
        } else {
            (2, 38)
        };
        b * K + 11569 + 186 * (g - g0) + 31 * a
    }
}
fn put(z: &mut [u64], start: usize, value: u32, n: usize) {
    let w = start / 64;
    let sh = start % 64;
    let value = (value as u64) & ((1u64 << n) - 1);
    z[w] |= value << sh;
    if sh + n > 64 {
        z[w + 1] |= value >> (64 - sh);
    }
}
fn pack(words: Vec<u64>) -> Vec<F128> {
    words
        .chunks_exact(2)
        .map(|x| F128 { lo: x[0], hi: x[1] })
        .collect()
}
type Buffers = (Vec<F128>, Vec<F128>, Vec<F128>);
fn replay(triples: &[u8], n: usize) -> Result<Buffers, String> {
    if n % 4 != 0 || triples.len() != n / 4 * TRIPLE_BYTES {
        return Err("bad shape".into());
    }
    let mut z = vec![0u64; n * K / 64];
    let mut a = z.clone();
    let mut b = z.clone();
    for i in 0..n {
        let t = &triples[i / 4 * TRIPLE_BYTES..(i / 4 + 1) * TRIPLE_BYTES];
        let c = i % 4;
        let base = i * K;
        if bits(t, 512, 1) != 1 {
            return Err("constant is not one".into());
        }
        // Original identity/input/output rows all use B=1.
        let inputs: [u32; 28] = std::array::from_fn(|w| bits(t, input_slot(c, w), 32));
        for (w, &v) in inputs.iter().enumerate() {
            let pos = base
                + if w < 8 {
                    32 * w
                } else if w < 24 {
                    513 + 32 * (w - 8)
                } else {
                    1025 + 32 * (w - 24)
                };
            put(&mut z, pos, v, 32);
            put(&mut a, pos, v, 32);
            put(&mut b, pos, u32::MAX, 32);
        }
        for buf in [&mut z, &mut a, &mut b] {
            put(buf, base + 512, 1, 1);
        }
        let mut s = [0u32; 16];
        s[..8].copy_from_slice(&inputs[..8]);
        s[8..12].copy_from_slice(&IV);
        s[12..].copy_from_slice(&inputs[24..]);
        let mut msg = [0u32; 16];
        msg.copy_from_slice(&inputs[8..24]);
        for round in 0..7 {
            for (g, lane) in LANES.iter().enumerate() {
                let [ia, ib, ic, id] = *lane;
                let gi = round * 8 + g;
                let mut add = |x: u32, y: u32, k: usize| -> Result<u32, String> {
                    let q = bits(t, carry_slot(c, gi, k), 31);
                    // Inclusive prefix XOR of q, then shift to get carry-in bits.
                    let mut prefix = q;
                    for sh in [1, 2, 4, 8, 16] {
                        prefix ^= prefix << sh;
                    }
                    let cin = prefix << 1;
                    let left = x ^ cin;
                    let right = y ^ cin;
                    if ((left & right) & 0x7fffffff) != q {
                        return Err(format!("bad carry: block {i} G {gi} add {k}"));
                    }
                    let pos = base + 1153 + 250 * gi + 31 * k;
                    put(&mut z, pos, q, 31);
                    put(&mut a, pos, left, 31);
                    put(&mut b, pos, right, 31);
                    Ok(x ^ y ^ cin)
                };
                let t0 = add(s[ia], s[ib], 0)?;
                let a1 = add(t0, msg[2 * g], 1)?;
                let d1 = (s[id] ^ a1).rotate_right(16);
                let c1 = add(s[ic], d1, 2)?;
                let b1 = (s[ib] ^ c1).rotate_right(12);
                let t1 = add(a1, b1, 3)?;
                let a2 = add(t1, msg[2 * g + 1], 4)?;
                let d2 = (d1 ^ a2).rotate_right(8);
                let c2 = add(c1, d2, 5)?;
                let b2 = (b1 ^ c2).rotate_right(7);
                for (offset, v) in [(186, b2), (218, d2)] {
                    let pos = base + 1153 + 250 * gi + offset;
                    put(&mut z, pos, v, 32);
                    put(&mut a, pos, v, 32);
                    put(&mut b, pos, u32::MAX, 32);
                }
                s[ia] = a2;
                s[ib] = b2;
                s[ic] = c2;
                s[id] = d2;
            }
            if round < 6 {
                msg = std::array::from_fn(|j| msg[PERM[j]]);
            }
        }
        for w in 0..8 {
            for (pos, v) in [
                (base + 256 + 32 * w, s[w] ^ s[w + 8]),
                (base + 15153 + 32 * w, s[w + 8] ^ inputs[w]),
            ] {
                put(&mut z, pos, v, 32);
                put(&mut a, pos, v, 32);
                put(&mut b, pos, u32::MAX, 32);
            }
        }
    }
    Ok((pack(z), pack(a), pack(b)))
}

// Portable correctness-first compact generator. Stores only the compact witness.
fn compact_witness(blocks: &[Compression]) -> Vec<u8> {
    let mut result = Vec::with_capacity(blocks.len()/4 * TRIPLE_BYTES);
    for comps in blocks.chunks_exact(4) {
        let mut z = vec![0u64; 3*K/64];
        put(&mut z,512,1,1);
        for (c, comp) in comps.iter().enumerate() {
            let mut iw=[0u32;28];
            iw[..8].copy_from_slice(&comp.0); iw[8..24].copy_from_slice(&comp.1);
            iw[24]=comp.2 as u32; iw[25]=(comp.2>>32) as u32; iw[26]=comp.3; iw[27]=comp.4;
            for (w, &v) in iw.iter().enumerate() { put(&mut z,input_slot(c,w),v,32); }
            let mut state=[0u32;16];
            state[..8].copy_from_slice(&iw[..8]); state[8..12].copy_from_slice(&IV); state[12..].copy_from_slice(&iw[24..]);
            let mut msg:[u32;16]=iw[8..24].try_into().unwrap();
            for round in 0..7 {
                for (g, &[ia,ib,ic,id]) in LANES.iter().enumerate() {
                    let mut add=|x:u32,y:u32,k:usize| {
                        let sum=x.wrapping_add(y); let cin=x^y^sum;
                        put(&mut z,carry_slot(c,round*8+g,k),(x^cin)&(y^cin),31);
                        sum
                    };
                    let t0=add(state[ia],state[ib],0); let a1=add(t0,msg[2*g],1);
                    let d1=(state[id]^a1).rotate_right(16); let c1=add(state[ic],d1,2);
                    let b1=(state[ib]^c1).rotate_right(12); let t1=add(a1,b1,3);
                    let a2=add(t1,msg[2*g+1],4); let d2=(d1^a2).rotate_right(8);
                    let c2=add(c1,d2,5); let b2=(b1^c2).rotate_right(7);
                    state[ia]=a2; state[ib]=b2; state[ic]=c2; state[id]=d2;
                }
                msg=std::array::from_fn(|j|msg[PERM[j]]);
            }
        }
        for word in z { result.extend_from_slice(&word.to_le_bytes()); }
    }
    result
}
pub(super) fn prove<Ch: Challenger>(setup: &Blake3Setup, blocks: &[Compression], challenger: &mut Ch)
 -> (flock_core::proof::R1csProofLigerito, flock_core::pcs::Commitment, flock_core::proof::R1csClaim) {
    assert_eq!(blocks.len(),setup.n_blocks);
    let compact=compact_witness(blocks);
    let (z,a,b)=replay(&compact,blocks.len()).expect("compact reconstruction");
    drop(compact);
    let stripe=pack_z_lincheck_from_packed(&z,setup.r1cs.m,14);
    crate::prover::prove_fast_ligerito_from_witness(&setup.r1cs,&setup.pcs_params,z,a,b,stripe,setup.r1cs.csc_lincheck_circuit(),None,challenger)
}
