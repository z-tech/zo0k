//! Compatibility experiment, not an optimized challenge submission.
//! Read Design Q's actual 4-in-3 packed witness; reconstruct the ORIGINAL
//! Flock z/Az/Bz buffers using XOR/rotations and supplied carry auxiliaries.
//! No ordinary integer additions regenerate the BLAKE3 trace in replay().
//! The original Flock circuit, commitments, transcript and verifier are retained.
use flock_core::lincheck::pack_z_lincheck_from_packed;
use flock_core::{challenger::FsChallenger, field::F128, hash::HashKind};
use flock_prover::r1cs_hashes::blake3::{self as stock, Blake3Setup, Compression};
use std::time::Instant;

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
    (0..n).fold(0, |v, i| {
        v | (((z[(start + i) / 8] >> ((start + i) % 8)) & 1) as u32) << i
    })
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
fn ch() -> FsChallenger {
    FsChallenger::with_hash(b"flock-bench-v0", HashKind::Blake3)
}
fn main() {
    let args: Vec<_> = std::env::args().collect();
    let file = std::fs::read(&args[1]).unwrap();
    assert_eq!(&file[..8], b"QREPLAY1");
    let n = u32::from_le_bytes(file[8..12].try_into().unwrap()) as usize;
    let split = 12 + 112 * n;
    assert_eq!(file.len(), split + n / 4 * TRIPLE_BYTES);
    let blocks: Vec<Compression> = file[12..split]
        .chunks_exact(112)
        .map(|chunk| {
            let w: Vec<_> = chunk
                .chunks_exact(4)
                .map(|p| u32::from_le_bytes(p.try_into().unwrap()))
                .collect();
            (
                w[..8].try_into().unwrap(),
                w[8..24].try_into().unwrap(),
                w[24] as u64 | ((w[25] as u64) << 32),
                w[26],
                w[27],
            )
        })
        .collect();
    let triples = &file[split..];
    let (z, a, b) = replay(triples, n).unwrap();
    // Compare every original packed bit/row, including outputs and padding,
    // against Flock's independent generator on both ranked-style and general inputs.
    for start in (0..n).step_by(8) {
        let (rz, ra, rb, _) =
            stock::generate_witness_with_ab_packed_and_lincheck(&blocks[start..start + 8], 3);
        let range = start * K / 128..(start + 8) * K / 128;
        assert_eq!(&z[range.clone()], &rz, "z at {start}");
        assert_eq!(&a[range.clone()], &ra, "Az at {start}");
        assert_eq!(&b[range], &rb, "Bz at {start}");
    }
    println!(
        "PASS: {n} compressions, all {} original witness bits and Az/Bz rows equal stock",
        n * K
    );
    let mut bad = triples.to_vec();
    bad[512 / 8] ^= 1;
    assert!(replay(&bad, n).is_err());
    let mut bad = triples.to_vec();
    bad[1153 / 8] ^= 1 << (1153 % 8);
    assert!(replay(&bad, n).is_err());
    println!("PASS: changed constant and carry rejected by replay checks");
    if args.iter().any(|s| s == "--proof") {
        let nproof = 256;
        let log = 8;
        let mut setup = Blake3Setup::new(nproof);
        setup.pcs_params.merkle_hash = HashKind::Blake3;
        let (z, a, b) = replay(&triples[..nproof / 4 * TRIPLE_BYTES], nproof).unwrap();
        let stripe = pack_z_lincheck_from_packed(&z, K.trailing_zeros() as usize + log, 14);
        let start = Instant::now();
        let (proof, commit, claim) = flock_prover::prover::prove_fast_ligerito_from_witness(
            &setup.r1cs,
            &setup.pcs_params,
            z,
            a,
            b,
            stripe,
            setup.r1cs.csc_lincheck_circuit(),
            None,
            &mut ch(),
        );
        let got = setup
            .verify(&commit, &proof, &mut ch())
            .expect("stock verifier rejected replay");
        assert_eq!(claim, got);
        println!("PASS: original Flock verifier accepts replay-fed proof ({nproof} compressions)");
        let (stock_proof, stock_commit, stock_claim) =
            setup.prove_fast(&blocks[..nproof], &mut ch());
        assert_eq!(
            bincode::serialize(&commit).unwrap(),
            bincode::serialize(&stock_commit).unwrap()
        );
        assert_eq!(claim, stock_claim);
        assert_eq!(
            bincode::serialize(&proof).unwrap(),
            bincode::serialize(&stock_proof).unwrap()
        );
        println!(
            "PASS: commitment, parameters, claims and serialized proof identical to stock prove_fast"
        );
        println!(
            "Diagnostic only: both proof paths and verification took {:.3}s; not a benchmark",
            start.elapsed().as_secs_f64()
        );
    }
}
