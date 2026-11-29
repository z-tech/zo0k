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
fn ch() -> FsChallenger {
    FsChallenger::with_hash(b"flock-bench-v0", HashKind::Blake3)
}

#[path = "/Users/zitek/Documents/GitHub/bizook/evidence/FLOCK_COMPARE/DESIGN_Q/prover/q4_triple.rs"]
mod q4;
fn compact(blocks: &[Compression]) -> Buffers {
    let subs = q4::generate_fast(blocks);
    let mut triples = Vec::with_capacity(blocks.len()/4 * TRIPLE_BYTES);
    for t in 0..blocks.len()/4 {
        for sub in &subs {
            for cell in &sub.z[t*128..(t+1)*128] {
                triples.extend_from_slice(&cell.lo.to_le_bytes());
                triples.extend_from_slice(&cell.hi.to_le_bytes());
            }
        }
    }
    q4::release(subs);
    replay(&triples, blocks.len()).unwrap()
}
unsafe extern "C" { fn clock_gettime(clock: i32, t: *mut [i64;2]) -> i32; fn getrusage(who: i32, ru: *mut [i64;18]) -> i32; }
fn cpu_s() -> f64 { let mut t=[0i64;2]; unsafe {clock_gettime(12,&mut t);} t[0] as f64+t[1] as f64*1e-9 }
fn faults() -> i64 { let mut r=[0i64;18]; unsafe {getrusage(0,&mut r);} r[8] }
fn main() {
    let _ = flock_prover::init_perf_thread_pool();
    let args: Vec<_> = std::env::args().collect();
    let mode = args.get(1).map(String::as_str).unwrap_or("stock");
    let log: usize = args.get(2).unwrap().parse().unwrap();
    let runs: usize = args.get(3).unwrap().parse().unwrap();
    let n = 1usize << log;
    let mut state = 0xC0FFEEu64;
    let mut next = || { state = state.wrapping_add(0x9E3779B97F4A7C15); let mut z=state; z=(z^(z>>30)).wrapping_mul(0xBF58476D1CE4E5B9); z=(z^(z>>27)).wrapping_mul(0x94D049BB133111EB); (z^(z>>31)) as u32 };
    let blocks: Vec<Compression> = (0..n).map(|_| (std::array::from_fn(|_|next()),std::array::from_fn(|_|next()),next() as u64,64,11)).collect();
    let mut setup = Blake3Setup::new(n);
    setup.pcs_params.merkle_hash = HashKind::Blake3;
    flock_prover::recycle_alloc::open_classes();
    let warm: usize = std::env::var("LOCAL_WARM").ok().and_then(|s|s.parse().ok()).unwrap_or(2);
    for run in 0..runs+warm {
        let cpu0=cpu_s(); let faults0=faults();
        let start = Instant::now();
        let (p,c,claim) = if mode == "stock" { setup.prove_fast(&blocks, &mut ch()) } else {
            let (z,a,b) = compact(&blocks);
            let stripe = pack_z_lincheck_from_packed(&z,log+14,14);
            flock_prover::prover::prove_fast_ligerito_from_witness(&setup.r1cs,&setup.pcs_params,z,a,b,stripe,setup.lincheck_circuit(),None,&mut ch())
        };
        let bytes = bincode::serialize(&p).unwrap();
        let elapsed = start.elapsed().as_secs_f64();
        let cpu=cpu_s()-cpu0; let minor=faults()-faults0;
        let verify_start = Instant::now();
        assert_eq!(setup.verify(&c,&p,&mut ch()).unwrap(),claim);
        println!("mode={mode} run={run} warmup={} n={n} seconds={elapsed:.6} cpu_seconds={cpu:.6} minor_faults={minor} proof_bytes={} verify_seconds={:.6}",run<warm,bytes.len(),verify_start.elapsed().as_secs_f64());
    }
}
