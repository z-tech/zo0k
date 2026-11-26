// SCRATCH (bizook-3b): "Design Q" composite timing on the Apple-tree kernels.
// Stand-in circuit: three independent Flock BLAKE3 instances of 2^16 blocks each (Flock-shaped blocks, m = 30). In Design Q the
// same three block arrays hold 2^18 tight compressions (4 per block triple); the kernels below do not depend on the circuit, only
// on the block shape, so this times the real kernels at the real shapes. NOT a prover: no Bizook opening, no masks, no verifier.
// Flow timed (one thread): 3x witness generation -> one combined salted level-0 commitment (64 lanes, rows 3*2^17 + pads, affine
// domain of 2^19 positions, rate about 3/4; or three cosets of 2^18, rate about 1/2) -> 3x (round-1 AB projection, zero-check,
// lincheck) through prove_fast_core with Flock's own per-instance commitment switched off (Q_SKIP_L0_COMMIT).
// Usage: q_bench <runs> <r34|r23|r06|r12> <zk 0|1> <lanes 32|64>      env: FLOCK_WIDE_M=30 Q_SKIP_L0_COMMIT=1 plus the single-thread kill switches
use flock_core::field::F128;
use flock_core::hash::HashKind;
use flock_core::merkle::{self, Hash};
use flock_core::ntt::AdditiveNttF128;
use flock_prover::challenger::FsChallenger;
use flock_prover::pcs::ligerito::LigeritoProfile;
use flock_prover::r1cs_hashes::blake3::{Blake3Setup, Compression, generate_witness_with_ab_packed_and_lincheck};
use std::hint::black_box;
use std::time::Instant;
const LG: usize = 16;
unsafe extern "C" { fn clock_gettime(clk: i32, ts: *mut [i64; 2]) -> i32; }
fn cpu_s() -> f64 { let mut t = [0i64; 2]; unsafe { clock_gettime(12, &mut t); } t[0] as f64 + t[1] as f64 * 1e-9 }
struct Rng(u64);
impl Rng { fn next_u32(&mut self) -> u32 { self.0 = self.0.wrapping_add(0x9E3779B97F4A7C15); let mut z = self.0; z = (z ^ (z >> 30)).wrapping_mul(0xBF58476D1CE4E5B9); z = (z ^ (z >> 27)).wrapping_mul(0x94D049BB133111EB); (z ^ (z >> 31)) as u32 } }
fn blocks(seed: u64, n: usize) -> Vec<Compression> {
    let mut r = Rng(seed);
    (0..n).map(|_| { let cv: [u32; 8] = std::array::from_fn(|_| r.next_u32()); let m: [u32; 16] = std::array::from_fn(|_| r.next_u32()); (cv, m, r.next_u32() as u64, 64u32, 11u32) }).collect()
}
fn bytes(x: &[F128]) -> &[u8] { unsafe { std::slice::from_raw_parts(x.as_ptr() as *const u8, x.len() * 16) } }
pub struct Out { pub data: Vec<F128>, pub roots: Vec<Hash>, pub fill: f64, pub ntt: f64, pub mer: f64, pub salt: f64 }
/// `msg`: rows [0, r_all) of `lanes` cells (body rows then pad rows). Returns the ambient buffer (only the chosen sixteenths written).
pub fn commit(msg: &[F128], lanes: usize, mode: &str, zk: bool, key: &[u8; 32]) -> Out {
    let log_d = if lanes == 64 { 20 } else { 21 };
    let ntt = AdditiveNttF128::standard(log_d);
    let n = 1usize << log_d;
    let (h, q2, q3, q4) = (n / 2, n / 4, n / 8, n / 16);
    let rows = msg.len() / lanes;
    assert!(rows <= h && rows > 3 * q3 - 1);
    let one = F128 { lo: 1, hi: 0 };
    let mut data = vec![F128::ZERO; n * lanes];
    let t = Instant::now();
    // upper half: layer 0 is a copy (coefficients beyond 2^(d-1) are zero)
    data[h * lanes..h * lanes + msg.len()].copy_from_slice(msg);
    let first16 = match mode { "r34" => 8, "r23" => 7, "r06" => 6, "r12" => 4, _ => panic!("mode") };
    if first16 < 8 {
        // lower half: the coefficient array again, then only the top layers on the blocks that lead to the wanted sixteenths
        // (tuned butterflies; the unwanted lower outputs of each step are computed and ignored)
        data[..msg.len()].copy_from_slice(msg);
        ntt.forward_transform_interleaved_block_range(&mut data, lanes, 1, 2, 0, 1, 0);
        if first16 >= 6 { ntt.forward_transform_interleaved_block_range(&mut data, lanes, 2, 3, 1, 2, 0); }
        if first16 == 7 { ntt.forward_transform_interleaved_block_range(&mut data, lanes, 3, 4, 3, 4, 0); }
    }
    let _ = (q2, q3, one);
    let fill = t.elapsed().as_secs_f64();
    let t = Instant::now();
    let split = 6usize;
    let deep = |data: &mut Vec<F128>, start_layer: usize, b0: usize, b1: usize| {
        // complete layers start_layer.. for absolute blocks [b0, b1) at start_layer
        if start_layer < split { ntt.forward_transform_interleaved_block_range(data, lanes, start_layer, split, b0, b1, 0); }
        let s = split.max(start_layer);
        let sub = lanes << (log_d - s);
        let f = 1usize << (s - start_layer);
        for b in b0 * f..b1 * f { ntt.forward_transform_interleaved_deep_subtree_pairs(&mut data[b * sub..(b + 1) * sub], lanes, s, s, log_d, b); }
    };
    deep(&mut data, 1, 1, 2);
    match first16 { 4 => deep(&mut data, 2, 1, 2), 6 => deep(&mut data, 3, 3, 4), 7 => deep(&mut data, 4, 7, 8), _ => {} }
    let nt = t.elapsed().as_secs_f64();
    // Merkle forest: the upper half as one tree, the extra sixteenths as one tree (power-of-two count) or two
    let mut mer = 0.0; let mut sal = 0.0; let mut roots = Vec::new();
    let mut tree_over = |lo_pos: usize, n_pos: usize, roots: &mut Vec<Hash>| {
        let cells = &data[lo_pos * lanes..(lo_pos + n_pos) * lanes];
        if lanes == 32 {
            let t = Instant::now();
            let salts: Option<Vec<u8>> = zk.then(|| { let mut s = vec![0u8; n_pos * 16]; let mut hsh = blake3::Hasher::new_keyed(key); hsh.update(&(lo_pos as u64).to_le_bytes()); hsh.finalize_xof().fill(&mut s); s });
            sal += t.elapsed().as_secs_f64();
            let t = Instant::now();
            let tr = merkle::merkle_tree_leafn(bytes(cells), n_pos, salts.as_deref());
            mer += t.elapsed().as_secs_f64();
            roots.push(*tr.last().unwrap());
        } else {
            let t = Instant::now();
            let tr = merkle::merkle_tree(bytes(cells), n_pos, HashKind::Blake3);
            mer += t.elapsed().as_secs_f64();
            if zk {
                let t = Instant::now();
                let mut s = vec![0u8; n_pos * 16]; let mut hsh = blake3::Hasher::new_keyed(key); hsh.update(&(lo_pos as u64).to_le_bytes()); hsh.finalize_xof().fill(&mut s);
                let mut buf = vec![0u8; n_pos * 64];
                for i in 0..n_pos { buf[i * 64..i * 64 + 32].copy_from_slice(&tr[i][..]); buf[i * 64 + 32..i * 64 + 48].copy_from_slice(&s[i * 16..i * 16 + 16]); }
                let tr2 = merkle::merkle_tree(&buf, n_pos, HashKind::Blake3);
                sal += t.elapsed().as_secs_f64();
                roots.push(*tr2.last().unwrap());
            } else { roots.push(*tr.last().unwrap()); }
        }
    };
    tree_over(h, h, &mut roots);
    match first16 { 4 => tree_over(q2, q2, &mut roots), 6 => tree_over(3 * q3, q3, &mut roots), 7 => tree_over(7 * q4, q4, &mut roots), _ => {} }
    Out { data, roots, fill, ntt: nt, mer, salt: sal }
}
fn med(mut v: Vec<f64>) -> f64 { v.sort_by(f64::total_cmp); v[v.len() / 2] }
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let runs: usize = a[1].parse().unwrap();
    let mode = a[2].as_str();
    let zk = a[3] == "1";
    let lanes: usize = a.get(4).map(|x| x.parse().unwrap()).unwrap_or(64);
    assert!(std::env::var_os("Q_SKIP_L0_COMMIT").is_some(), "set Q_SKIP_L0_COMMIT=1");
    let _ = flock_prover::init_perf_thread_pool();
    let n = 1usize << LG;
    let mut setup = Blake3Setup::with_profile(n, LigeritoProfile::Secure);
    setup.pcs_params.merkle_hash = HashKind::Blake3;
    println!("m={} threads={} mode={mode} zk={} lanes={lanes}", setup.m(), rayon::current_num_threads(), zk as u8);
    let key = [9u8; 32];
    let pad_rows = if zk { 540usize } else { 0 };
    let cells1 = 1usize << 23; // packed cells of one sub-instance
    let pads: Vec<F128> = { let mut r = Rng(77); (0..pad_rows * lanes).map(|_| F128 { lo: ((r.next_u32() as u64) << 32) | r.next_u32() as u64, hi: ((r.next_u32() as u64) << 32) | r.next_u32() as u64 }).collect() };
    let sets: Vec<Vec<Compression>> = (0..3 * (runs + 1)).map(|i| blocks(0xC0FFEE ^ i as u64, n)).collect();
    let (mut tw, mut tc, mut tf, mut tt, mut tcpu) = (vec![], vec![], vec![], vec![], vec![]);
    for run in 0..=runs {
        let c0 = cpu_s();
        let t0 = Instant::now();
        // 1. witness generation (z, a, b packed, lincheck stripe) for the three sub-instances
        let t = Instant::now();
        let mut wit: Vec<(Vec<F128>, Vec<F128>, Vec<F128>, Vec<u8>)> = (0..3).map(|s| generate_witness_with_ab_packed_and_lincheck(&sets[3 * run + s], LG)).collect();
        let w = t.elapsed().as_secs_f64();
        // 2. combined commitment: rows stacked by sub-instance, then the pad rows (the stacking copy is inside the timed part)
        let t = Instant::now();
        let mut msg: Vec<F128> = Vec::with_capacity(3 * cells1 + pads.len());
        for x in wit.iter() { msg.extend_from_slice(&x.0); }
        msg.extend_from_slice(&pads);
        let out = commit(&msg, lanes, mode, zk, &key);
        let c = t.elapsed().as_secs_f64();
        // 3. front end per sub-instance: round-1 AB projection, zero-check, lincheck (Flock kernels), one transcript
        let t = Instant::now();
        let mut ch = FsChallenger::with_hash(b"q-bench-v0", HashKind::Blake3);
        use flock_prover::challenger::Challenger;
        for r in &out.roots { ch.observe_label(r); }
        for _s in 0..3 {
            let (z, a_p, b_p, stripe) = wit.pop().unwrap();
            let core = flock_prover::prover::prove_fast_core(&setup.r1cs, &setup.pcs_params, z, a_p, b_p, stripe, setup.lincheck_circuit(), &mut ch);
            black_box(&core);
        }
        let f = t.elapsed().as_secs_f64();
        let e = t0.elapsed().as_secs_f64();
        let cc = cpu_s() - c0;
        black_box(&out.data);
        if run > 0 { tw.push(w); tc.push(c); tf.push(f); tt.push(e); tcpu.push(cc); println!("run {run}: witness {w:.3} commit {c:.3} (fill {:.3} ntt {:.3} merkle {:.3} salts {:.3}) front(ab+zc+lc x3) {f:.3} total {e:.3} s  cpu {cc:.3} ratio {:.2}", out.fill, out.ntt, out.mer, out.salt, cc / e); }
    }
    println!("MEDIAN lanes {lanes} {mode} zk={} witness {:.3} commit {:.3} front {:.3} TOTAL {:.3} s (cpu {:.3})   MIN total {:.3}", zk as u8, med(tw), med(tc), med(tf), med(tt.clone()), med(tcpu), tt.iter().cloned().fold(f64::MAX, f64::min));
}
