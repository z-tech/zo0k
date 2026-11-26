// SCRATCH (bizook-3b): Design Q level-0 commitment at 32 or 64 lanes and rates 3/4, 2/3, 0.6, 1/2, on the Apple-tree
// transform kernels and the two-state leaf kernel. Message: 3 * 2^23 cells (rows of `lanes` cells) plus pad rows in the aligned
// high block. Domain: sixteenths of the ambient standard domain 2^d (d = 20 for 64 lanes, 21 for 32), always avoiding
// span(x^0 .. x^(d-3)) where the pad multiplier vanishes:
//   r34: sixteenths 8..15 (the affine coset x^(d-1) + span(x^<(d-1)))        rate about 3/4
//   r23: sixteenths 7..15                                                       rate about 2/3
//   r06: sixteenths 6..15                                                       rate 0.6
//   r12: sixteenths 4..15                                                       rate about 1/2
// Usage: q_commit2 <lanes 32|64> <mode> <runs> <zk 0|1> [check]
use flock_core::field::F128;
use flock_core::hash::HashKind;
use flock_core::merkle::{self, Hash};
use flock_core::ntt::AdditiveNttF128;
use std::time::Instant;
fn rnd(n: usize, seed: u64) -> Vec<F128> {
    let mut s = seed;
    (0..n).map(|_| { s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407); let lo = s; s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407); F128 { lo, hi: s } }).collect()
}
fn bytes(x: &[F128]) -> &[u8] { unsafe { std::slice::from_raw_parts(x.as_ptr() as *const u8, x.len() * 16) } }
fn med(mut v: Vec<f64>) -> f64 { v.sort_by(f64::total_cmp); v[v.len() / 2] }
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
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let lanes: usize = a[1].parse().unwrap(); let mode = a[2].as_str(); let runs: usize = a[3].parse().unwrap(); let zk = a[4] == "1";
    let check = a.get(5).is_some();
    let _ = flock_prover::init_perf_thread_pool();
    let key = [7u8; 32];
    let body_rows = 3 * (1usize << 23) / lanes;
    let pad_rows = if zk { 540 } else { 0 };
    let msg = rnd((body_rows + pad_rows) * lanes, 1);
    if check {
        // reference: full ambient transform of the zero-padded coefficient array, compared on the chosen sixteenths
        let log_d = if lanes == 64 { 20 } else { 21 };
        let n = 1usize << log_d;
        let mut full = vec![F128::ZERO; n * lanes];
        full[..msg.len()].copy_from_slice(&msg);
        AdditiveNttF128::standard(log_d).forward_transform_interleaved(&mut full, lanes);
        let out = commit(&msg, lanes, mode, zk, &key);
        let first16 = match mode { "r34" => 8, "r23" => 7, "r06" => 6, "r12" => 4, _ => panic!() };
        let lo = first16 * (n / 16) * lanes;
        assert!(out.data[lo..] == full[lo..], "coset evaluation differs from the full transform");
        println!("check {lanes} lanes {mode}: sixteenths {first16}..15 equal the full ambient transform: OK");
        return;
    }
    let (mut f, mut t, mut m, mut s, mut tot) = (vec![], vec![], vec![], vec![], vec![]);
    for run in 0..=runs {
        let o = commit(&msg, lanes, mode, zk, &key);
        std::hint::black_box(&o.roots);
        if run > 0 { f.push(o.fill); t.push(o.ntt); m.push(o.mer); s.push(o.salt); tot.push(o.fill + o.ntt + o.mer + o.salt); }
    }
    println!("MEDIAN lanes {lanes} {mode} zk={} fill {:.3} ntt {:.3} merkle {:.3} salts {:.3} total {:.3}", zk as u8, med(f), med(t), med(m), med(s), med(tot));
}
