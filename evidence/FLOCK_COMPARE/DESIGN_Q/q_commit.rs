// SCRATCH (bizook-3b): level-0 commitment timing for "Design Q" shapes on the Apple-tree kernels.
// 64 lanes; message rows R = 3 * 2^17 + pads; ambient standard domain 2^20; affine sub-domains taken as absolute sub-blocks.
//   mode r34 : positions [2^19, 2^20)            (the affine coset x^19 + span(x^<19)), rate about 3/4
//   mode r12 : positions [2^18, 2^20)            (three cosets of span(x^<18)), rate about 1/2
//   mode f31 : Flock's own shape for m = 31      (message 2^18 rows, linear domain 2^19, rate 1/2), for reference
// Usage: q_commit <mode> <runs> <zk:0|1> [split_layer]
use flock_core::field::F128;
use flock_core::hash::HashKind;
use flock_core::merkle::{self, Hash};
use flock_core::ntt::AdditiveNttF128;
use std::time::Instant;
static LANES_CELL: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
#[allow(non_snake_case)] fn LANES_() -> usize { *LANES_CELL.get().unwrap() }
fn rnd(n: usize, seed: u64) -> Vec<F128> {
    let mut s = seed;
    (0..n).map(|_| { s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407); let lo = s; s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407); F128 { lo, hi: s } }).collect()
}
fn bytes(x: &[F128]) -> &[u8] { unsafe { std::slice::from_raw_parts(x.as_ptr() as *const u8, x.len() * 16) } }
fn med(mut v: Vec<f64>) -> f64 { v.sort_by(f64::total_cmp); v[v.len() / 2] }
/// leaf digests of salted leaves: H(H(row) || salt16); returns the tree over the salted digests
fn salted_tree(rows: &[F128], n_leaves: usize, key: &[u8; 32]) -> (Vec<Hash>, f64, f64) {
    let t = Instant::now();
    let tree = merkle::merkle_tree(bytes(rows), n_leaves, HashKind::Blake3);
    let t_tree = t.elapsed().as_secs_f64();
    // salts from a keyed XOF, then one extra 48-byte hash per leaf and a rebuild of the parents (timed; this is the ZK cost)
    let t = Instant::now();
    let mut salts = vec![0u8; n_leaves * 16];
    let mut h = blake3::Hasher::new_keyed(key); h.update(b"q-salts"); h.finalize_xof().fill(&mut salts);
    let mut buf = vec![0u8; n_leaves * 64];
    for i in 0..n_leaves { buf[i * 64..i * 64 + 32].copy_from_slice(&tree[i][..]); buf[i * 64 + 32..i * 64 + 48].copy_from_slice(&salts[i * 16..i * 16 + 16]); }
    let tree2 = merkle::merkle_tree(&buf, n_leaves, HashKind::Blake3);
    (tree2, t_tree, t.elapsed().as_secs_f64())
}
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let mode = a[1].as_str(); let runs: usize = a[2].parse().unwrap(); let zk = a[3] == "1";
    let _ = flock_prover::init_perf_thread_pool();
    let lanes: usize = std::env::var("Q_LANES").ok().map(|v| v.parse().unwrap()).unwrap_or(64);
    LANES_CELL.set(lanes).unwrap();
    let sh = (64 / lanes).trailing_zeros() as usize; // extra log2 positions
    let key = [7u8; 32];
    let pad_rows = 537usize;
    let r_body = 3usize << (17 + sh);
    let r_all = r_body + if zk { pad_rows } else { 0 };
    let log_d = 20usize + sh;
    let ntt = AdditiveNttF128::standard(log_d);
    let msg = rnd(r_all * LANES_(), 1);
    let (mut t_fill, mut t_ntt, mut t_mer, mut t_salt, mut tot) = (vec![], vec![], vec![], vec![], vec![]);
    for run in 0..=runs {
        let t0 = Instant::now();
        let (fill, nt, mer, sal);
        match mode {
            "r34" => {
                // ambient buffer; only the upper half is touched (lower half stays unmapped)
                let mut data = vec![F128::ZERO; (1usize << log_d) * LANES_()];
                let half = (1usize << (19 + sh)) * LANES_();
                let t = Instant::now();
                data[half..half + msg.len()].copy_from_slice(&msg);
                fill = t.elapsed().as_secs_f64();
                let t = Instant::now();
                let split: usize = a.get(4).map(|x| x.parse().unwrap()).unwrap_or(0);
                if split == 0 {
                    ntt.forward_transform_interleaved_block_range(&mut data, LANES_(), 1, log_d, 1, 2, 0);
                } else {
                    ntt.forward_transform_interleaved_block_range(&mut data, LANES_(), 1, split, 1, 2, 0);
                    let sub = LANES_() << (log_d - split);
                    let nb = 1usize << (split - 1);
                    for bl in 0..nb { let b = nb + bl; ntt.forward_transform_interleaved_deep_subtree_pairs(&mut data[b * sub..(b + 1) * sub], LANES_(), split, split, log_d, b); }
                }
                nt = t.elapsed().as_secs_f64();
                if zk { let (tr, a1, a2) = salted_tree(&data[half..], 1 << (19 + sh), &key); std::hint::black_box(&tr); mer = a1; sal = a2; }
                else { let t = Instant::now(); let tr = merkle::merkle_tree(bytes(&data[half..]), 1 << (19 + sh), HashKind::Blake3); std::hint::black_box(&tr); mer = t.elapsed().as_secs_f64(); sal = 0.0; }
            }
            "r12" => {
                let mut data = vec![F128::ZERO; (1usize << log_d) * LANES_()];
                let q = (1usize << (18 + sh)) * LANES_();
                let (t0w, t1w) = (ntt.twiddle(1, 0), ntt.twiddle(1, 1));
                let one = F128 { lo: 1, hi: 0 };
                let (c1, c2, c3) = (t0w + one, t1w, t1w + one);
                let t = Instant::now();
                // u = coefficient rows [0, 2^18), v = rows [2^18, r_all) (zero beyond); pieces 1,2,3 = u + c * v
                let u = &msg[..q];
                let v = &msg[q..];
                {
                    let (_p0, rest) = data.split_at_mut(q);
                    let (p1, rest) = rest.split_at_mut(q);
                    let (p2, p3) = rest.split_at_mut(q);
                    for i in 0..q {
                        let ui = u[i];
                        if i < v.len() { let vi = v[i]; p1[i] = ui + c1 * vi; p2[i] = ui + c2 * vi; p3[i] = ui + c3 * vi; }
                        else { p1[i] = ui; p2[i] = ui; p3[i] = ui; }
                    }
                }
                fill = t.elapsed().as_secs_f64();
                let t = Instant::now();
                let split: usize = a.get(4).map(|x| x.parse().unwrap()).unwrap_or(0);
                if split == 0 {
                    ntt.forward_transform_interleaved_block_range(&mut data, LANES_(), 2, log_d, 1, 4, 0);
                } else {
                    ntt.forward_transform_interleaved_block_range(&mut data, LANES_(), 2, split, 1, 4, 0);
                    let sub = LANES_() << (log_d - split);
                    let per = 1usize << (split - 2);
                    for b in per..4 * per { ntt.forward_transform_interleaved_deep_subtree_pairs(&mut data[b * sub..(b + 1) * sub], LANES_(), split, split, log_d, b); }
                }
                nt = t.elapsed().as_secs_f64();
                let mut m = 0.0; let mut s = 0.0;
                for p in 1..4 {
                    if zk { let (tr, a1, a2) = salted_tree(&data[p * q..(p + 1) * q], 1 << (18 + sh), &key); std::hint::black_box(&tr); m += a1; s += a2; }
                    else { let t = Instant::now(); let tr = merkle::merkle_tree(bytes(&data[p * q..(p + 1) * q]), 1 << (18 + sh), HashKind::Blake3); std::hint::black_box(&tr); m += t.elapsed().as_secs_f64(); }
                }
                mer = m; sal = s;
            }
            "f31" => {
                let mut data = vec![F128::ZERO; (1usize << (19 + sh)) * LANES_()];
                let m18 = &msg[..(1usize << 18) * LANES_()];
                let t = Instant::now();
                flock_core::pcs::commit::replicate_message_fill(&mut data, m18);
                fill = t.elapsed().as_secs_f64();
                let n19 = AdditiveNttF128::standard(19);
                let t = Instant::now();
                n19.forward_transform_interleaved_from_layer(&mut data, LANES_(), 1);
                nt = t.elapsed().as_secs_f64();
                let t = Instant::now(); let tr = merkle::merkle_tree(bytes(&data), 1 << 19, HashKind::Blake3); std::hint::black_box(&tr); mer = t.elapsed().as_secs_f64(); sal = 0.0;
            }
            _ => panic!("mode"),
        }
        let e = t0.elapsed().as_secs_f64();
        if run > 0 { t_fill.push(fill); t_ntt.push(nt); t_mer.push(mer); t_salt.push(sal); tot.push(fill + nt + mer + sal); println!("run {run}: fill {fill:.3} ntt {nt:.3} merkle {mer:.3} salt {sal:.3} sum {:.3} (wall incl alloc {e:.3})", fill + nt + mer + sal); }
    }
    println!("MEDIAN {mode} zk={} fill {:.3} ntt {:.3} merkle {:.3} salt {:.3} total {:.3}", zk as u8, med(t_fill), med(t_ntt), med(t_mer), med(t_salt), med(tot));
}
