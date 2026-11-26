//! Checkpoint 3 micro-benchmark: level-0 encode (44 lanes = 32+8+4) + salted batched-leaf Merkle at T44 size (2^19 rows, n0 = 2^20).
//! Usage: ck3_commit0 [log_n0] [reps] [zk:1|0]
use bizook_pk::commit0::*;
use flock_core::field::F128;
fn med(mut v: Vec<f64>) -> f64 { v.sort_by(f64::total_cmp); v[v.len() / 2] }
fn main() {
    let lg: usize = std::env::args().nth(1).map(|x| x.parse().unwrap()).unwrap_or(20);
    let reps: usize = std::env::args().nth(2).map(|x| x.parse().unwrap()).unwrap_or(5);
    let zk = std::env::args().nth(3).map(|x| x != "0").unwrap_or(true);
    let _ = flock_core::init_perf_thread_pool();
    let b0 = 1usize << (lg - 1);
    let mut s = 1u64;
    let z: Vec<F128> = (0..LANES * b0).map(|_| { s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407); let lo = s; s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407); F128 { lo, hi: s } }).collect();
    drop(commit_level0(&z, lg, zk, false));
    let mut rows: Vec<[f64; 6]> = vec![];
    for _ in 0..reps {
        let l = commit_level0(&z, lg, zk, false);
        let t = l.timings;
        rows.push([t.gather_s, t.ntt_s, t.assemble_s, t.salts_s, t.tree_s, t.gather_s + t.ntt_s + t.assemble_s + t.salts_s + t.tree_s]);
        std::hint::black_box(&l);
    }
    let m = |i: usize| med(rows.iter().map(|r| r[i]).collect());
    println!("CK3 level-0 commit, n0=2^{} (44 lanes, {} leaves of {} B), zk={}, threads={}: gather {:.4} | NTT(32+8+4) {:.4} | leaf assembly {:.4} | salts {:.4} | Merkle tree {:.4} | TOTAL {:.4} s (median of {})",
        lg, 1usize << lg, if zk { SALTED_LEAF_BYTES } else { ROW_BYTES }, zk, rayon::current_num_threads(), m(0), m(1), m(2), m(3), m(4), m(5), reps);
}
