//! LEVER 3 benchmark, 44 lanes (32+8+4), salted 768 B leaves: level-0 commit variants, A/B/C/D interleaved within each rep
//! (shared machine). Reports medians of wall and process CPU time.
//!   R2   = commit0 (rate 1/2, n0 = 2^20, as in checkpoint 3, read-only baseline)
//!   C3   = coset::commit_cosets (rate 2/3, n0 = 3*2^18, unfused: leaf array + vendored merkle_tree per coset)
//!   F4   = coset::commit_cosets_fused with 4 cosets (rate 1/2, same fused pipeline, apples-to-apples for F3)
//!   F3   = coset::commit_cosets_fused with 3 cosets (rate 2/3)
//! Usage: coset_bench [log_c=18] [reps=7] [zk:1|0]; env COSET_SPLIT=<layer> overrides the deep-block layer.
use bizook_pk::{commit0, coset, coset_aff};
use flock_core::field::F128;
unsafe extern "C" { fn clock() -> u64; }
fn cpu() -> f64 { unsafe { clock() as f64 / 1e6 } }
fn med(mut v: Vec<f64>) -> f64 { v.sort_by(f64::total_cmp); v[v.len() / 2] }
fn main() {
    let lc: usize = std::env::args().nth(1).map(|x| x.parse().unwrap()).unwrap_or(18);
    let reps: usize = std::env::args().nth(2).map(|x| x.parse().unwrap()).unwrap_or(7);
    let zk = std::env::args().nth(3).map(|x| x != "0").unwrap_or(true);
    let split: Option<usize> = std::env::var("COSET_SPLIT").ok().map(|x| x.parse().unwrap());
    let _ = flock_core::init_perf_thread_pool();
    let b0 = 2usize << lc;
    let mut s = 1u64;
    let z: Vec<F128> = (0..commit0::LANES * b0).map(|_| { s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407); let lo = s; s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407); F128 { lo, hi: s } }).collect();
    let names = ["R2 commit0 rate 1/2 SUBSPACE", "F4 subspace 4 cosets rate 1/2", "F3 subspace 3 cosets rate 2/3", "A4 AFFINE rate 1/2 (n0=2^20)", "A3 AFFINE rate 2/3 (3*2^18)"];
    let run = |w: usize| -> [f64; 7] {
        let (c0, t0) = (cpu(), std::time::Instant::now());
        let t = match w {
            0 => { let l = commit0::commit_level0(&z, lc + 2, zk, false); std::hint::black_box(&l); let t = l.timings; [t.gather_s, t.ntt_s, t.assemble_s, t.salts_s, t.tree_s] }
            1 => { let l = coset::commit_cosets_fused(&z, lc, 4, zk, false, None, split); std::hint::black_box(&l); let t = l.timings; [t.gather_s, t.ntt_s, t.assemble_s, t.salts_s, t.tree_s] }
            2 => { let l = coset::commit_cosets_fused(&z, lc, 3, zk, false, None, split); std::hint::black_box(&l); let t = l.timings; [t.gather_s, t.ntt_s, t.assemble_s, t.salts_s, t.tree_s] }
            3 => { let l = coset_aff::commit_affine(&z, lc, 4, 4, zk, false, None, split.map(|x| x + 1)); std::hint::black_box(&l); let t = l.timings; [t.gather_s, t.ntt_s, t.assemble_s, t.salts_s, t.tree_s] }
            _ => { let l = coset_aff::commit_affine(&z, lc, 4, 3, zk, false, None, split.map(|x| x + 1)); std::hint::black_box(&l); let t = l.timings; [t.gather_s, t.ntt_s, t.assemble_s, t.salts_s, t.tree_s] }
        };
        let e = t0.elapsed().as_secs_f64();
        [t[0], t[1], t[2], t[3], t[4], e, cpu() - c0]
    };
    for w in 0..5 { run(w); }
    let mut rows: Vec<Vec<[f64; 7]>> = vec![vec![]; 5];
    for r in 0..reps { for k in 0..5 { let w = (k + r) % 5; rows[w].push(run(w)); } }
    println!("zk={zk} threads={} log_c={lc}", rayon::current_num_threads());
    for w in 0..5 {
        let m = |i: usize| med(rows[w].iter().map(|r| r[i]).collect());
        println!("{:32} gather {:.4} | NTT {:.4} | assembly {:.4} | salts {:.4} | Merkle {:.4} | WALL {:.4} | CPU {:.4} (median of {})", names[w], m(0), m(1), m(2), m(3), m(4), m(5), m(6), reps);
    }
    let mw = |w: usize| med(rows[w].iter().map(|r| r[5]).collect());
    println!("vs commit0 (wall): subspace F3 {:+.4}; AFFINE A4 (rate 1/2, privacy-correct) {:+.4} s ({:+.1}%); AFFINE A3 (rate 2/3) saves {:.4} s ({:.1}%) vs commit0 and {:.4} s ({:.1}%) vs A4",
        mw(2) - mw(0), mw(3) - mw(0), 100.0 * (mw(3) / mw(0) - 1.0), mw(0) - mw(4), 100.0 * (1.0 - mw(4) / mw(0)), mw(3) - mw(4), 100.0 * (1.0 - mw(4) / mw(3)));
}
