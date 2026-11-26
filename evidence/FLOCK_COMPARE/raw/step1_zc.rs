// SCRATCH, STEP 1 (a): time Flock's zero-check prover at m=32 on a synthetic satisfying instance,
// useful_bits_per_block = U (15409 / 11264 / 16384 dense).   usage: step1_zc <useful_bits> <reps>
use flock_prover::challenger::FsChallenger;
use flock_prover::hash::HashKind;
use flock_prover::zerocheck::{prove_packed_padded, PaddingSpec};
use std::hint::black_box;
use std::time::Instant;
unsafe extern "C" { fn clock_gettime(clk: i32, ts: *mut [i64;2]) -> i32; }
fn cpu_s() -> f64 { let mut t=[0i64;2]; unsafe{clock_gettime(12,&mut t);} t[0] as f64 + t[1] as f64*1e-9 }
fn med(mut v: Vec<f64>) -> f64 { v.sort_by(f64::total_cmp); v[v.len()/2] }
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let useful: usize = a[1].parse().unwrap(); let reps: usize = a[2].parse().unwrap();
    let _ = flock_prover::init_perf_thread_pool();
    let m = 32usize; let k_log = 14usize;
    let nbytes = 1usize << (m - 3); let blk_bytes = 1usize << (k_log - 3);
    let mut s = 0x9E3779B97F4A7C15u64;
    let mut rnd = || { s ^= s << 13; s ^= s >> 7; s ^= s << 17; s };
    let mut av = vec![0u8; nbytes]; let mut bv = vec![0u8; nbytes];
    for i in (0..nbytes).step_by(8) { let x = rnd().to_le_bytes(); av[i..i+8].copy_from_slice(&x); let y = rnd().to_le_bytes(); bv[i..i+8].copy_from_slice(&y); }
    // zero the padding bits of every block: bits >= useful
    let full = useful / 8; let rem = useful % 8;
    for blk in 0..(nbytes / blk_bytes) {
        let base = blk * blk_bytes;
        for v in [&mut av, &mut bv] {
            if rem != 0 { v[base + full] &= (1u8 << rem) - 1; }
            let start = base + full + if rem != 0 { 1 } else { 0 };
            for x in &mut v[start..base + blk_bytes] { *x = 0; }
        }
    }
    let cv: Vec<u8> = av.iter().zip(&bv).map(|(x, y)| x & y).collect();
    let padding = PaddingSpec { k_log, useful_bits_per_block: useful };
    println!("useful_bits_per_block={useful} m={m} threads={}", rayon::current_num_threads());
    let mut run = |tag: &str| -> (f64, f64) {
        eprintln!("##RUN {tag}");
        let mut ch = FsChallenger::with_hash(b"step1-zc", HashKind::Blake3);
        let c0 = cpu_s(); let t = Instant::now();
        let (p, c) = prove_packed_padded(&av, &bv, &cv, m, &padding, &mut ch);
        let w = t.elapsed().as_secs_f64(); let cp = cpu_s() - c0;
        black_box((&p, &c)); (w, cp)
    };
    run("warmup");
    let mut ws = vec![]; let mut cs = vec![];
    for r in 0..reps { let (w, c) = run(&r.to_string()); println!("run {r}: wall {w:.4} s cpu {c:.4} s"); ws.push(w); cs.push(c); }
    println!("MEDIAN zerocheck wall_s={:.4} cpu_s={:.4}  min={:.4}", med(ws.clone()), med(cs), ws.iter().cloned().fold(1e9, f64::min));
}
