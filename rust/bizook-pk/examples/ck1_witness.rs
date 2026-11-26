//! Checkpoint 1 micro-benchmark: tight witness generation at 2^18 blocks. Usage: ck1_witness [log2_blocks] [reps]
use std::time::Instant;
use bizook_pk::tight::*;
fn med(mut v: Vec<f64>) -> f64 { v.sort_by(f64::total_cmp); v[v.len() / 2] }
fn main() {
    let lg: u32 = std::env::args().nth(1).map(|x| x.parse().unwrap()).unwrap_or(18);
    let reps: usize = std::env::args().nth(2).map(|x| x.parse().unwrap()).unwrap_or(7);
    let n = 1usize << lg;
    let blocks = test_blocks(0xC0FFEE, n);
    let mut t = vec![];
    drop(generate(&blocks));
    for _ in 0..reps { let s = Instant::now(); let w = generate(&blocks); t.push(s.elapsed().as_secs_f64()); std::hint::black_box(&w); }
    println!("CK1 tight witness generation, {} blocks, threads={}: median {:.4} s (min {:.4}), {} MiB z, a/b/c live {} MiB each",
        n, rayon::current_num_threads(), med(t.clone()), t.iter().cloned().fold(1e9, f64::min), n * Z_BYTES_PER_BLOCK >> 20, n * LIVE_BYTES >> 20);
}
