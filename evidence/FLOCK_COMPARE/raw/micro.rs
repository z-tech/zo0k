// SCRATCH micro-benchmarks for FLOCK_COMPARE stage 1 (not part of the pinned checkout).
use flock_prover::field::F128;
use flock_prover::merkle::{merkle_tree, HashKind};
use flock_prover::ntt::AdditiveNttF128;
use std::hint::black_box;
use std::time::Instant;
unsafe extern "C" { fn clock_gettime(clk: i32, ts: *mut [i64;2]) -> i32; }
fn cpu_s() -> f64 { let mut t=[0i64;2]; unsafe{clock_gettime(12,&mut t);} t[0] as f64 + t[1] as f64*1e-9 }
fn med(mut v: Vec<f64>) -> f64 { v.sort_by(f64::total_cmp); v[v.len()/2] }
fn fill(n: usize) -> Vec<F128> { let mut s=0x9E3779B97F4A7C15u64; (0..n).map(|_| { s=s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407); let lo=s; s=s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407); F128{lo,hi:s} }).collect() }
fn timeit<F: FnMut()>(name: &str, reps: usize, mut f: F) -> f64 {
    f(); // warm-up
    let mut w=vec![]; let mut c=vec![];
    for _ in 0..reps { let c0=cpu_s(); let t=Instant::now(); f(); w.push(t.elapsed().as_secs_f64()); c.push(cpu_s()-c0); }
    let (mw,mc)=(med(w.clone()),med(c));
    println!("{:<58} median wall {:8.4} s  cpu {:8.4} s  (min {:.4})", name, mw, mc, w.iter().cloned().fold(1e9,f64::min));
    mw
}
fn main() {
    let _ = flock_prover::init_perf_thread_pool();
    println!("threads={}", rayon::current_num_threads());
    let which = std::env::args().nth(1).unwrap_or("all".into());
    if which=="all"||which=="field" {
        let n = 1usize<<25;
        let mut a = fill(n); let b = fill(n); let s = F128{lo:0x1234567,hi:0x89abcdef};
        let t = timeit("F128 a[i]=a[i]*s+b[i], 2^25 cells (streaming)", 5, || { for i in 0..n { a[i] = a[i]*s + b[i]; } black_box(&a); });
        println!("   -> {:.3} ns per mul-add cell", t*1e9/n as f64);
        let mut acc=F128{lo:0,hi:0};
        let t = timeit("F128 dot(a,b) 2^25 cells (streaming)", 5, || { let mut x=F128{lo:0,hi:0}; for i in 0..n { x = x + a[i]*b[i]; } acc = x; black_box(&acc); });
        println!("   -> {:.3} ns per mul-add cell", t*1e9/n as f64);
    }
    if which=="all"||which=="ntt" {
        for &(k,lanes) in &[(20usize,64usize),(23,16),(22,16)] {
            let n=(1usize<<k)*lanes; let mut d=fill(n); let ntt=AdditiveNttF128::standard(k);
            let t = timeit(&format!("NTT interleaved forward k={k} lanes={lanes} ({} cells, {} butterflies)", n, (lanes<<k)/2*k), 3, || { ntt.forward_transform_interleaved(&mut d, lanes); black_box(&d); });
            println!("   -> {:.3} ns/butterfly", t*1e9/((lanes<<k)/2*k) as f64);
        }
    }
    if which=="all"||which=="merkle" {
        for &(leaves,leaf_b) in &[(1usize<<20,1024usize),(1<<23,256),(1<<23,272),(1<<22,272),(1<<22,256)] {
            let data: Vec<u8> = (0..leaves*leaf_b).map(|i| (i*31) as u8).collect();
            timeit(&format!("Merkle BLAKE3 {} leaves x {} B ({} MB)", leaves, leaf_b, leaves*leaf_b>>20), 3, || { let t=merkle_tree(&data, leaves, HashKind::Blake3); black_box(&t); });
        }
    }
}
