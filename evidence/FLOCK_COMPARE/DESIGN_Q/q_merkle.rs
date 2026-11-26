// SCRATCH (bizook-3b): where does Merkle time go for different leaf sizes at a fixed number of bytes (512 MiB)?
use flock_core::hash::HashKind;
use flock_core::merkle;
use std::time::Instant;
fn med(mut v: Vec<f64>) -> f64 { v.sort_by(f64::total_cmp); v[v.len() / 2] }
fn main() {
    let _ = flock_prover::init_perf_thread_pool();
    let total: usize = 512 << 20;
    let mut data = vec![0u8; total];
    let mut s = 0x1234_5678_9abc_def0u64;
    for c in data.chunks_mut(8) { s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407); c.copy_from_slice(&s.to_le_bytes()); }
    for leaf in [1024usize, 512, 256, 128, 64] {
        let n = total / leaf;
        let mut t = vec![];
        for _ in 0..5 { let i = Instant::now(); let tr = merkle::merkle_tree(&data, n, HashKind::Blake3); std::hint::black_box(&tr); t.push(i.elapsed().as_secs_f64()); }
        let m = med(t);
        println!("leaf {leaf:5} B x {n:8} leaves: tree {m:.3} s = {:.3} ns/byte", m * 1e9 / total as f64);
    }
    // parents only: a tree over n 64-byte leaves costs n leaf hashes + n-1 pair hashes; isolate the pair cost at the leaf counts above
    for lg in [19usize, 20, 21] {
        let n = 1usize << lg;
        let d = &data[..n * 64];
        let mut t = vec![];
        for _ in 0..5 { let i = Instant::now(); let tr = merkle::merkle_tree(d, n, HashKind::Blake3); std::hint::black_box(&tr); t.push(i.elapsed().as_secs_f64()); }
        println!("2^{lg} leaves of 64 B: tree {:.4} s ({:.1} ns per leaf incl. its share of parents)", med(t.clone()), med(t) * 1e9 / n as f64);
    }
}
