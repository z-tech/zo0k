// SCRATCH (bizook-3b): check the sixteen-leaf NEON kernel for n-block (optionally salted) leaves against a scalar reference and
// against the stock Merkle tree, then time it at 512-byte leaves.
use flock_core::hash::HashKind;
use flock_core::merkle;
use std::time::Instant;
fn med(mut v: Vec<f64>) -> f64 { v.sort_by(f64::total_cmp); v[v.len() / 2] }
fn main() {
    let _ = flock_prover::init_perf_thread_pool();
    let mut s = 0x9E37_79B9_7F4A_7C15u64;
    let mut next = move || { s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407); s };
    // correctness
    for &leaf in &[64usize, 128, 256, 512, 704, 768] {
        let n = 64usize;
        let data: Vec<u8> = (0..n * leaf).map(|_| (next() >> 33) as u8).collect();
        let salts: Vec<u8> = (0..n * 16).map(|_| (next() >> 33) as u8).collect();
        let t_ns = merkle::merkle_tree_leafn(&data, n, None);
        let t_s = merkle::merkle_tree_leafn(&data, n, Some(&salts));
        assert_eq!(t_ns, merkle::merkle_tree_leafn_with(&data, n, None, false), "two kernels differ (unsalted) at {leaf}");
        assert_eq!(t_s, merkle::merkle_tree_leafn_with(&data, n, Some(&salts), false), "two kernels differ (salted) at {leaf}");
        for i in 0..n {
            let row = &data[i * leaf..(i + 1) * leaf];
            assert_eq!(t_ns[i], merkle::leafn_reference(row, None), "unsalted leaf {i} size {leaf}");
            let sa: [u8; 16] = salts[i * 16..(i + 1) * 16].try_into().unwrap();
            assert_eq!(t_s[i], merkle::leafn_reference(row, Some(&sa)), "salted leaf {i} size {leaf}");
        }
        if leaf.is_power_of_two() {
            let stock = merkle::merkle_tree(&data, n, HashKind::Blake3);
            assert_eq!(stock, t_ns, "stock tree differs at leaf size {leaf}");
        }
    }
    // the salted leaf equals the chaining value of BLAKE3 over row || salt; cross-check the scalar reference against the blake3
    // crate for a single-chunk ROOT hash by recomputing with the ROOT flag is not exposed, so the reference is checked through
    // the stock tree equality above (same compression, same flags) for the unsalted case.
    println!("correctness: kernel == scalar reference (salted and unsalted) and == stock tree, leaf sizes 64..768: OK");
    let total: usize = 512 << 20;
    let data: Vec<u8> = { let mut v = vec![0u8; total]; for c in v.chunks_mut(8) { c.copy_from_slice(&next().to_le_bytes()); } v };
    for &leaf in &[1024usize, 512, 256, 128] {
        if leaf == 1024 { let n = total / leaf; let mut a = vec![]; for _ in 0..5 { let t = Instant::now(); let tr = merkle::merkle_tree(&data, n, HashKind::Blake3); std::hint::black_box(&tr); a.push(t.elapsed().as_secs_f64()); } println!("512 MiB, leaf 1024 B x {n}: stock {:.3} s", med(a)); continue; }
        let n = total / leaf;
        let salts: Vec<u8> = { let mut v = vec![0u8; n * 16]; for c in v.chunks_mut(8) { c.copy_from_slice(&next().to_le_bytes()); } v };
        let (mut a, mut b, mut c) = (vec![], vec![], vec![]);
        for _ in 0..5 {
            let t = Instant::now(); let tr = merkle::merkle_tree(&data, n, HashKind::Blake3); std::hint::black_box(&tr); a.push(t.elapsed().as_secs_f64());
            let t = Instant::now(); let tr = merkle::merkle_tree_leafn(&data, n, None); std::hint::black_box(&tr); b.push(t.elapsed().as_secs_f64());
            let t = Instant::now(); let tr = merkle::merkle_tree_leafn(&data, n, Some(&salts)); std::hint::black_box(&tr); c.push(t.elapsed().as_secs_f64());
        }
        println!("512 MiB, leaf {leaf} B x {n}: stock {:.3} s | kernel {:.3} s | kernel salted {:.3} s", med(a), med(b), med(c));
    }
}
