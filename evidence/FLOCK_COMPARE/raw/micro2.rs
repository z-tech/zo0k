// SCRATCH micro-benchmarks #2 for FLOCK_COMPARE MODEL (not part of the pinned checkout).
//   micro2 ntt k:lanes ...   | micro2 merkle leaves:leafbytes ... | micro2 misc
use flock_prover::field::F128;
use flock_prover::merkle::{merkle_tree, HashKind};
use flock_prover::ntt::AdditiveNttF128;
use std::hint::black_box;
use std::io::Read;
use std::time::Instant;
unsafe extern "C" { fn clock_gettime(clk: i32, ts: *mut [i64;2]) -> i32; }
fn cpu_s() -> f64 { let mut t=[0i64;2]; unsafe{clock_gettime(12,&mut t);} t[0] as f64 + t[1] as f64*1e-9 }
fn med(mut v: Vec<f64>) -> f64 { v.sort_by(f64::total_cmp); v[v.len()/2] }
fn fill(n: usize) -> Vec<F128> { let mut s=0x9E3779B97F4A7C15u64; (0..n).map(|_| { s=s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407); let lo=s; s=s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407); F128{lo,hi:s} }).collect() }
fn timeit<F: FnMut()>(reps: usize, mut f: F) -> (f64,f64) {
    f();
    let mut w=vec![]; let mut c=vec![];
    for _ in 0..reps { let c0=cpu_s(); let t=Instant::now(); f(); w.push(t.elapsed().as_secs_f64()); c.push(cpu_s()-c0); }
    (med(w),med(c))
}
fn main() {
    let _ = flock_prover::init_perf_thread_pool();
    let a: Vec<String> = std::env::args().collect();
    match a[1].as_str() {
        "ntt" => for s in &a[2..] {
            let (k,l): (usize,usize) = { let mut it=s.split(':'); (it.next().unwrap().parse().unwrap(), it.next().unwrap().parse().unwrap()) };
            let n=(1usize<<k)*l; let mut d=fill(n); let ntt=AdditiveNttF128::standard(k);
            let reps = if n >= 1<<26 {3} else if n >= 1<<20 {5} else {200};
            let (w,c)=timeit(reps, || { ntt.forward_transform_interleaved(&mut d, l); black_box(&d); });
            let bf = (l as f64)*((1u64<<k) as f64)/2.0*(k as f64);
            println!("NTT k={k} lanes={l} cells={n} wall_s={w:.6} cpu_s={c:.6} ns_per_butterfly={:.4}", w*1e9/bf);
        },
        "merkle" => for s in &a[2..] {
            let (leaves,lb): (usize,usize) = { let mut it=s.split(':'); (it.next().unwrap().parse().unwrap(), it.next().unwrap().parse().unwrap()) };
            let data: Vec<u8> = (0..leaves*lb).map(|i| (i*31) as u8).collect();
            let reps = if leaves*lb >= 1<<28 {3} else {9};
            let (w,c)=timeit(reps, || { let t=merkle_tree(&data, leaves, HashKind::Blake3); black_box(&t); });
            let blocks = leaves as f64*((lb+63)/64) as f64 + (leaves as f64-1.0);
            println!("MERKLE leaves={leaves} leaf_bytes={lb} wall_s={w:.6} cpu_s={c:.6} blocks={blocks} ns_per_block={:.3}", w*1e9/blocks);
        },
        "misc" => {
            let n=1usize<<25; let src=fill(n); let mut dst=vec![F128{lo:0,hi:0}; n];
            let (w,_)=timeit(5, || { dst.copy_from_slice(&src); black_box(&dst); });
            println!("COPY 2^25 cells (512 MiB) wall_s={w:.5}  ({:.3} ns/cell)", w*1e9/n as f64);
            // salt generation, 2^23 x 16 B = 128 MiB
            let bytes = 1usize<<27; let mut buf=vec![0u8; bytes];
            let (w,_)=timeit(3, || { let mut f=std::fs::File::open("/dev/urandom").unwrap(); f.read_exact(&mut buf).unwrap(); black_box(&buf); });
            println!("SALT /dev/urandom 128 MiB wall_s={w:.5} ({:.3} GB/s)", bytes as f64/w/1e9);
            let (w,_)=timeit(3, || { let mut h=blake3::Hasher::new_keyed(&[7u8;32]); h.update(b"salt"); let mut x=h.finalize_xof(); x.fill(&mut buf); black_box(&buf); });
            println!("SALT BLAKE3 keyed XOF 128 MiB wall_s={w:.5} ({:.3} GB/s)", bytes as f64/w/1e9);
        },
        _ => panic!(),
    }
}
