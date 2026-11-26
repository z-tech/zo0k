//! lever1: tight witness generation, scalar vs lane-sliced (NEON on aarch64), cold (fresh allocation) and warm (reused buffers).
//! Usage: lever1_witness [log2_blocks] [reps]
use bizook_pk::tight::*;
use std::time::Instant;
fn med(mut v: Vec<f64>) -> f64 { v.sort_by(f64::total_cmp); v[v.len() / 2] }
#[repr(C)] struct Ru { utime: (i64, i32), stime: (i64, i32), rest: [i64; 14] }
unsafe extern "C" { fn getrusage(who: i32, r: *mut Ru) -> i32; }
fn cpu() -> f64 { let mut ru: Ru = unsafe { std::mem::zeroed() }; unsafe { getrusage(0, &mut ru) }; ru.utime.0 as f64 + ru.utime.1 as f64 * 1e-6 + ru.stime.0 as f64 + ru.stime.1 as f64 * 1e-6 }
fn main() {
    let lg: usize = std::env::args().nth(1).map(|x| x.parse().unwrap()).unwrap_or(18);
    let reps: usize = std::env::args().nth(2).map(|x| x.parse().unwrap()).unwrap_or(7);
    let _ = flock_core::init_perf_thread_pool();
    let n = 1usize << lg;
    let blocks = test_blocks(0xC0FFEE, n);
    let mut report = |name: &str, f: &mut dyn FnMut()| {
        f();
        let (mut w, mut c) = (vec![], vec![]);
        for _ in 0..reps { let (c0, t) = (cpu(), Instant::now()); f(); w.push(t.elapsed().as_secs_f64()); c.push(cpu() - c0); }
        println!("{name:34} {} blocks, threads={}: wall median {:.4} s (min {:.4}), cpu median {:.4} s", n, rayon::current_num_threads(), med(w.clone()), w.iter().cloned().fold(1e9, f64::min), med(c));
    };
    report("scalar generate (cold alloc)", &mut || { std::hint::black_box(generate(&blocks)); });
    report("lane/best generate (cold alloc)", &mut || { std::hint::black_box(generate_simd(&blocks)); });
    let mut wb = alloc_witness(n);
    report("lane/best into reused buffers", &mut || { generate_simd_into(&mut wb, &blocks); std::hint::black_box(&wb); });
    let mut wp = alloc_witness(n);
    report("portable lanes into reused", &mut || { generate_lanes_into::<PortableLanes>(&mut wp, &blocks); std::hint::black_box(&wp); });
    let mut wst = alloc_witness(n);
    let mut stp = vec![0u8; n / 8 * STRIPE_BYTES];
    report("lane/best + lincheck stripes", &mut || { generate_simd_stripes_into(&mut wst, &mut stp, &blocks); std::hint::black_box(&stp); });
    let mut co = vec![]; for _ in 0..5 { co.push(compute_only(&blocks)); }
    println!("compute-only (stores to one L1-resident buffer): median {:.4} s", med(co));
    let r = generate(&blocks);
    println!("equal to scalar: a {} b {} c {} z {}", bytes(&wb.a) == bytes(&r.a), bytes(&wb.b) == bytes(&r.b), bytes(&wb.c) == bytes(&r.c), bytes(&wb.z) == bytes(&r.z));
}
// compute-only probe (appended by lever1): all blocks write into one small buffer
#[allow(dead_code)]
pub fn compute_only(blocks: &[Block]) -> f64 {
    let mut buf = vec![0u64; 4 * (3 * 256 + 176)];
    let p = buf.as_mut_ptr();
    let t = Instant::now();
    for bl in blocks.chunks(4) {
        let bl: &[Block; 4] = bl.try_into().unwrap();
        unsafe { build_blocks_lanes::<BestLanes>(bl, std::array::from_fn(|l| p.add(l * 256)), std::array::from_fn(|l| p.add(1024 + l * 256)), std::array::from_fn(|l| p.add(2048 + l * 256)), std::array::from_fn(|l| p.add(3072 + l * 176))) };
    }
    std::hint::black_box(&buf);
    t.elapsed().as_secs_f64()
}
