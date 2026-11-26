//! Lever 2: tight lincheck on the XOR DAG, T44 shape.  Usage: open_lincheck_bench [log_blocks] [reps] [dag.bin]
use bizook_pk::open_lincheck::*;
use bizook_pk::open_stat::rand_f128;
use flock_core::field::F128;
use std::time::Instant;
#[repr(C)] struct Ru { ut: (i64, i32, i32), st: (i64, i32, i32), rest: [i64; 14] }
unsafe extern "C" { fn getrusage(who: i32, ru: *mut Ru) -> i32; }
fn cpu() -> f64 { let mut r: Ru = unsafe { std::mem::zeroed() }; unsafe { getrusage(0, &mut r) }; r.ut.0 as f64 + r.ut.1 as f64 * 1e-6 }
fn med(mut v: Vec<f64>) -> f64 { v.sort_by(f64::total_cmp); v[v.len() / 2] }
fn run<T>(reps: usize, mut f: impl FnMut() -> T) -> (f64, f64, f64) {
    let _ = f(); let (mut w, mut c) = (vec![], vec![]);
    for _ in 0..reps { let c0 = cpu(); let t = Instant::now(); let r = f(); w.push(t.elapsed().as_secs_f64()); c.push(cpu() - c0); std::hint::black_box(r); }
    (med(w.clone()), med(c), w.iter().cloned().fold(1e9, f64::min))
}
fn main() {
    let lb: usize = std::env::args().nth(1).map(|x| x.parse().unwrap()).unwrap_or(18);
    let reps: usize = std::env::args().nth(2).map(|x| x.parse().unwrap()).unwrap_or(7);
    let dagp = std::env::args().nth(3).unwrap_or("../../evidence/FLOCK_COMPARE/PROTO/lever2_tight_dag.bin".into());
    let nb = 1usize << lb; let bb = 1408usize; let kb = 8 * bb;
    let mut s = 5u64;
    let blocks: Vec<u8> = (0..nb * bb).map(|_| { s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407); (s >> 33) as u8 }).collect();
    let eq: Vec<F128> = (0..nb).map(|_| rand_f128(&mut s)).collect();
    let mut st = vec![0u8; blocks.len()];
    println!("LINCHECK tight: 2^{lb} blocks x 11,264 bits ({:.0} MB stripe layout), 1 thread", st.len() as f64 / 1e6);
    let r = run(reps, || { pack_stripes(&blocks, bb, &mut st); st[5] }); println!("  pack block-major -> stripes (scalar 8x8 transposes)  wall med {:.4} | cpu {:.4} | min {:.4}", r.0, r.1, r.2);
    let r = run(reps, || { let mut o = vec![F128::ZERO; kb]; fold_stripes(&st, kb, &eq, &mut o); o }); println!("  z-fold on stripes (NEON tile 8, 369M lookups)        wall med {:.4} | cpu {:.4} | min {:.4}  = {:.3} ns/lookup", r.0, r.1, r.2, r.0 * 1e9 / (st.len() as f64));
    for (name, f) in [("T=4", fold_stripes_t::<4> as fn(&[u8], usize, &[F128], &mut [F128])), ("T=8", fold_stripes_t::<8>), ("T=16", fold_stripes_t::<16>), ("T=32", fold_stripes_t::<32>)] {
        let r = run(reps, || { let mut o = vec![F128::ZERO; kb]; f(&st, kb, &eq, &mut o); o }); println!("  z-fold tile {name}: wall med {:.4} | cpu {:.4} | min {:.4}", r.0, r.1, r.2);
    }
    {
        let z2 = vec![0x5Au8; (1usize << (14 + lb)) / 8];
        let r = run(3.min(reps), || flock_core::lincheck::partial_fold_packed_z_fast_padded(&z2, 14 + lb, 14, 11264, &eq)); println!("  Flock partial_fold_packed_z_fast_padded (k_log 14, useful 11264, vendored public entry; the NEON tiled kernel is crate-private): wall med {:.4} | cpu {:.4} | min {:.4}", r.0, r.1, r.2);
    }
    let d = XorDag::parse(&std::fs::read(&dagp).expect("dag file"));
    let eqr: Vec<F128> = (0..d.rows.len()).map(|_| rand_f128(&mut s)).collect(); let al = rand_f128(&mut s);
    let mut g = vec![];
    let r = run(reps, || { d.adjoint(&eqr, al, &mut g); g[3] }); println!("  XOR-DAG adjoint ({} gates, {} rows)                wall med {:.6} | cpu {:.6} | min {:.6}", d.gates.len(), d.rows.len(), r.0, r.1, r.2);
}
