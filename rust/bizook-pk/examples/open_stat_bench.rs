//! Lever 2 benchmark: statistics form of the level-0 opening at the T44 shape (2^18 blocks, 88 cells, 44 live columns of 64).
//! Usage: open_stat_bench [log_blocks] [reps].  Rows: S4 (Gram + 6 round messages), S5 (stream witness once), S6 (folded kernel),
//! standalone statistic (the non-pinned cost), dense kernel (reference), later-level folds.
use bizook_pk::open_sigma::{SigmaTables, sigma_all, eq_table};
use bizook_pk::open_stat::*;
use flock_core::field::F128;
use std::time::Instant;
#[repr(C)] struct Ru { ut: (i64, i32, i32), st: (i64, i32, i32), rest: [i64; 14] }
unsafe extern "C" { fn getrusage(who: i32, ru: *mut Ru) -> i32; }
fn cpu() -> f64 { let mut r: Ru = unsafe { std::mem::zeroed() }; unsafe { getrusage(0, &mut r) }; r.ut.0 as f64 + r.ut.1 as f64 * 1e-6 + r.st.0 as f64 + r.st.1 as f64 * 1e-6 }
fn med(mut v: Vec<f64>) -> f64 { v.sort_by(f64::total_cmp); v[v.len() / 2] }
fn run<T>(reps: usize, mut f: impl FnMut() -> T) -> (f64, f64, f64) {
    let _ = f();
    let (mut w, mut c) = (vec![], vec![]);
    for _ in 0..reps { let c0 = cpu(); let t = Instant::now(); let r = f(); w.push(t.elapsed().as_secs_f64()); c.push(cpu() - c0); std::hint::black_box(r); }
    let mn = w.iter().cloned().fold(1e9, f64::min);
    (med(w), med(c), mn)
}
fn show(name: &str, r: (f64, f64, f64)) { println!("  {name:<58} wall med {:.4} s | cpu {:.4} | min {:.4}", r.0, r.1, r.2); }
fn main() {
    let lb: usize = std::env::args().nth(1).map(|x| x.parse().unwrap()).unwrap_or(18);
    let reps: usize = std::env::args().nth(2).map(|x| x.parse().unwrap()).unwrap_or(7);
    let nb = 1usize << lb;
    let mut s = 17u64;
    println!("OPEN-SIDE statistics form, 2^{lb} blocks x 88 cells = {} cells ({:.0} MB), 1 thread", nb * 88, (nb * 88 * 16) as f64 / 1e6);
    // calibration of the generic mul-add on this machine and moment
    {
        let n = 1usize << 22; let a: Vec<F128> = (0..n).map(|_| rand_f128(&mut s)).collect(); let b: Vec<F128> = (0..n).map(|_| rand_f128(&mut s)).collect();
        let mut c = a.clone(); let cc = rand_f128(&mut s);
        let r = run(reps, || { for i in 0..n { c[i] = c[i] * cc + b[i]; } c[7] });
        println!("  calibration: generic mul-add a[i]=a[i]*c+b[i] {:.3} ns/cell (this session; recorded 1.82 ns on a quiet machine)", r.0 * 1e9 / n as f64);
    }
    let f: Vec<F128> = (0..nb * 88).map(|_| rand_f128(&mut s)).collect();
    let e: Vec<F128> = eq_table(&(0..lb).map(|_| rand_f128(&mut s)).collect::<Vec<_>>());
    let e2: Vec<F128> = eq_table(&(0..lb).map(|_| rand_f128(&mut s)).collect::<Vec<_>>());
    let g: Vec<F128> = (0..88 * 128).map(|_| rand_f128(&mut s)).collect();
    for (name, lay) in [("aligned (46 fold mults/row)", Layout::t44_aligned()), ("prefix 0..43 (63 fold mults/row)", Layout::t44_prefix())] {
        println!("layout {name}");
        let th: Vec<F128> = (0..6).map(|_| rand_f128(&mut s)).collect();
        let a_cm: Vec<F128> = (0..88 * 128).map(|_| rand_f128(&mut s)).collect(); // statistic in the free case (value irrelevant for timing)
        show("S4a Gram matrices G_h (2*44*44*128 mul-adds)", run(reps, || gram(&lay, &g, &a_cm)));
        let gm = gram(&lay, &g, &a_cm);
        show("S4b six round messages from the Gram matrices", run(reps, || messages_from_gram(&lay, &gm, &th[..5], 6)));
        let w: Vec<F128> = (0..44).map(|c| fold_weight(6, lay.pos[c], &th)).collect();
        show("S5  witness streamed once, 44 mul-adds/row (lazy PMULL dot)", run(reps, || { let mut o = vec![F128::ZERO; 2 * nb]; fold_rows_fixed(&f, 44, &w, &mut o); o }));
        let gb = fold_generators(&lay, &g, &w);
        show("S6a folded generators + byte tables (1 claim)", run(reps, || FoldedKernel::build(&fold_generators(&lay, &g, &w))));
        let fk = FoldedKernel::build(&gb); let fk2 = FoldedKernel::build(&gb);
        show("S6b folded kernel rows, 1 claim (2 x 16 lookups/block)", run(reps, || { let mut o = vec![F128::ZERO; 2 * nb]; folded_kernel_rows(&[&fk], &[&e], &mut o); o }));
        show("S6c folded kernel rows, 2 claims (AB + C)", run(reps, || { let mut o = vec![F128::ZERO; 2 * nb]; folded_kernel_rows(&[&fk, &fk2], &[&e, &e2], &mut o); o }));
    }
    println!("standalone statistic A[t][j] (the NON-pinned cost, one claim):");
    show("stat_a_mfr, 4-block four-Russians, 1 thread", run(3.min(reps), || stat_a_mfr(88, &f, &e)));
    {
        let tt: Vec<F128> = (0..nb * 88).map(|_| rand_f128(&mut s)).collect();
        show("Flock fold_1b_rows_1way_mfr_16wide_k4 (vendored), same size", run(3.min(reps), || flock_core::pcs::ring_switch::fold_1b_rows_1way_mfr_16wide_k4(&f, &tt)));
    }
    println!("dense reference (what the statistics form replaces):");
    {
        let tab = SigmaTables::build(&g);
        let mut out = vec![F128::ZERO; nb * 88];
        show("dense sigma1 kernel, byte tables, 1 claim (open_sigma)", run(reps, || { sigma_all(&tab, &e, &mut out); out[5] }));
    }
    println!("later levels (generic dense fold stage, F and k both folded with mul-adds; 4 K (m-1) mul-adds):");
    for (lvl, m, k) in [(1usize, 32usize, 16384 + 250usize), (2, 32, 512 + 250), (3, 32, 16 + 250)] {
        let mu = 5; let mut f1: Vec<F128> = (0..m * k).map(|_| rand_f128(&mut s)).collect(); let mut k1: Vec<F128> = (0..m * k).map(|_| rand_f128(&mut s)).collect();
        let th: Vec<F128> = (0..mu).map(|_| rand_f128(&mut s)).collect();
        let r = run(reps, || {
            let (mut ff, mut kk) = (f1.clone(), k1.clone()); let mut cols = m; let mut acc = F128::ZERO;
            for r in 0..mu {
                let h = cols / 2; let (mut c0, mut c2) = (DotAcc::zero(), DotAcc::zero());
                for i in 0..k { for c in 0..h {
                    let (a0, a1, b0, b1) = (ff[i * m + c], ff[i * m + c + h], kk[i * m + c], kk[i * m + c + h]);
                    c0.mac(&a0, &b0); let (da, db) = (xor(a0, a1), xor(b0, b1)); c2.mac(&da, &db);
                    ff[i * m + c] = xor(a0, th[r] * da); kk[i * m + c] = xor(b0, th[r] * db);
                } }
                acc = xor(acc, xor(c0.finish(), c2.finish())); cols = h;
            }
            acc
        });
        f1[0] = f1[1]; k1[0] = k1[1];
        show(&format!("level {lvl}: {m} columns x {k} rows, 5 rounds ({} mul-adds counted)", 4 * k * (m - 1)), r);
    }
}
