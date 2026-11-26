//! Lever 2 micro-benchmark: sigma1 + link + masked-C table kernel at T44 shape (2^18 blocks x 88 cells). Usage: open_sigma_bench [log_blocks] [reps]
use bizook_pk::open_sigma::*;
use flock_core::field::F128;
use std::time::Instant;
fn med(mut v: Vec<f64>) -> f64 { v.sort_by(f64::total_cmp); v[v.len() / 2] }
fn cpu() -> f64 { let mut ru: libc_ru = unsafe { std::mem::zeroed() }; unsafe { getrusage(0, &mut ru) }; ru.ru_utime.0 as f64 + ru.ru_utime.1 as f64 * 1e-6 }
#[repr(C)] struct libc_ru { ru_utime: (i64, i32, i32), ru_stime: (i64, i32, i32), rest: [i64; 14] }
unsafe extern "C" { fn getrusage(who: i32, ru: *mut libc_ru) -> i32; }
fn main() {
    let lb: usize = std::env::args().nth(1).map(|x| x.parse().unwrap()).unwrap_or(18);
    let reps: usize = std::env::args().nth(2).map(|x| x.parse().unwrap()).unwrap_or(7);
    let mut s = 3u64;
    let phi1: Vec<F128> = (0..128).map(|_| rand_f128(&mut s)).collect();
    let phi2: Vec<F128> = (0..128).map(|_| rand_f128(&mut s)).collect();
    let x: Vec<F128> = (0..P).map(|_| rand_f128(&mut s)).collect();
    let mut v: Vec<F128> = (0..P).map(|_| rand_f128(&mut s)).collect();
    for p in 82..P { v[p] = F128::ZERO; }
    let mu = rand_f128(&mut s);
    let t = Instant::now(); let gens = build_generators(&phi1, &phi2, &x, &v, mu); let t_gen = t.elapsed().as_secs_f64();
    let t = Instant::now(); let tab = SigmaTables::build(&gens); let t_tab = t.elapsed().as_secs_f64();
    let t = Instant::now(); let e = eq_table(&(0..lb).map(|_| rand_f128(&mut s)).collect::<Vec<_>>()); let t_eq = t.elapsed().as_secs_f64();
    let mut out = vec![F128::ZERO; e.len() * P];
    sigma_all(&tab, &e, &mut out);
    let (mut w, mut c) = (vec![], vec![]);
    for _ in 0..reps { let c0 = cpu(); let t = Instant::now(); sigma_all(&tab, &e, &mut out); w.push(t.elapsed().as_secs_f64()); c.push(cpu() - c0); std::hint::black_box(&out); }
    let tq = SigmaTablesQ::build(&gens);
    let mut out2 = vec![F128::ZERO; e.len() * P];
    sigma_all_q(&tq, &e, &mut out2);
    assert!(out == out2);
    let (mut w2, mut c2) = (vec![], vec![]);
    for _ in 0..reps { let c0 = cpu(); let t = Instant::now(); sigma_all_q(&tq, &e, &mut out2); w2.push(t.elapsed().as_secs_f64()); c2.push(cpu() - c0); std::hint::black_box(&out2); }
    println!("SIGMA_Q (6-bit chunks, 4-position groups, L1 tables) wall median {:.4} s (cpu {:.4}) = {:.3} ns/cell, min {:.4}", med(w2.clone()), med(c2), med(w2.clone()) * 1e9 / (e.len() * P) as f64, w2.iter().cloned().fold(1e9, f64::min));
    for dist in [1usize, 2, 4] {
        let (mut w3, mut c3) = (vec![], vec![]);
        let mut out3 = vec![F128::ZERO; e.len() * P];
        for _ in 0..reps { let c0 = cpu(); let t = Instant::now(); sigma_all_pf(&tab, &e, &mut out3, dist); w3.push(t.elapsed().as_secs_f64()); c3.push(cpu() - c0); std::hint::black_box(&out3); }
        assert!(out3 == out);
        println!("SIGMA_PF dist {dist}: wall median {:.4} s (cpu {:.4}) = {:.3} ns/cell, min {:.4}", med(w3.clone()), med(c3), med(w3.clone()) * 1e9 / (e.len() * P) as f64, w3.iter().cloned().fold(1e9, f64::min));
    }
    let cells = (e.len() * P) as f64;
    println!("SIGMA blocks 2^{lb} cells {} : generators {:.4} s, tables {:.4} s, eq table {:.4} s | kernel wall median {:.4} s (cpu {:.4}) = {:.3} ns/cell, min {:.4}", cells as u64, t_gen, t_tab, t_eq, med(w.clone()), med(c), med(w.clone()) * 1e9 / cells, w.iter().cloned().fold(1e9, f64::min));
}
