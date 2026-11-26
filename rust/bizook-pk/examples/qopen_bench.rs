//! qopen_bench: timing of the Design Q OPENING prover (qopen_*), full size, stand-in front-end inputs.
//! Usage: qopen_bench [reps=5] [claims=2]      (run with RAYON_NUM_THREADS=1 and the FLOCK_NO_* variables of DESIGN_Q/raw/env1t.sh)
//! Timed: `QOpenProver::new` (W2) + `prove` (stage 0 from statistics, levels 1..3 commitments, query answers with multiproofs, blinded
//! terminal, 4 grinds of 16 bits). NOT timed: the stand-in level-0 message, its oracle (the commitment), the statistics (front end).
use bizook_pk::qopen_code::*;
use bizook_pk::qopen_params::OpenShape;
use bizook_pk::qopen_prover::*;
use bizook_pk::qopen_standin::build_standin;
use flock_core::challenger::{Challenger, FsChallenger};
use flock_core::hash::HashKind;
use std::collections::BTreeMap;
use std::time::Instant;

#[repr(C)] struct Ru { ut: (i64, i32, i32), st: (i64, i32, i32), rest: [i64; 14] }
unsafe extern "C" { fn getrusage(who: i32, ru: *mut Ru) -> i32; }
fn cpu() -> f64 { let mut r: Ru = unsafe { std::mem::zeroed() }; unsafe { getrusage(0, &mut r) }; r.ut.0 as f64 + r.ut.1 as f64 * 1e-6 + r.st.0 as f64 + r.st.1 as f64 * 1e-6 }
fn med(mut v: Vec<f64>) -> f64 { v.sort_by(f64::total_cmp); v[v.len() / 2] }

fn main() {
    let reps: usize = std::env::args().nth(1).map(|x| x.parse().unwrap()).unwrap_or(5);
    let claims: usize = std::env::args().nth(2).map(|x| x.parse().unwrap()).unwrap_or(2);
    let shape = OpenShape::design_q();
    shape.validate().unwrap();
    println!("qopen_bench: {} | threads {} | reps {} | claims {}", shape.name, rayon::current_num_threads(), reps, claims);
    let t = Instant::now();
    let (si, stat) = build_standin(&shape, 1, claims, true);
    println!("standalone lane-bank statistic pass (four-Russians, per claim; NOT in the opening: the front end must capture S^AB, S^C): {:?} s", stat);
    println!("stand-in built (untimed: message {} MB, level-0 oracle + forest {} roots, statistics): {:.2} s", si.msg.len() * 16 / 1_000_000, si.oracle.roots().len(), t.elapsed().as_secs_f64());
    let inp = L0Input { msg: &si.msg, oracle: &si.oracle, kernel: &si.kernel, aux_sigma2: &si.aux_sigma2 };
    let mut totals = vec![];
    let mut cpus = vec![];
    let mut phases: BTreeMap<String, Vec<f64>> = BTreeMap::new();
    let mut order: Vec<String> = vec![];
    let mut last: Option<QOpenProof> = None;
    for rep in 0..=reps {
        let c0 = cpu();
        let t = Instant::now();
        let mut p = QOpenProver::new(shape.clone(), QRand::from_seed([rep as u8 + 100; 32]), &si.aux_f2);
        let mut tr = FsChallenger::with_hash(b"qopen-bench-v0", HashKind::Blake3);
        tr.observe_bytes(&p.w2_root());
        let pf = p.prove(&mut tr, &inp, None);
        let wall = t.elapsed().as_secs_f64();
        let cp = cpu() - c0;
        std::hint::black_box(&pf);
        let sum: f64 = p.timings.iter().map(|x| x.1).sum();
        println!("  rep {rep}{}: total {:.4} s (cpu {:.4}; phases sum {:.4}) proof {} B", if rep == 0 { " (warm-up)" } else { "" }, wall, cp, sum, pf.bytes());
        if rep > 0 {
            totals.push(wall);
            cpus.push(cp);
            for (n, s) in &p.timings { if !order.contains(n) { order.push(n.clone()); } phases.entry(n.clone()).or_default().push(*s); }
        }
        last = Some(pf);
    }
    println!("\nMEDIAN over {reps} runs (single thread):");
    for n in &order { println!("  {:<78} {:.4} s", n, med(phases[n].clone())); }
    let sum_med: f64 = order.iter().map(|n| med(phases[n].clone())).sum();
    println!("  {:<78} {:.4} s", "sum of the phase medians", sum_med);
    println!("TOTAL opening (W2 + prove): median {:.4} s | min {:.4} s | max {:.4} s | cpu median {:.4} s", med(totals.clone()), totals.iter().cloned().fold(1e9, f64::min), totals.iter().cloned().fold(0.0, f64::max), med(cpus));
    let pf = last.unwrap();
    println!("\nPROOF (opening part), bytes:");
    for (n, b) in pf.breakdown() { println!("  {:<90} {}", n, b); }
    println!("  TOTAL opening part {} B (level 0's forest has 2 roots, the byte model counts 1; front-end messages 1,248 B and W1 roots are not included)", pf.bytes());
    println!("INTERFACES.md 0.3 estimate for the WHOLE proof (incl. 162 front cells, 2 W1 roots, z_sq): 471,747 B");
}
