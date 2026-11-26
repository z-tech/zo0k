//! Proof-size accountant at the full Design Q shape (INTERFACES 0.3), two independent counts against the author's 471,747 B estimate.
//! (1) synthetic: shape-only proofs serialised by `Proof::to_bytes`, queries from the real transcript code, mean over N seeds;
//! (2) analytic: exact expectations from `Params` (no sampling), with replacement (SPEC INV-6, what the verifier does) and with distinct
//!     draws (the author's convention), to isolate the effect of the draw convention.
//! Usage: qverify_size [seeds=200]
use bizook_pk::qverify_params::Params;
use bizook_pk::qverify_size::{AUTHOR_MODEL, expected_breakdown, synthetic_proof};

fn main() {
    let seeds: u64 = std::env::args().nth(1).and_then(|s| s.parse().ok()).unwrap_or(200);
    let p = Params::design_q();
    p.validate().unwrap();
    println!("params {} (S = {}, t = {:?}, K = {:?}, K2 = {}, n_aux = {}, pow bits {:?})", p.name, p.s(), p.levels.iter().map(|l| l.t).collect::<Vec<_>>(), p.levels.iter().map(|l| l.k()).collect::<Vec<_>>(), p.k2(), p.w2.n_aux, p.pow_bits);
    let mut acc: Vec<(&'static str, f64)> = Vec::new();
    let (mut tmin, mut tmax, mut tsum) = (usize::MAX, 0usize, 0f64);
    for sd in 0..seeds {
        let pr = synthetic_proof(&p, sd);
        let bytes = pr.to_bytes();
        assert_eq!(bytes.len(), pr.size());
        if sd == 0 { println!("seed 0: serialised length {} bytes (Proof::to_bytes)", bytes.len()); }
        let bd = pr.breakdown();
        if acc.is_empty() { acc = bd.iter().map(|&(n, _)| (n, 0.0)).collect(); }
        for (a, (_, v)) in acc.iter_mut().zip(&bd) { a.1 += *v as f64; }
        tmin = tmin.min(bytes.len()); tmax = tmax.max(bytes.len()); tsum += bytes.len() as f64;
    }
    let rep = expected_breakdown(&p, true);
    let dis = expected_breakdown(&p, false);
    println!("\n{:<30} {:>10} {:>12} {:>12} {:>12}   (bytes)", "category", "author", "analytic,dst", "analytic,rep", "synthetic");
    let (mut a_s, mut d_s, mut r_s, mut m_s) = (0.0, 0.0, 0.0, 0.0);
    for i in 0..AUTHOR_MODEL.len() {
        let (n, v) = AUTHOR_MODEL[i];
        assert_eq!(n, acc[i].0);
        let mean = acc[i].1 / seeds as f64;
        println!("{:<30} {:>10.0} {:>12.1} {:>12.1} {:>12.1}", n, v, dis[i].1, rep[i].1, mean);
        a_s += v; d_s += dis[i].1; r_s += rep[i].1; m_s += mean;
    }
    println!("{:<30} {:>10.0} {:>12.1} {:>12.1} {:>12.1}", "TOTAL", a_s, d_s, r_s, m_s);
    println!("\nsynthetic over {seeds} transcripts: min {tmin} mean {:.1} max {tmax}; bar 500000 -> {}; margin at the largest run {} B", tsum / seeds as f64, if tmax < 500_000 { "UNDER in every run" } else { "NOT under in every run" }, 500_000i64 - tmax as i64);
    println!("Flock fast reference proof 436559 bytes.");
}
