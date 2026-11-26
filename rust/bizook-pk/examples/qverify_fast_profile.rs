//! qverify_fast_profile: builds the full-size qopen proof once (stand-in front end, as qopen_e2e), then times the factored verifier
//! with a per-section breakdown (qverify_code::prof spans). Single thread. Usage: qverify_fast_profile [reps=50]
use bizook_pk::qopen_bridge::*;
use bizook_pk::qopen_code::{F, QRand};
use bizook_pk::qopen_params::OpenShape;
use bizook_pk::qopen_prover::{L0Input, QOpenProver};
use bizook_pk::qopen_standin::build_standin;
use bizook_pk::qverify_code::prof;
use bizook_pk::qverify_factored::{FactoredEngine, LinkSpec};
use bizook_pk::qverify_fbridge::link_spec_from_qopen;
use bizook_pk::qverify_fold::{verify_bytes_with_engine, verify_with_engine};
use std::time::Instant;

fn main() {
    let reps: usize = std::env::args().nth(1).and_then(|s| s.parse().ok()).unwrap_or(50);
    let sh = OpenShape::design_q();
    let p = shape_to_params(&sh, 163);
    let (si, _) = build_standin(&sh, 21, 2, true);
    let mut pr = QOpenProver::new(sh.clone(), QRand::from_seed([5; 32]), &si.aux_f2);
    let w1 = si.oracle.roots();
    let mut tr = front_prefix(&w1, &pr.w2_root());
    let pf = pr.prove(&mut tr, &L0Input { msg: &si.msg, oracle: &si.oracle, kernel: &si.kernel, aux_sigma2: &si.aux_sigma2 }, None);
    let qp = to_qverify_proof(&pf, &w1, &QRand::from_seed([6; 32]).vec(163));
    let sigma2 = statement_sigma2(&sh, &si.aux_sigma2);
    let spec: LinkSpec = link_spec_from_qopen(&sh, &si.kernel);
    let w2 = pf.w2_root;
    println!("proof {} B; uptime {}", qp.to_bytes().len(), String::from_utf8_lossy(&std::process::Command::new("uptime").output().unwrap().stdout).trim());
    let run = || { let mut e = FactoredEngine::new(spec.clone()); verify_with_engine(&p, si.claim0, &sigma2, &mut e, &qp, &mut front_prefix(&w1, &w2)) };
    let wire = qp.to_bytes();
    let pre = 32 * qp.w1_roots.len() + 16 * qp.front_cells.len() + 32 * qp.w2_roots.len();
    let runb = || { let mut e = FactoredEngine::new(spec.clone()); verify_bytes_with_engine(&p, si.claim0, &sigma2, &mut e, &qp.w1_roots, &qp.w2_roots, &wire[pre..], &mut front_prefix(&w1, &w2)) };
    for _ in 0..3 { assert!(run().is_ok()); assert!(runb().is_ok()); }
    let _ = prof::take();
    let mut tot = vec![];
    for _ in 0..reps { let t = Instant::now(); let r = run(); tot.push(t.elapsed().as_secs_f64()); assert!(r.is_ok()); }
    tot.sort_by(f64::total_cmp);
    println!("verify_factored (opening): median {:.3} ms, min {:.3} ms, max {:.3} ms over {reps} runs", tot[reps / 2] * 1e3, tot[0] * 1e3, tot[reps - 1] * 1e3);
    println!("{:<34} {:>10} {:>8}", "section (mean per verification)", "ms", "calls");
    let mut sum = 0.0;
    let mut rows = prof::take();
    rows.sort_by(|a, b| b.1.total_cmp(&a.1));
    for (n, t, c) in &rows { println!("{:<34} {:>10.3} {:>8.1}", n, t / reps as f64 * 1e3, *c as f64 / reps as f64); sum += t; }
    println!("{:<34} {:>10.3}   (sections overlap only where nested: factored spans sit inside engine spans)", "sum of listed", sum / reps as f64 * 1e3);
    let _ = prof::take();
    let mut tb = vec![];
    for _ in 0..reps { let t = Instant::now(); let r = runb(); tb.push(t.elapsed().as_secs_f64()); assert!(r.is_ok()); }
    tb.sort_by(f64::total_cmp);
    println!("verify while parsing the wire bytes (single pass): median {:.3} ms, min {:.3} ms, max {:.3} ms", tb[reps / 2] * 1e3, tb[0] * 1e3, tb[reps - 1] * 1e3);
    let _ = F::ONE;
}
