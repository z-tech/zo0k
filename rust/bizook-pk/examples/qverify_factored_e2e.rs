//! qverify_factored_e2e: the qopen full-size proof against the REAL verifier with the FACTORED kernel (INTERFACES 0.4 5.1), the same
//! tamperings as qopen_e2e, and (optionally, `dense`) the dense reference verifier for a cross-check. Single thread.
//! Usage: qverify_factored_e2e [dense] [reps=5]
use bizook_pk::qopen_bridge::*;
use bizook_pk::qopen_code::{F, QRand};
use bizook_pk::qopen_params::OpenShape;
use bizook_pk::qopen_prover::{L0Input, QOpenProver};
use bizook_pk::qopen_standin::build_standin;
use bizook_pk::qverify_factored::FactoredEngine;
use bizook_pk::qverify_fbridge::link_spec_from_qopen;
use bizook_pk::qverify_fold::{Statement, VerifyError, verify_bytes_with_engine, verify_with_challenger, verify_with_engine};
use bizook_pk::qverify_proof::Proof;
use std::sync::Arc;
use std::time::Instant;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let do_dense = args.iter().any(|a| a == "dense");
    let reps: usize = args.iter().filter_map(|a| a.parse().ok()).next().unwrap_or(5);
    let sh = OpenShape::design_q();
    let p = shape_to_params(&sh, 163);
    p.validate().unwrap();
    let (si, _) = build_standin(&sh, 21, 2, true);
    let mut pr = QOpenProver::new(sh.clone(), QRand::from_seed([5; 32]), &si.aux_f2);
    let w1 = si.oracle.roots();
    let mut tr = front_prefix(&w1, &pr.w2_root());
    let pf = pr.prove(&mut tr, &L0Input { msg: &si.msg, oracle: &si.oracle, kernel: &si.kernel, aux_sigma2: &si.aux_sigma2 }, None);
    let front = QRand::from_seed([6; 32]).vec(163);
    let qp = to_qverify_proof(&pf, &w1, &front);
    assert!(qp.shape_ok(&p));
    println!("proof: {} B", qp.to_bytes().len());
    let sigma2 = statement_sigma2(&sh, &si.aux_sigma2);
    let t = Instant::now();
    let spec = link_spec_from_qopen(&sh, &si.kernel);
    println!("link spec from the stand-in (points from eq tables, lam_k from the images, 2 x 128^3/3 mults): {:.3} s", t.elapsed().as_secs_f64());
    let w2 = pf.w2_root;
    let fverify = |mu: F, s2: &[F], pr: &Proof| {
        let mut e = FactoredEngine::new(spec.clone());
        let r = verify_with_engine(&p, mu, s2, &mut e, pr, &mut front_prefix(&w1, &w2));
        (r, e.stats)
    };
    if do_dense {
        let stmt = Statement { mu: si.claim0, kernel0: Arc::new(QopenKernel::new(sh.clone(), si.kernel.clone())), sigma2: sigma2.clone() };
        let t = Instant::now();
        let r = verify_with_challenger(&p, &stmt, &qp, &mut front_prefix(&w1, &w2));
        println!("DENSE reference verifier (honest): {:?} [{:.2} s]", r, t.elapsed().as_secs_f64());
        assert!(r.is_ok());
    }
    let (r, st) = fverify(si.claim0, &sigma2, &qp);
    println!("FACTORED verifier (honest): {:?}  terms: {} link + {} query, max live {}", r, st.link_terms, st.query_terms, st.max_terms);
    assert!(r.is_ok());
    let mut times = vec![];
    for _ in 0..reps {
        let t = Instant::now();
        let (r, _) = fverify(si.claim0, &sigma2, &qp);
        times.push(t.elapsed().as_secs_f64());
        assert!(r.is_ok());
    }
    times.sort_by(f64::total_cmp);
    println!("FACTORED verifier time, honest full-size proof, {reps} runs: min {:.4} s, median {:.4} s, max {:.4} s", times[0], times[times.len() / 2], times[times.len() - 1]);
    // time split: the kernel work alone is measured by running only up to the terminal; here just report the share of non-kernel work by a run on a proof rejected at the first PoW
    {
        let mut bad = qp.clone();
        bad.nonces[0] = bad.nonces[0].wrapping_add(1);
        let t = Instant::now();
        let _ = fverify(si.claim0, &sigma2, &bad);
        println!("(reference point: a proof rejected at the first proof-of-work check, i.e. level-0 fold + kernel build only: {:.4} s)", t.elapsed().as_secs_f64());
    }
    type Mut = Box<dyn Fn(&mut Proof)>;
    let cases: Vec<(&str, Mut)> = vec![
        ("fold message c2 of level 0 round 3", Box::new(|x| x.folds[0][2][1] = x.folds[0][2][1] + F::ONE)),
        ("fold message c0 of level 2 round 1", Box::new(|x| x.folds[2][0][0] = x.folds[2][0][0] + F::ONE)),
        ("root of O_1", Box::new(|x| x.next_roots[0][0][0] ^= 1)),
        ("level-0 opened cell", Box::new(|x| x.open[0].cells[100] = x.open[0].cells[100] + F::ONE)),
        ("level-0 salt", Box::new(|x| x.open[0].salts[3][0] ^= 1)),
        ("level-0 sibling hash", Box::new(|x| x.open[0].siblings[10][5] ^= 1)),
        ("level-1 opened cell", Box::new(|x| x.open[1].cells[7] = x.open[1].cells[7] + F::ONE)),
        ("level-3 opened cell", Box::new(|x| x.open[3].cells[2] = x.open[3].cells[2] + F::ONE)),
        ("u_a", Box::new(|x| x.u_a[17] = x.u_a[17] + F::ONE)),
        ("u2", Box::new(|x| x.u2[200] = x.u2[200] + F::ONE)),
        ("mu'", Box::new(|x| x.mu_prime = x.mu_prime + F::ONE)),
        ("G_a cell", Box::new(|x| x.ga_open.cells[1] = x.ga_open.cells[1] + F::ONE)),
        ("W2 cell", Box::new(|x| x.w2_open.cells[1] = x.w2_open.cells[1] + F::ONE)),
        ("G2 root", Box::new(|x| x.g2_roots[0][3] ^= 1)),
        ("proof-of-work nonce 0 (+1)", Box::new(|x| x.nonces[0] = x.nonces[0].wrapping_add(1))),
        ("proof-of-work nonce 3 (+1)", Box::new(|x| x.nonces[3] = x.nonces[3].wrapping_add(1))),
        ("level-0 root (forest root 1)", Box::new(|x| x.w1_roots[1][0] ^= 1)),
    ];
    let mut all = true;
    for (name, f) in &cases {
        let mut bad = qp.clone();
        f(&mut bad);
        let (r, _) = fverify(si.claim0, &sigma2, &bad);
        println!("tamper {:<36} -> {:?}", name, r.as_ref().err());
        all &= r.is_err();
    }
    let (r, _) = fverify(si.claim0 + F::ONE, &sigma2, &qp);
    println!("wrong initial claim mu                       -> {:?}", r.as_ref().err());
    all &= r == Err(VerifyError::TerminalKernel);
    let mut s2 = sigma2.clone();
    s2[sh.w2.kappa] += F::ONE;
    let (r, _) = fverify(si.claim0, &s2, &qp);
    println!("wrong sigma2 on an aux cell                  -> {:?}", r.as_ref().err());
    all &= r == Err(VerifyError::TerminalKernel);
    // wrong link kernel data: a different coefficient, a different point coordinate, a different carried coefficient
    for (name, edit) in [("lam_k of claim C (k = 9)", 0usize), ("point coordinate (lane bit 1) of claim AB", 1), ("carried sigma1 cell", 2)] {
        let mut sp = spec.clone();
        match edit { 0 => sp.claims[1].lam[9] += F::ONE, 1 => sp.claims[0].x[1] += F::ONE, _ => sp.carried[5] += F::ONE }
        let mut e = FactoredEngine::new(sp);
        let r = verify_with_engine(&p, si.claim0, &sigma2, &mut e, &qp, &mut front_prefix(&w1, &w2));
        println!("wrong kernel data: {:<26} -> {:?}", name, r.as_ref().err());
        all &= r == Err(VerifyError::TerminalKernel);
    }
    // verify while parsing the wire bytes: honest accepted; truncation, trailing byte and 200 single-bit flips rejected
    {
        let wire = qp.to_bytes();
        let pre = 32 * qp.w1_roots.len() + 16 * qp.front_cells.len() + 32 * qp.w2_roots.len();
        let bv = |b: &[u8]| { let mut e = FactoredEngine::new(spec.clone()); verify_bytes_with_engine(&p, si.claim0, &sigma2, &mut e, &w1, &[w2], b, &mut front_prefix(&w1, &w2)) };
        let r = bv(&wire[pre..]);
        println!("bytes path (verify while parsing), honest: {:?}", r);
        all &= r.is_ok();
        let r = bv(&wire[pre..wire.len() - 1]);
        println!("bytes path, last byte removed -> {:?}", r.as_ref().err());
        all &= r.is_err();
        let mut longer = wire[pre..].to_vec(); longer.push(0);
        let r = bv(&longer);
        println!("bytes path, one byte appended -> {:?}", r.as_ref().err());
        all &= r.is_err();
        let mut s = 12345u64; let mut rej = 0;
        for _ in 0..200 {
            s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            let mut b = wire[pre..].to_vec(); let off = (s >> 20) as usize % b.len(); b[off] ^= 1 << ((s >> 8) % 8);
            if bv(&b).is_err() { rej += 1; }
        }
        println!("bytes path, 200 random single-bit flips: {rej} rejected");
        all &= rej == 200;
    }
    println!("ALL TAMPERINGS REJECTED: {all}");
    assert!(all);
}
