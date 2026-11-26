//! qopen_e2e: the opening prover (qopen_*) against the REAL verifier (qverify_*) at full Design Q size, with tampering at many components.
//! Stand-in front end (see CALLING.md). Usage: qopen_e2e   (single thread; ~1 minute; ~3 GB)
use bizook_pk::qopen_bridge::*;
use bizook_pk::qopen_code::{F, QRand};
use bizook_pk::qopen_params::OpenShape;
use bizook_pk::qopen_prover::{L0Input, QOpenProver};
use bizook_pk::qopen_standin::build_standin;
use bizook_pk::qverify_fold::{Statement, verify_with_challenger};
use bizook_pk::qverify_params::Params;
use bizook_pk::qverify_proof::Proof;
use std::sync::Arc;
use std::time::Instant;

fn main() {
    let sh = OpenShape::design_q();
    let p = shape_to_params(&sh, 163);
    p.validate().unwrap();
    let t = Instant::now();
    let (si, _) = build_standin(&sh, 21, 2, true);
    println!("stand-in front end built: {:.1} s", t.elapsed().as_secs_f64());
    let mut pr = QOpenProver::new(sh.clone(), QRand::from_seed([5; 32]), &si.aux_f2);
    let w1 = si.oracle.roots();
    let mut tr = front_prefix(&w1, &pr.w2_root());
    let t = Instant::now();
    let pf = pr.prove(&mut tr, &L0Input { msg: &si.msg, oracle: &si.oracle, kernel: &si.kernel, aux_sigma2: &si.aux_sigma2 }, None);
    println!("prover: {:.3} s", t.elapsed().as_secs_f64());
    let mut rng = QRand::from_seed([6; 32]);
    let front = rng.vec(163);
    let qp = to_qverify_proof(&pf, &w1, &front);
    assert!(qp.shape_ok(&p), "shape");
    let bytes = qp.to_bytes();
    println!("qverify wire size {} B (to_bytes), qverify size() {} B; breakdown:", bytes.len(), qp.size());
    for (n, b) in qp.breakdown() { println!("   {:<32} {}", n, b); }
    let stmt = Statement { mu: si.claim0, kernel0: Arc::new(QopenKernel::new(sh.clone(), si.kernel.clone())), sigma2: statement_sigma2(&sh, &si.aux_sigma2) };
    let w2 = pf.w2_root;
    let run = |st: &Statement, pr: &Proof| verify_with_challenger(&p, st, pr, &mut front_prefix(&w1, &w2));
    let t = Instant::now();
    let r = run(&stmt, &qp);
    println!("REAL VERIFIER on the honest full-size proof: {:?} [{:.1} s]", r, t.elapsed().as_secs_f64());
    assert!(r.is_ok());
    let _ = Params::design_q;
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
        let t = Instant::now();
        let r = run(&stmt, &bad);
        println!("tamper {:<36} -> {:?} [{:.1} s]", name, r.as_ref().err(), t.elapsed().as_secs_f64());
        all &= r.is_err();
    }
    {
        let mut st = stmt.clone();
        st.mu = st.mu + F::ONE;
        let r = run(&st, &qp);
        println!("wrong initial claim mu                       -> {:?}", r.as_ref().err());
        all &= r.is_err();
        let mut st = stmt.clone();
        st.sigma2[sh.w2.kappa] = st.sigma2[sh.w2.kappa] + F::ONE;
        let r = run(&st, &qp);
        println!("wrong sigma2 on an aux cell                  -> {:?}", r.as_ref().err());
        all &= r.is_err();
    }
    println!("ALL TAMPERINGS REJECTED: {all}");
    assert!(all);
}
