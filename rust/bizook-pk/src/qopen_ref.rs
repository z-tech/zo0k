//! qopen_ref: a DENSE reference verifier for the opening (SPEC v3.4 section 7.2), used only to test the prover at reduced sizes.
//! It recomputes the kernel densely from the claims' generators (naive F2-linear maps), folds it column by column, evaluates the
//! novel basis point by point, replays the transcript and checks every Merkle opening. It is NOT the production verifier (that is the
//! `qverify_*` worker's job; this one is linear in the dense kernel and only fit for reduced shapes). UNPROVED prototype.
use crate::open_stat::{dot, fold_weight};
use crate::qopen_code::*;
use crate::qopen_fold::{L0Kernel, l0_sigma_entry, lay_dp, mask_coeffs};
use crate::qopen_merkle::{opened_row, verify_opening};
use crate::qopen_params::OpenShape;
use crate::qopen_prover::{QOpenProof, draw_indices, sorted_unique};
use flock_core::challenger::Challenger;
use flock_core::merkle::Hash;

fn fold_cols(k: &[F], rows: usize, m: usize, th: F) -> Vec<F> {
    let h = m / 2;
    let mut out = vec![F::ZERO; rows * h];
    for r in 0..rows { for i in 0..h {
        let (a, b) = (k[r * m + i], k[r * m + i + h]);
        out[r * h + i] = a + th * (a + b);
    } }
    out
}

/// Dense level-0 kernel `K0 x m0`: body rows from the generators, zero on pads, carried rows as given.
pub fn dense_level0_kernel(shape: &OpenShape, kernel: &L0Kernel) -> Vec<F> {
    let l0 = &shape.levels[0];
    let m0 = l0.m();
    let mut k = vec![F::ZERO; l0.k() * m0];
    for r in 0..l0.b { for c in 0..m0 { k[r * m0 + c] = l0_sigma_entry(kernel, &shape.geom, m0, r, c); } }
    let ca = l0.carried_at();
    k[ca * m0..(ca + l0.c) * m0].copy_from_slice(&kernel.carried);
    k
}

pub fn verify_ref<C: Challenger>(tr: &mut C, shape: &OpenShape, roots0: &[Hash], kernel: &L0Kernel, claim0: F, aux_sigma2: &[F], pf: &QOpenProof) -> Result<(), String> {
    let s_n = shape.s();
    macro_rules! ensure { ($c:expr, $($m:tt)*) => { if !($c) { return Err(format!($($m)*)); } } }
    ensure!(pf.fold_msgs.len() == s_n && pf.o_roots.len() == s_n - 1 && pf.nonces.len() == s_n && pf.openings.len() == s_n, "proof shape");
    let mut sigma2 = vec![F::ZERO; shape.k2()];
    for i in 0..shape.w2.n_aux { sigma2[shape.w2.kappa + i] = aux_sigma2[i]; }
    let mut run = claim0;
    let mut k = dense_level0_kernel(shape, kernel);
    let mut theta: Vec<F> = Vec::new();
    for s in 0..s_n {
        let ls = &shape.levels[s];
        ensure!(pf.fold_msgs[s].len() == ls.mu, "fold message count");
        let mut m = ls.m();
        theta = Vec::new();
        for j in 0..ls.mu {
            let (c0, c2) = pf.fold_msgs[s][j];
            tr.observe_f128_slice(&[c0, c2]);
            let th = tr.sample_f128();
            let c1 = run + c2;
            run = c0 + c1 * th + c2 * th * th;
            k = fold_cols(&k, ls.k(), m, th);
            m /= 2;
            theta.push(th);
        }
        // sigma2 update (SPEC section 5)
        let prod = theta.iter().fold(F::ONE, |a, &b| a * b);
        for x in sigma2.iter_mut() { *x = *x * prod; }
        let off = shape.mask_offset(s);
        for (i, c) in mask_coeffs(ls.mu, &theta).iter().enumerate() { sigma2[off + i] = sigma2[off + i] + *c; }
        let kp = k.clone(); // k' = column 0 (m = 1 now)
        let w: Vec<F> = (0..ls.m()).map(|c| fold_weight(ls.mu, c, &theta)).collect();
        let roots_s: Vec<Hash> = if s == 0 { roots0.to_vec() } else { vec![pf.o_roots[s - 1]] };
        if s < s_n - 1 {
            tr.observe_bytes(&pf.o_roots[s]);
            ensure!(tr.verify_pow(pf.nonces[s], shape.pow_bits[s]), "proof of work {s}");
            let idx = draw_indices(tr, ls.n(), ls.t);
            let zeta: Vec<F> = tr.sample_f128_vec(ls.t);
            let op = &pf.openings[s];
            ensure!(op.pos == sorted_unique(&idx), "opened positions of Q_{s}");
            ensure!(verify_opening(&roots_s, &ls.domain, ls.m(), op), "Merkle opening of O_{s}");
            let ctx = BasisCtx::new(ls.domain.dim);
            let mut kvec = kp.clone();
            for (&p, &z) in idx.iter().zip(&zeta) {
                let row = opened_row(op, ls.m(), p).unwrap();
                run = run + z * dot(&w, row);
                let b = ctx.bas(ls.k(), ls.domain.point(p));
                for i in 0..ls.k() { kvec[i] = kvec[i] + z * b[i]; }
            }
            let nx = &shape.levels[s + 1];
            k = lay_dp(&kvec, ls, nx, None);
        } else {
            // terminal
            tr.observe_bytes(&pf.ga_root);
            tr.observe_bytes(&pf.g2_root);
            tr.observe_f128(pf.mu_prime);
            let gamma = tr.sample_f128();
            tr.observe_f128_slice(&pf.u_a);
            tr.observe_f128_slice(&pf.u2);
            ensure!(tr.verify_pow(pf.nonces[s], shape.pow_bits[s]), "proof of work {s}");
            let idx = draw_indices(tr, ls.n(), ls.t);
            let idx2 = draw_indices(tr, shape.w2.domain.n(), shape.w2.t);
            ensure!(pf.u_a.len() == ls.k() && pf.u2.len() == shape.k2(), "terminal lengths");
            let (sel, sel2) = (sorted_unique(&idx), sorted_unique(&idx2));
            ensure!(pf.openings[s].pos == sel && pf.ga_open.pos == sel && pf.g2_open.pos == sel2 && pf.w2_open.pos == sel2, "terminal opened positions");
            ensure!(verify_opening(&roots_s, &ls.domain, ls.m(), &pf.openings[s]), "Merkle opening of O_{{S-1}}");
            ensure!(verify_opening(&[pf.ga_root], &ls.domain, 1, &pf.ga_open), "Merkle opening of G_a");
            ensure!(verify_opening(&[pf.g2_root], &shape.w2.domain, 1, &pf.g2_open), "Merkle opening of G2");
            ensure!(verify_opening(&[pf.w2_root], &shape.w2.domain, 1, &pf.w2_open), "Merkle opening of W2");
            ensure!(dot(&pf.u_a, &kp) + dot(&pf.u2, &sigma2) == pf.mu_prime + gamma * run, "final decision <u_a,k'> + <u2,sigma2> = mu' + gamma run");
            let ctx = BasisCtx::new(ls.domain.dim);
            for &p in &idx {
                let zq = dot(&w, opened_row(&pf.openings[s], ls.m(), p).unwrap());
                ensure!(dot(&pf.u_a, &ctx.bas(ls.k(), ls.domain.point(p))) == opened_row(&pf.ga_open, 1, p).unwrap()[0] + gamma * zq, "G_a query equation at {p}");
            }
            let ctx2 = BasisCtx::new(shape.w2.domain.dim);
            for &x in &idx2 {
                ensure!(dot(&pf.u2, &ctx2.bas(shape.k2(), shape.w2.domain.point(x))) == opened_row(&pf.g2_open, 1, x).unwrap()[0] + gamma * opened_row(&pf.w2_open, 1, x).unwrap()[0], "G2/W2 query equation at {x}");
            }
        }
        // O_s openings for s < S-1 were checked above; nothing else to do
        let _ = &theta;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::qopen_fold::{L0Claim, l0_stats_naive};
    use crate::qopen_merkle::Oracle;
    use crate::qopen_params::OpenShape;
    use crate::qopen_prover::{L0Input, QOpenProver};
    use flock_core::challenger::FsChallenger;
    use flock_core::hash::HashKind;

    pub struct Toy {
        pub shape: OpenShape,
        pub msg: Vec<F>,
        pub oracle: Oracle,
        pub kernel: L0Kernel,
        pub aux_f2: Vec<F>,
        pub aux_sigma2: Vec<F>,
        pub claim0: F,
    }

    pub fn toy(shape: OpenShape, seed: u8) -> Toy {
        let mut r = QRand::from_seed([seed; 32]);
        let l0 = &shape.levels[0];
        let m0 = l0.m();
        let g = shape.geom;
        let msg = r.vec(l0.k() * m0);
        let claims: Vec<L0Claim> = (0..2).map(|_| {
            let mut cl = L0Claim { lam: r.vec(128), eq_lane: r.vec(m0), eq_chi: r.vec(g.hrows), eq_i: r.vec(g.nblk()), eq_k: r.vec(g.nsub), s: vec![] };
            cl.s = l0_stats_naive(&g, m0, &msg, &cl);
            cl
        }).collect();
        let kernel = L0Kernel { claims, carried: r.vec(l0.c * m0) };
        let enc = encode_sixteenths(&msg, m0, l0.domain.dim, 6);
        let mut salts = vec![0u8; l0.n() * 16];
        r.fill(&mut salts);
        let oracle = Oracle::commit(enc, l0.domain.clone(), salts);
        let aux_f2 = r.vec(shape.w2.n_aux);
        let aux_sigma2 = r.vec(shape.w2.n_aux);
        let claim0 = dot(&msg, &dense_level0_kernel(&shape, &kernel)) + dot(&aux_f2, &aux_sigma2);
        Toy { shape, msg, oracle, kernel, aux_f2, aux_sigma2, claim0 }
    }

    pub fn fresh(w2_root: &Hash) -> FsChallenger {
        let mut c = FsChallenger::with_hash(b"qopen-test-v0", HashKind::Blake3);
        c.observe_bytes(b"front end placeholder");
        c.observe_bytes(w2_root);
        c
    }

    fn run_prover(t: &Toy, seed: u8, check: bool) -> QOpenProof {
        let mut p = QOpenProver::new(t.shape.clone(), QRand::from_seed([seed; 32]), &t.aux_f2);
        let mut tr = fresh(&p.w2_root());
        let inp = L0Input { msg: &t.msg, oracle: &t.oracle, kernel: &t.kernel, aux_sigma2: &t.aux_sigma2 };
        p.prove(&mut tr, &inp, if check { Some(t.claim0) } else { None })
    }

    fn check(t: &Toy, pf: &QOpenProof) -> Result<(), String> {
        let mut tr = fresh(&pf.w2_root);
        verify_ref(&mut tr, &t.shape, &t.oracle.roots(), &t.kernel, t.claim0, &t.aux_sigma2, pf)
    }

    #[test]
    fn honest_openings_verify_at_reduced_sizes() {
        for (shape, seeds) in [(OpenShape::reduced_a(), 24u8), (OpenShape::reduced_b(), 16u8), (OpenShape::reduced_c(), 24u8)] {
            for seed in 0..seeds {
                let t = toy(shape.clone(), 10 + seed);
                let pf = run_prover(&t, 50 + seed, true); // self check on (panics on any internal mismatch)
                check(&t, &pf).unwrap_or_else(|e| panic!("{} seed {seed}: {e}", t.shape.name));
                // determinism: the same coins give the same proof with the self check off
                let pf2 = run_prover(&t, 50 + seed, false);
                assert_eq!(pf.fold_msgs, pf2.fold_msgs);
                assert_eq!(pf.u_a, pf2.u_a);
                assert_eq!(pf.nonces, pf2.nonces);
                assert!(pf.bytes() > 0);
            }
        }
    }

    #[test]
    fn tampered_proofs_and_wrong_claims_are_rejected() {
        let t = toy(OpenShape::reduced_a(), 21);
        let pf = run_prover(&t, 70, false);
        check(&t, &pf).unwrap();
        // wrong claim
        {
            let mut tr = fresh(&pf.w2_root);
            assert!(verify_ref(&mut tr, &t.shape, &t.oracle.roots(), &t.kernel, t.claim0 + F::ONE, &t.aux_sigma2, &pf).is_err());
        }
        // a different kernel generator (the verifier's kernel differs from the prover's)
        {
            let mut k2 = t.kernel.clone();
            k2.claims[1].lam[5] = k2.claims[1].lam[5] + F::ONE;
            let mut tr = fresh(&pf.w2_root);
            assert!(verify_ref(&mut tr, &t.shape, &t.oracle.roots(), &k2, t.claim0, &t.aux_sigma2, &pf).is_err());
        }
        // wrong aux sigma2
        {
            let mut a = t.aux_sigma2.clone(); a[0] = a[0] + F::ONE;
            let mut tr = fresh(&pf.w2_root);
            assert!(verify_ref(&mut tr, &t.shape, &t.oracle.roots(), &t.kernel, t.claim0, &a, &pf).is_err());
        }
        let mut mutators: Vec<(&str, Box<dyn Fn(&mut QOpenProof)>)> = vec![];
        mutators.push(("fold message c0 of stage 0", Box::new(|p| p.fold_msgs[0][0].0 = p.fold_msgs[0][0].0 + F::ONE)));
        mutators.push(("fold message c2 of the last stage", Box::new(|p| { let s = p.fold_msgs.len() - 1; let l = p.fold_msgs[s].len() - 1; p.fold_msgs[s][l].1 = p.fold_msgs[s][l].1 + F::ONE })));
        mutators.push(("u_a", Box::new(|p| p.u_a[0] = p.u_a[0] + F::ONE)));
        mutators.push(("u2", Box::new(|p| { let i = p.u2.len() - 1; p.u2[i] = p.u2[i] + F::ONE })));
        mutators.push(("mu'", Box::new(|p| p.mu_prime = p.mu_prime + F::ONE)));
        mutators.push(("root of O_1", Box::new(|p| p.o_roots[0][0] ^= 1)));
        mutators.push(("level-0 opened cell", Box::new(|p| p.openings[0].rows[3] = p.openings[0].rows[3] + F::ONE)));
        mutators.push(("level-1 opened cell", Box::new(|p| p.openings[1].rows[0] = p.openings[1].rows[0] + F::ONE)));
        mutators.push(("level-0 salt", Box::new(|p| p.openings[0].salts[0][0] ^= 1)));
        mutators.push(("G_a cell", Box::new(|p| p.ga_open.rows[0] = p.ga_open.rows[0] + F::ONE)));
        mutators.push(("W2 cell", Box::new(|p| p.w2_open.rows[0] = p.w2_open.rows[0] + F::ONE)));
        mutators.push(("G2 sibling", Box::new(|p| { if let Some(pr) = p.g2_open.proofs.iter_mut().find(|x| !x.is_empty()) { pr[0][0] ^= 1; } else { p.g2_open.rows[0] = p.g2_open.rows[0] + F::ONE; } })));
        for (name, f) in &mutators {
            let mut bad = pf.clone();
            f(&mut bad);
            assert!(check(&t, &bad).is_err(), "tampering with {name} was not rejected");
        }
        // proof of work: some nonce change must be rejected (a change can satisfy the work by chance, 2^-6)
        let mut rejected = false;
        for d in 1..64u64 { let mut bad = pf.clone(); bad.nonces[1] = bad.nonces[1].wrapping_add(d); if check(&t, &bad).is_err() { rejected = true; break; } }
        assert!(rejected);
    }

    /// Queries drawn with replacement (INV-6): more queries than positions force repeated rows at the later levels and in W2/G2/G_a;
    /// the multiset enters the kernel update with its multiplicities, the proof opens each distinct row once.
    #[test]
    fn repeated_queries_are_handled() {
        let mut shape = OpenShape::reduced_a();
        shape.levels[3].t = 40; // n_3 = 32
        shape.levels[2].t = 70; // n_2 = 64
        shape.w2.t = 150; // n_W2 = 64
        shape.validate().unwrap();
        for seed in 0..6u8 {
            let t = toy(shape.clone(), 90 + seed);
            let pf = run_prover(&t, 120 + seed, true);
            check(&t, &pf).unwrap_or_else(|e| panic!("seed {seed}: {e}"));
            assert!(pf.openings[3].pos.len() < 40 && pf.w2_open.pos.len() < 150, "expected repeated query positions");
        }
    }

    #[test]
    fn proof_size_breakdown_is_reported() {
        let t = toy(OpenShape::reduced_b(), 31);
        let pf = run_prover(&t, 3, false);
        let bd = pf.breakdown();
        assert!(bd.iter().all(|r| r.1 > 0), "{bd:?}");
    }
}
