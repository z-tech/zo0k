//! qverify: a tiny REFERENCE PROVER for the back end checked by `qverify_fold.rs`, at reduced sizes (same code paths, small
//! parameters), plus the tests (honest accept; tampered leaf, Merkle path, proof-of-work nonce, fold, terminal each reject).
//!
//! It is NOT the opening prover (that is `qopen_*.rs`, written by someone else) and it is a slow dense implementation: columns are
//! encoded position by position from the novel basis, the sumcheck rounds are evaluated by brute force. Its job is to give the
//! verifier something to check. UNPROVED prototype; randomness is a seeded LCG (tests only, not cryptographic).
use crate::qverify_code::{BasisCtx, Domain, F, dot, encode_columns};
use crate::qverify_fold::*;
use std::sync::Arc;
use crate::qverify_merkle::{Forest, leaf_of_cells};
use crate::qverify_params::Params;
use crate::qverify_proof::{Opening, Proof};
use crate::qverify_transcript::{draw_queries, draw_zetas, new_challenger};
use flock_core::challenger::Challenger;
use flock_core::merkle::Hash;

pub struct Rng(pub u64);
impl Rng {
    pub fn u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        self.0
    }
    pub fn f(&mut self) -> F {
        F { lo: self.u64(), hi: self.u64() }
    }
    pub fn salt(&mut self) -> [u8; 16] {
        let mut s = [0u8; 16];
        s[..8].copy_from_slice(&self.u64().to_le_bytes());
        s[8..].copy_from_slice(&self.u64().to_le_bytes());
        s
    }
    pub fn vec(&mut self, n: usize) -> Vec<F> {
        (0..n).map(|_| self.f()).collect()
    }
}

#[derive(Clone, Debug)]
pub struct Witness {
    pub cols0: Vec<Vec<F>>,
    pub f2: Vec<F>,
}

#[derive(Clone)]
pub struct Instance {
    pub stmt: Statement,
    pub wit: Witness,
}

/// A random satisfying instance of the back end's claim `mu = <sigma1, W1> + <sigma2, f2>`: sigma1 is a `LinkKernel` (F2-linear, not a
/// K-tensor, zero on pads), sigma2 is zero on pads and masks (INV-1) and random on the aux cells. The prover rows on pads are random.
pub fn make_instance(p: &Params, seed: u64) -> Instance {
    let mut r = Rng(seed ^ 0x5151_5151);
    let l0 = &p.levels[0];
    let cols0: Vec<Vec<F>> = (0..l0.m()).map(|_| r.vec(l0.k())).collect();
    let f2 = r.vec(p.k2());
    let lam: Vec<(usize, F)> = [0usize, 1, 5, 64, 127].iter().map(|&k| (k, r.f())).collect();
    let kernel = LinkKernel { lam, x_lane: r.vec(l0.mu), e: r.vec(l0.b), coins: (0..l0.m()).map(|_| r.vec(l0.c)).collect() };
    let mut sigma2 = r.vec(p.k2());
    for i in 0..p.w2.kappa {
        sigma2[i] = F::ZERO;
    }
    for i in p.mask_offset(0)..p.k2() {
        sigma2[i] = F::ZERO;
    }
    let dense = kernel.dense(p);
    let mut mu = dot(&sigma2, &f2);
    for c in 0..l0.m() {
        mu += dot(&dense[c], &cols0[c]);
    }
    Instance { stmt: Statement { mu, kernel0: Arc::new(kernel), sigma2 }, wit: Witness { cols0, f2 } }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Cheat {
    None,
    /// the level-(stage+1) oracle commits to a fold that is wrong in one coefficient
    BadFold { stage: usize },
    /// G_a is not the encoding of the g_a the prover used for u_a
    BadGa,
    /// G2 is not the encoding of g2
    BadG2,
    /// W2 was committed to something other than the f2 the sumcheck used
    BadW2,
}

struct Oracle {
    rows: Vec<F>,
    salts: Vec<[u8; 16]>,
    forest: Forest,
    cpr: usize,
}
fn commit(ctx: &BasisCtx, dom: &Domain, cols: &[Vec<F>], rng: &mut Rng) -> Oracle {
    let rows = encode_columns(ctx, dom, cols);
    let cpr = cols.len();
    let salts: Vec<[u8; 16]> = (0..dom.n()).map(|_| rng.salt()).collect();
    let leaves: Vec<Hash> = (0..dom.n()).map(|i| leaf_of_cells(&rows[i * cpr..(i + 1) * cpr], &salts[i])).collect();
    Oracle { rows, salts, forest: Forest::from_leaves(dom, &leaves), cpr }
}
fn open(o: &Oracle, dom: &Domain, pos: &[usize]) -> Opening {
    let mut cells = Vec::with_capacity(pos.len() * o.cpr);
    for &p in pos {
        cells.extend_from_slice(&o.rows[p * o.cpr..(p + 1) * o.cpr]);
    }
    Opening { cells, salts: pos.iter().map(|&p| o.salts[p]).collect(), siblings: o.forest.open(dom, pos) }
}

pub fn prove(p: &Params, inst: &Instance, seed: u64, cheat: Cheat) -> Proof {
    p.validate().expect("params");
    let mut rng = Rng(seed);
    let ctx = basis_ctx_for(p);
    let s_n = p.s();
    let honest = cheat == Cheat::None;
    let stmt = &inst.stmt;
    let f2 = &inst.wit.f2;

    let mut cur = commit(&ctx, &p.levels[0].domain, &inst.wit.cols0, &mut rng);
    let w2_committed = if cheat == Cheat::BadW2 { let mut g = f2.clone(); g[0] += F::ONE; g } else { f2.clone() };
    let ow2 = commit(&ctx, &p.w2.domain, &[w2_committed], &mut rng);
    let mut proof = Proof {
        w1_roots: cur.forest.roots(),
        w2_roots: ow2.forest.roots(),
        front_cells: rng.vec(p.front_cells),
        ..Default::default()
    };
    let mut ch = new_challenger();
    absorb_front(&mut ch, stmt.mu, &proof);

    let mut fcols = inst.wit.cols0.clone();
    let mut kcols = stmt.kernel0.dense(p);
    let mut sigma2 = stmt.sigma2.clone();
    let mut run = stmt.mu;
    let omega = F::generator();
    let denom_inv = (omega * omega + omega).inv();

    for s in 0..s_n {
        let lv = &p.levels[s];
        let mu = lv.mu;
        let cs = dot(f2, &sigma2);
        let off = p.mask_offset(s);
        let masks = &f2[off..off + 2 * mu];
        let mut thetas: Vec<F> = Vec::new();
        let mut folds = Vec::new();
        let (mut fc, mut kc) = (fcols.clone(), kcols.clone());
        for j in 1..=mu {
            let h = |y: F| -> F {
                let half = fc.len() / 2;
                let mut sum = F::ZERO;
                for i in 0..half {
                    let f: Vec<F> = fc[i].iter().zip(&fc[i + half]).map(|(&a, &b)| a + y * (a + b)).collect();
                    let k: Vec<F> = kc[i].iter().zip(&kc[i + half]).map(|(&a, &b)| a + y * (a + b)).collect();
                    sum += dot(&f, &k);
                }
                let r = mu - j;
                for b in 0..1usize << r {
                    let mut x = thetas.clone();
                    x.push(y);
                    for t in 0..r {
                        x.push(if (b >> (r - 1 - t)) & 1 == 1 { F::ONE } else { F::ZERO });
                    }
                    sum += mask_eval(masks, &x);
                }
                sum + cs * y * thetas.iter().fold(F::ONE, |a, &t| a * t)
            };
            let (h0, h1, hw) = (h(F::ZERO), h(F::ONE), h(omega));
            let c0 = h0;
            let c2 = (hw + c0 + omega * (h1 + c0)) * denom_inv;
            let c1 = h1 + c0 + c2;
            if honest {
                assert_eq!(c1 + c2, run, "prover: round claim mismatch (stage {s} round {j})");
            }
            ch.observe_f128_slice(&[c0, c2]);
            let th = ch.sample_f128();
            run = c0 + c1 * th + c2 * th * th;
            fc = fold_cols(&fc, th);
            kc = fold_cols(&kc, th);
            thetas.push(th);
            folds.push([c0, c2]);
        }
        proof.folds.push(folds);
        sigma2_update(p, s, &mut sigma2, &thetas);
        let v = fc[0].clone();
        let kp = kc[0].clone();
        let eqw = eq_weights(&thetas);
        if s + 1 < s_n {
            let nx = &p.levels[s + 1];
            let mut v_used = v.clone();
            if cheat == (Cheat::BadFold { stage: s }) {
                v_used[0] += F::ONE;
            }
            let pads: Vec<Vec<F>> = (0..nx.m()).map(|_| rng.vec(nx.kappa)).collect();
            let ncols = lay_dp(lv, nx, &v_used, Some(&pads));
            let next = commit(&ctx, &nx.domain, &ncols, &mut rng);
            let roots = next.forest.roots();
            absorb_roots(&mut ch, &roots);
            proof.next_roots.push(roots);
            proof.nonces.push(ch.grind_pow(p.pow_bits[s]));
            let (draws, distinct) = draw_queries(&mut ch, lv.domain.n(), lv.t);
            let zetas = draw_zetas(&mut ch, lv.t);
            let op = open(&cur, &lv.domain, &distinct);
            let z: Vec<F> = (0..distinct.len()).map(|i| dot(&eqw, &op.cells[i * lv.m()..(i + 1) * lv.m()])).collect();
            let mut w = vec![F::ZERO; distinct.len()];
            for (d, zt) in draws.iter().zip(&zetas) {
                w[distinct.binary_search(d).unwrap()] += *zt;
            }
            let mut kk = kp;
            for (i, &pos) in distinct.iter().enumerate() {
                run += w[i] * z[i];
                let b = ctx.bas(lv.k(), lv.domain.point(pos));
                for (e, x) in b.iter().enumerate() {
                    kk[e] += w[i] * *x;
                }
            }
            proof.open.push(op);
            kcols = lay_dp(lv, nx, &kk, None);
            fcols = ncols;
            cur = next;
        } else {
            let g_a = rng.vec(lv.k());
            let g2 = rng.vec(p.k2());
            let (mut ga_c, mut g2_c) = (g_a.clone(), g2.clone());
            if cheat == Cheat::BadGa { ga_c[0] += F::ONE; }
            if cheat == Cheat::BadG2 { g2_c[0] += F::ONE; }
            let oga = commit(&ctx, &lv.domain, &[ga_c], &mut rng);
            let og2 = commit(&ctx, &p.w2.domain, &[g2_c], &mut rng);
            proof.ga_roots = oga.forest.roots();
            proof.g2_roots = og2.forest.roots();
            proof.mu_prime = dot(&g_a, &kp) + dot(&g2, &sigma2);
            absorb_roots(&mut ch, &proof.ga_roots);
            absorb_roots(&mut ch, &proof.g2_roots);
            ch.observe_f128(proof.mu_prime);
            let gamma = ch.sample_f128();
            proof.u_a = g_a.iter().zip(&v).map(|(&g, &x)| g + gamma * x).collect();
            proof.u2 = g2.iter().zip(f2.iter()).map(|(&g, &x)| g + gamma * x).collect();
            ch.observe_f128_slice(&proof.u_a);
            ch.observe_f128_slice(&proof.u2);
            proof.nonces.push(ch.grind_pow(p.pow_bits[s]));
            let (_, q_dist) = draw_queries(&mut ch, lv.domain.n(), lv.t);
            let (_, s2_dist) = draw_queries(&mut ch, p.w2.domain.n(), p.w2.t);
            proof.open.push(open(&cur, &lv.domain, &q_dist));
            proof.ga_open = open(&oga, &lv.domain, &q_dist);
            proof.w2_open = open(&ow2, &p.w2.domain, &s2_dist);
            proof.g2_open = open(&og2, &p.w2.domain, &s2_dist);
            if honest {
                assert_eq!(dot(&proof.u_a, &kp) + dot(&proof.u2, &sigma2), proof.mu_prime + gamma * run, "prover: terminal identity");
            }
        }
    }
    proof
}

#[cfg(test)]
mod tests {
    use super::*;

    fn setups() -> Vec<(Params, Instance)> {
        [Params::reduced_a(), Params::reduced_b()]
            .into_iter()
            .enumerate()
            .map(|(i, p)| { let inst = make_instance(&p, 100 + i as u64); (p, inst) })
            .collect()
    }

    #[test]
    fn honest_accepts() {
        for (p, inst) in setups() {
            for seed in 1..=4u64 {
                let pr = prove(&p, &inst, seed, Cheat::None);
                assert_eq!(verify(&p, &inst.stmt, &pr), Ok(()), "{} seed {seed}", p.name);
                assert_eq!(pr.to_bytes().len(), pr.size());
                // deterministic
                assert_eq!(pr, prove(&p, &inst, seed, Cheat::None));
            }
        }
    }

    #[test]
    fn false_claim_rejects() {
        for (p, inst) in setups() {
            let pr = prove(&p, &inst, 1, Cheat::None);
            let mut st = inst.stmt.clone();
            st.mu += F::ONE;
            assert!(verify(&p, &st, &pr).is_err(), "{}: wrong claim mu", p.name);
            // wrong kernel: a different Lambda coefficient, a different lane point, a different row weight, a different coin
            for which in 0..4 {
                let l0 = &p.levels[0];
                let kd = inst.stmt.kernel0.dense(&p);
                let mut kd2 = kd.clone();
                match which { 0 => kd2[0][0] += F::ONE, 1 => kd2[l0.m() - 1][l0.b - 1] += F::ONE, 2 => kd2[0][l0.carried_start()] += F::ONE, _ => kd2[1][l0.pad_start()] += F::ONE }
                let st = Statement { mu: inst.stmt.mu, kernel0: Arc::new(DenseKernel(kd2)), sigma2: inst.stmt.sigma2.clone() };
                assert!(verify(&p, &st, &pr).is_err(), "{}: wrong kernel variant {which}", p.name);
            }
            let mut st = inst.stmt.clone();
            st.sigma2[p.w2.kappa] += F::ONE;
            assert!(verify(&p, &st, &pr).is_err(), "{}: wrong sigma2", p.name);
        }
    }

    #[test]
    fn tampered_leaf_rejects() {
        for (p, inst) in setups() {
            let good = prove(&p, &inst, 2, Cheat::None);
            let s_n = p.s();
            for s in 0..s_n {
                // a cell of an opened row, and a salt
                let mut pr = good.clone();
                pr.open[s].cells[0] += F::ONE;
                assert!(matches!(verify(&p, &inst.stmt, &pr), Err(VerifyError::Merkle { level, .. }) if level == s), "{} level {s} cell: {:?}", p.name, verify(&p, &inst.stmt, &pr));
                let mut pr = good.clone();
                let last = pr.open[s].cells.len() - 1;
                pr.open[s].cells[last].hi ^= 1 << 63;
                assert!(verify(&p, &inst.stmt, &pr).is_err());
                let mut pr = good.clone();
                pr.open[s].salts[0][3] ^= 1;
                assert!(matches!(verify(&p, &inst.stmt, &pr), Err(VerifyError::Merkle { .. })));
            }
            for which in 0..3 {
                let mut pr = good.clone();
                match which { 0 => pr.ga_open.cells[0] += F::ONE, 1 => pr.w2_open.cells[0] += F::ONE, _ => pr.g2_open.cells[0] += F::ONE }
                assert!(matches!(verify(&p, &inst.stmt, &pr), Err(VerifyError::Merkle { .. })), "terminal oracle {which}");
            }
        }
    }

    #[test]
    fn tampered_merkle_path_rejects() {
        for (p, inst) in setups() {
            let good = prove(&p, &inst, 3, Cheat::None);
            for s in 0..p.s() {
                for i in 0..good.open[s].siblings.len() {
                    let mut pr = good.clone();
                    pr.open[s].siblings[i][5] ^= 0x10;
                    assert!(matches!(verify(&p, &inst.stmt, &pr), Err(VerifyError::Merkle { level, .. }) if level == s), "{} level {s} sibling {i}", p.name);
                }
                // too few / too many siblings
                let mut pr = good.clone();
                pr.open[s].siblings.pop();
                assert!(verify(&p, &inst.stmt, &pr).is_err());
                let mut pr = good.clone();
                pr.open[s].siblings.push([0; 32]);
                assert!(verify(&p, &inst.stmt, &pr).is_err());
            }
            let mut pr = good.clone();
            pr.w2_open.siblings[0][0] ^= 1;
            assert!(matches!(verify(&p, &inst.stmt, &pr), Err(VerifyError::Merkle { .. })));
            let mut pr = good.clone();
            pr.ga_open.siblings[0][0] ^= 1;
            assert!(matches!(verify(&p, &inst.stmt, &pr), Err(VerifyError::Merkle { .. })));
            // a wrong root
            let mut pr = good.clone();
            pr.next_roots[0][0][0] ^= 1;
            assert!(verify(&p, &inst.stmt, &pr).is_err());
        }
    }

    #[test]
    fn wrong_pow_nonce_rejects() {
        for (p, inst) in setups() {
            let good = prove(&p, &inst, 4, Cheat::None);
            for s in 0..p.s() {
                let mut found = false;
                for d in 1..=2000u64 {
                    let mut pr = good.clone();
                    pr.nonces[s] = good.nonces[s].wrapping_add(d);
                    let r = verify(&p, &inst.stmt, &pr);
                    assert!(r.is_err(), "a changed nonce must never accept (round {s}, +{d})");
                    if r == Err(VerifyError::Pow { round: s }) { found = true; }
                }
                assert!(found, "{} round {s}: expected a Pow rejection among 2000 wrong nonces", p.name);
            }
        }
    }

    #[test]
    fn pow_target_is_enforced() {
        // the same honest proof is rejected as soon as the verifier demands more bits than were ground
        let (p, inst) = setups().remove(0);
        let good = prove(&p, &inst, 5, Cheat::None);
        let mut p2 = p.clone();
        p2.pow_bits = vec![24; p.s()];
        assert!(verify(&p2, &inst.stmt, &good).is_err());
    }

    #[test]
    fn inconsistent_fold_rejects() {
        for (p, inst) in setups() {
            for s in 0..p.s() - 1 {
                let pr = prove(&p, &inst, 6, Cheat::BadFold { stage: s });
                // Merkle data is all valid; the fold inconsistency is caught by the terminal identity
                assert_eq!(verify(&p, &inst.stmt, &pr), Err(VerifyError::TerminalKernel), "{} stage {s}", p.name);
            }
            // tampered fold message
            let good = prove(&p, &inst, 6, Cheat::None);
            for s in 0..p.s() {
                for j in 0..p.levels[s].mu {
                    for which in 0..2 {
                        let mut pr = good.clone();
                        pr.folds[s][j][which] += F::ONE;
                        assert!(verify(&p, &inst.stmt, &pr).is_err(), "fold ({s},{j},{which})");
                    }
                }
            }
        }
    }

    #[test]
    fn wrong_terminal_rejects() {
        for (p, inst) in setups() {
            let good = prove(&p, &inst, 7, Cheat::None);
            // with the proof-of-work switched off (nonce 0), a changed terminal message reaches the terminal identity itself;
            // with it on, the nonce (bound to u_a, u2 through the transcript) rejects first
            let mut p0 = p.clone();
            p0.pow_bits = vec![0; p.s()];
            let good0 = prove(&p0, &inst, 7, Cheat::None);
            assert_eq!(verify(&p0, &inst.stmt, &good0), Ok(()));
            let mut pr = good0.clone();
            pr.mu_prime += F::ONE;
            assert_eq!(verify(&p0, &inst.stmt, &pr), Err(VerifyError::TerminalKernel));
            let mut pr = good0.clone();
            pr.u_a[1] += F::ONE;
            assert_eq!(verify(&p0, &inst.stmt, &pr), Err(VerifyError::TerminalKernel));
            let mut pr = good0.clone();
            pr.u2[p.w2.kappa] += F::ONE; // an aux cell: sigma2 is zero on the pads (INV-1), so a pad cell is invisible to the identity
            assert_eq!(verify(&p0, &inst.stmt, &pr), Err(VerifyError::TerminalKernel));
            for (i, bad) in [{ let mut x = good.clone(); x.mu_prime += F::ONE; x }, { let mut x = good.clone(); x.u_a[1] += F::ONE; x }, { let mut x = good.clone(); x.u2[p.w2.kappa] += F::ONE; x }].iter().enumerate() {
                assert!(matches!(verify(&p, &inst.stmt, bad), Err(VerifyError::Pow { .. }) | Err(VerifyError::TerminalKernel)), "tamper {i} with pow on");
            }
            // the two oracle-side terminal checks, each with its own cheating prover (the main identity passes)
            assert_eq!(verify(&p, &inst.stmt, &prove(&p, &inst, 7, Cheat::BadGa)), Err(VerifyError::TerminalLevelRows));
            assert_eq!(verify(&p, &inst.stmt, &prove(&p, &inst, 7, Cheat::BadG2)), Err(VerifyError::TerminalW2));
            assert_eq!(verify(&p, &inst.stmt, &prove(&p, &inst, 7, Cheat::BadW2)), Err(VerifyError::TerminalW2));
        }
    }

    #[test]
    fn shape_errors_reject() {
        let (p, inst) = setups().remove(0);
        let good = prove(&p, &inst, 8, Cheat::None);
        let mut pr = good.clone();
        pr.folds[0].pop();
        assert!(matches!(verify(&p, &inst.stmt, &pr), Err(VerifyError::Shape(_))));
        let mut pr = good.clone();
        pr.u_a.pop();
        assert!(matches!(verify(&p, &inst.stmt, &pr), Err(VerifyError::Shape(_))));
        let mut pr = good.clone();
        pr.open[0].cells.pop();
        assert!(verify(&p, &inst.stmt, &pr).is_err());
        let mut pr = good;
        pr.open.pop();
        assert!(matches!(verify(&p, &inst.stmt, &pr), Err(VerifyError::Shape(_))));
    }
}
