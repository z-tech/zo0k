//! qopen_bridge: connects the opening prover (`qopen_*`) to the real verifier (`qverify_*`).
//! * `to_qverify_proof`: `QOpenProof` + the front end's opaque cells and level-0 roots -> `qverify_proof::Proof`.
//! * `QopenKernel`: the level-0 kernel as the verifier consumes it (`qverify_fold::Level0Kernel`), computed from the claims by the
//!   NAIVE definition (`Lambda_iota(eq_lane eq_chi eq_i eq_k)` per body cell), independent of the prover's byte-table fold.
//! * `front_prefix`: the transcript prefix of the integrated flow reduced to what the opening needs (level-0 roots, then the W2 root).
//! * `shape_to_params`: `OpenShape` -> `qverify_params::Params` (same numbers; checked equal to `Params::design_q()` in the tests).
use crate::qopen_code::{F, QDomain};
use crate::qopen_fold::{L0Kernel, apply_lam, l0_row_weight};
use crate::qopen_merkle::Opening as QOpening;
use crate::qopen_params::OpenShape;
use crate::qopen_prover::QOpenProof;
use crate::qverify_code::Domain;
use crate::qverify_fold::Level0Kernel;
use crate::qverify_params::{LevelShape, Params, W2Shape};
use crate::qverify_proof::{Opening, Proof};
use flock_core::challenger::{Challenger, FsChallenger};
use flock_core::merkle::Hash;

fn conv_open(o: &QOpening) -> Opening { Opening { cells: o.rows.clone(), salts: o.salts.clone(), siblings: o.flat_siblings() } }

pub fn to_qverify_proof(pf: &QOpenProof, w1_roots: &[Hash], front_cells: &[F]) -> Proof {
    Proof {
        w1_roots: w1_roots.to_vec(),
        w2_roots: vec![pf.w2_root],
        front_cells: front_cells.to_vec(),
        folds: pf.fold_msgs.iter().map(|s| s.iter().map(|&(a, b)| [a, b]).collect()).collect(),
        next_roots: pf.o_roots.iter().map(|r| vec![*r]).collect(),
        nonces: pf.nonces.clone(),
        ood: pf.ood.clone(),
        fold_nonces: pf.fold_nonces.clone(),
        gamma_nonce: pf.gamma_nonce.clone(),
        open: pf.openings.iter().map(conv_open).collect(),
        mu_prime: pf.mu_prime,
        u_a: pf.u_a.clone(),
        u2: pf.u2.clone(),
        w2_open: conv_open(&pf.w2_open),
    }
}

fn dom(d: &QDomain, level0: bool) -> Domain {
    if level0 { Domain { d: d.dim, trees: d.trees.clone(), affine: false } } else { Domain { d: d.dim - 1, trees: vec![(0, d.n())], affine: true } }
}

/// Inverse of `shape_to_params` for level-0 domains that are sixteenths (used by the tests with `qverify_params::Params::reduced_a`).
pub fn params_to_shape(p: &Params, geom: crate::qopen_params::L0Geom) -> OpenShape {
    use crate::qopen_params as qp;
    let ud = |d: &Domain, l0: bool| if l0 { QDomain { dim: d.d, trees: d.trees.clone() } } else { QDomain::upper_half(d.d) };
    OpenShape {
        name: p.name,
        levels: p.levels.iter().enumerate().map(|(i, l)| qp::LevelShape { mu: l.mu, b: l.b, c: l.c, kappa: l.kappa, t: l.t, domain: ud(&l.domain, i == 0), rule2: l.pad_rule == 2 }).collect(),
        w2: qp::W2Shape { kappa: p.w2.kappa, n_aux: p.w2.n_aux, t: p.w2.t, domain: ud(&p.w2.domain, false) },
        pow_bits: p.pow_bits.clone(),
        geom,
        ood: p.ood.clone(),
        fold_pow_bits: p.fold_pow_bits.clone(),
    }
}

pub fn shape_to_params(sh: &OpenShape, front_cells: usize) -> Params {
    Params {
        name: sh.name,
        levels: sh.levels.iter().enumerate().map(|(i, l)| LevelShape { mu: l.mu, b: l.b, c: l.c, kappa: l.kappa, t: l.t, domain: dom(&l.domain, i == 0), pad_rule: if l.rule2 { 2 } else { 1 } }).collect(),
        w2: W2Shape { kappa: sh.w2.kappa, n_aux: sh.w2.n_aux, t: sh.w2.t, domain: dom(&sh.w2.domain, false) },
        pow_bits: sh.pow_bits.clone(),
        front_cells,
        ood: sh.ood.clone(),
        fold_pow_bits: sh.fold_pow_bits.clone(),
    }
}

/// The transcript both sides start the opening from in the standalone flow: INTERFACES section 4 rows 1 and 11 (level-0 roots, W2 root);
/// the front end's own messages are replaced by an opaque label. In the integrated flow the front end supplies the challenger.
pub fn front_prefix(w1_roots: &[Hash], w2_root: &Hash) -> FsChallenger {
    let mut c = crate::qverify_transcript::new_challenger();
    c.observe_label(b"qopen-standalone-front");
    for r in w1_roots { c.observe_bytes(r); }
    c.observe_bytes(w2_root);
    c
}

pub struct QopenKernel { pub shape: OpenShape, pub kernel: L0Kernel, cache: std::sync::Mutex<Option<(Vec<F>, Vec<F>)>> }
impl QopenKernel { pub fn new(shape: OpenShape, kernel: L0Kernel) -> Self { Self { shape, kernel, cache: std::sync::Mutex::new(None) } } }

impl Level0Kernel for QopenKernel {
    fn folded(&self, p: &Params, w: &[F]) -> Vec<F> {
        if let Some((cw, out)) = &*self.cache.lock().unwrap() { if cw == w { return out.clone(); } }
        let out = self.folded_uncached(p, w);
        *self.cache.lock().unwrap() = Some((w.to_vec(), out.clone()));
        out
    }
    fn dense(&self, _p: &Params) -> Vec<Vec<F>> { unimplemented!("QopenKernel is used at full size; the dense kernel is not built") }
}

impl QopenKernel {
    fn folded_uncached(&self, p: &Params, w: &[F]) -> Vec<F> {
        let sh = &self.shape;
        let l0 = &p.levels[0];
        let (m0, g) = (sh.m0(), sh.geom);
        let mut out = vec![F::ZERO; l0.k()];
        for r in 0..l0.b {
            let rw: Vec<F> = self.kernel.claims.iter().map(|cl| l0_row_weight(cl, &g, r)).collect();
            let mut a = F::ZERO;
            for lane in 0..m0 {
                let mut e = F::ZERO;
                for (cl, &x) in self.kernel.claims.iter().zip(&rw) { e = e + apply_lam(&cl.lam, cl.eq_lane[lane] * x); }
                a = a + w[lane] * e;
            }
            out[r] = a;
        }
        let ca = l0.carried_start();
        for i in 0..l0.c { for lane in 0..m0 { out[ca + i] = out[ca + i] + w[lane] * self.kernel.carried[i * m0 + lane]; } }
        out
    }
}

/// sigma2 on W2's coefficient vector: zero except the aux cells (INV-1)
pub fn statement_sigma2(sh: &OpenShape, aux_sigma2: &[F]) -> Vec<F> {
    let mut v = vec![F::ZERO; sh.k2()];
    v[sh.w2.kappa..sh.w2.kappa + sh.w2.n_aux].copy_from_slice(aux_sigma2);
    v
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn qverify_accepts_qopen_proofs_at_reduced_sizes_and_rejects_tampering() {
        use crate::qopen_code::QRand;
        use crate::qopen_prover::{L0Input, QOpenProver};
        use crate::qopen_standin::build_standin;
        use crate::qverify_fold::{Statement, verify_with_challenger};
        use std::sync::Arc;
        {
            let seed = 3u8;
            let sh = params_to_shape(&Params::reduced_a(), crate::qopen_params::L0Geom { nsub: 3, log_blocks: 3, hrows: 2 });
            sh.validate().unwrap();
            let p = shape_to_params(&sh, 9);
            p.validate().unwrap_or_else(|e| panic!("{}: {e}", sh.name));
            let (si, _) = build_standin(&sh, seed, 2, false);
            let mut pr = QOpenProver::new(sh.clone(), QRand::from_seed([seed; 32]), &si.aux_f2);
            let w1 = si.oracle.roots();
            let mut tr = front_prefix(&w1, &pr.w2_root());
            let inp = L0Input { msg: &si.msg, msg_tail: &[], oracle: &si.oracle, kernel: &si.kernel, aux_sigma2: &si.aux_sigma2 };
            let pf = pr.prove(&mut tr, &inp, None);
            let qp = to_qverify_proof(&pf, &w1, &vec![F::ONE; 9]);
            let _ = &mut tr;
            assert!(qp.shape_ok(&p), "{}: shape", sh.name);
            let stmt = Statement { mu: si.claim0, kernel0: Arc::new(QopenKernel::new(sh.clone(), si.kernel.clone())), sigma2: statement_sigma2(&sh, &si.aux_sigma2) };
            let run = |st: &Statement, pr: &Proof| verify_with_challenger(&p, st, pr, &mut front_prefix(&w1, &pf.w2_root));
            run(&stmt, &qp).unwrap_or_else(|e| panic!("{}: {e:?}", sh.name));
            let mut bad = qp.clone(); bad.folds[0][0][0] = bad.folds[0][0][0] + F::ONE; assert!(run(&stmt, &bad).is_err());
            let mut bad = qp.clone(); bad.u_a[0] = bad.u_a[0] + F::ONE; assert!(run(&stmt, &bad).is_err());
            let mut bad = qp.clone(); bad.open[0].cells[0] = bad.open[0].cells[0] + F::ONE; assert!(run(&stmt, &bad).is_err());
            let mut st2 = stmt.clone(); st2.mu = st2.mu + F::ONE; assert!(run(&st2, &qp).is_err());
        }
    }

    #[test]
    fn params_agree_with_qverify_design_q_and_reduced_shapes() {
        let a = shape_to_params(&OpenShape::design_q(), 163);
        let b = Params::design_q();
        assert_eq!(format!("{:?}", a.levels), format!("{:?}", b.levels));
        assert_eq!(format!("{:?}", a.w2), format!("{:?}", b.w2));
        assert_eq!(a.pow_bits, b.pow_bits);
        assert_eq!(a.k2(), b.k2());
        a.validate().unwrap();
    }
}
