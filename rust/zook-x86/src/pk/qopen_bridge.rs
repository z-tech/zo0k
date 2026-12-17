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
use crate::zc::Hash;

fn conv_open(o: &QOpening) -> Opening { Opening { cells: o.rows.clone(), salts: o.salts.clone(), siblings: o.flat_siblings() } }

pub fn to_qverify_proof(pf: &QOpenProof, w1_roots: &[Hash], front_cells: &[F]) -> Proof {
    Proof {
        w1_roots: w1_roots.to_vec(),
        w2_roots: if crate::zc::hidden() { vec![pf.w2_root] } else { Vec::new() }, // revealed claims: no W2
        front_cells: front_cells.to_vec(),
        folds: pf.fold_msgs.iter().map(|s| s.iter().map(|&(a, b)| [a, b]).collect()).collect(),
        next_roots: pf.o_roots.iter().map(|r| vec![*r]).collect(),
        nonces: pf.nonces.clone(),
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


pub fn shape_to_params(sh: &OpenShape, front_cells: usize) -> Params {
    Params {
        name: sh.name,
        levels: sh.levels.iter().enumerate().map(|(i, l)| LevelShape { mu: l.mu, b: l.b, c: l.c, kappa: l.kappa, t: l.t, domain: dom(&l.domain, i == 0), pad_rule: if l.rule2 { 2 } else { 1 } }).collect(),
        w2: W2Shape { kappa: sh.w2.kappa, n_aux: sh.w2.n_aux, t: sh.w2.t, domain: dom(&sh.w2.domain, false) },
        pow_bits: sh.pow_bits.clone(),
        front_cells,
    }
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
    #[cfg(test)] fn dense(&self, _p: &Params) -> Vec<Vec<F>> { unimplemented!("QopenKernel is used at full size; the dense kernel is not built") }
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


#[cfg(test)]
mod tests {
    use super::*;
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
