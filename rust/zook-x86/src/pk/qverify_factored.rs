//! qverify: the FACTORED verifier kernel of INTERFACES 0.4 section 5.1 (SPEC 12.4). UNPROVED prototype.
//!
//! The kernel is never a vector indexed by body rows of levels 0 .. S-2. At level `s` its body part is a list of terms
//! `phi * tau[top] * prod_t bits[t][bit_t(low)]` (`top < T`, `T = B_s / 2^x_s` odd, `low < 2^x_s`), plus a DENSE tail for the rows above
//! the body. Two kinds of term differ only in `bits`:
//!   * link term `(iota, k)`: `bits[t] = (1 + x, x)` at the Frobenius-conjugate point `x = Frob^-k(x^iota)` (eq has F2 coefficients, so
//!     `Frob^-k(eq(x, cell)) = eq(Frob^-k(x), cell)`), `tau[top] = eq(x_k', top)`, `phi = lam_k` times the lane factor after the five
//!     lane challenges;
//!   * query term (switch after level `s'`): `bits[t] = (1, Wh_t(P))`, `tau[top] = prod over set bits j of top of Wh_(x+j)(P)`,
//!     `phi = zeta` (merged over repeated draws), `P` the field point of the queried position.
//! The fold of level `s+1` multiplies `phi` by `prod_t ((1 + theta) f_t(0) + theta f_t(1))` over the column bits (the top `mu` row bits of
//! level `s`) and truncates `bits`; the dense tail is reshaped (INTERFACES 6) and folded as a `C x m` matrix. Only the LAST level
//! (`B = 192` rows at Design Q) is expanded.
//!
//! Also here: `LinkSpec` (the public data of the link kernel: two claims, each a cell point and the 128 coefficients `lam_k` of
//! `Lambda(X) = sum_k lam_k Frob^-k(X)`), and `LinkDense`, the NAIVE definition `sigma1(lane, row) = sum_iota Lambda_iota(eq(x^iota, cell))`
//! as a `Level0Kernel` (the dense reference).
use crate::qverify_code::{BasisCtx, F, prof::span};
use crate::qverify_fold::{KernelEngine, VerifyError, eq_weights, fold_cols};
use crate::qverify_params::Params;

#[derive(Clone, Debug)]
pub struct LinkClaim {
    /// cell point, coordinate order: lane bits (low first), row bits (`c_hi` bits then block bits, low first), sub-instance bits
    pub x: Vec<F>,
    /// `lam_k`, k < 128: `Lambda(X) = sum_k lam_k Frob^-k(X)`
    pub lam: Vec<F>,
}

#[derive(Clone, Debug)]
pub struct LinkSpec {
    pub claims: Vec<LinkClaim>,
    /// coordinates of the sub-instance digit (2 for `top < 3`, 0 when the body is a power of two)
    pub k_bits: usize,
    /// sigma1 on the carried cells, `carried[i * m0 + lane]`, `i < C_0`
    pub carried: Vec<F>,
}

impl LinkSpec {
    fn check(&self, p: &Params) {
        let l0 = &p.levels[0];
        let n = l0.mu + l0.x() + self.k_bits;
        for c in &self.claims {
            assert_eq!(c.x.len(), n, "claim point length");
            assert_eq!(c.lam.len(), 128);
        }
        assert!((l0.b >> l0.x()) <= 1 << self.k_bits);
        assert_eq!(self.carried.len(), l0.c * l0.m());
    }
}


struct Term {
    phi: F,
    tau: Vec<F>,
    bits: Vec<[F; 2]>,
}

/// Counters for the report.
#[derive(Clone, Copy, Debug, Default)]
pub struct Stats {
    pub link_terms: usize,
    pub query_terms: usize,
    pub max_terms: usize,
}

pub struct FactoredEngine {
    pub spec: LinkSpec,
    terms: Vec<Term>,
    /// kernel on the rows `[B_s, K_s)` of the current level (dense)
    rest: Vec<F>,
    pub stats: Stats,
}

impl FactoredEngine {
    pub fn new(spec: LinkSpec) -> Self {
        Self { spec, terms: Vec::new(), rest: Vec::new(), stats: Stats::default() }
    }
}

fn top_bits(t: usize) -> usize { (usize::BITS - t.leading_zeros()) as usize }

impl KernelEngine for FactoredEngine {
    fn fold_level(&mut self, p: &Params, _ctx: &BasisCtx, s: usize, thetas: &[F]) -> Result<(), VerifyError> {
        let lv = &p.levels[s];
        let mu = lv.mu;
        assert_eq!(thetas.len(), mu);
        let _fg = span("factored: fold_level");
        if s == 0 {
            self.spec.check(p);
            let x0 = lv.x();
            let t_cnt = lv.b >> x0;
            let eqw = eq_weights(thetas);
            self.terms.clear();
            for cl in &self.spec.claims {
                let n = cl.x.len();
                // conjugate points: Frob^-k(x_j) for k = 0..127, one squaring per step downwards from k = 127
                let mut conj = vec![vec![F::ZERO; 128]; n];
                for j in 0..n {
                    conj[j][0] = cl.x[j];
                    let mut cur = cl.x[j];
                    for step in 1..128 {
                        cur = cur * cur;
                        conj[j][128 - step] = cur;
                    }
                }
                for k in 0..128 {
                    if cl.lam[k].is_zero() {
                        continue;
                    }
                    let xk = |j: usize| conj[j][k];
                    let mut phi = cl.lam[k];
                    for t in 0..mu {
                        let th = thetas[mu - 1 - t]; // theta_1 binds the top lane bit
                        phi *= (F::ONE + th) * (F::ONE + xk(t)) + th * xk(t);
                    }
                    let bits: Vec<[F; 2]> = (0..x0).map(|t| { let x = xk(mu + t); [F::ONE + x, x] }).collect();
                    let tau: Vec<F> = (0..t_cnt)
                        .map(|top| (0..self.spec.k_bits).fold(F::ONE, |a, j| { let x = xk(mu + x0 + j); a * if (top >> j) & 1 == 1 { x } else { F::ONE + x } }))
                        .collect();
                    self.terms.push(Term { phi, tau, bits });
                }
            }
            self.stats.link_terms = self.terms.len();
            // carried rows: lane fold of the explicit coefficients; pads and unused rows 0
            self.rest = vec![F::ZERO; lv.k() - lv.b];
            for i in 0..lv.c {
                let mut a = F::ZERO;
                for lane in 0..lv.m() {
                    a += eqw[lane] * self.spec.carried[i * lv.m() + lane];
                }
                self.rest[lv.carried_start() - lv.b + i] = a;
            }
        } else {
            let prev = &p.levels[s - 1];
            let xn = prev.x() - mu;
            for tm in &mut self.terms {
                for t in 0..mu {
                    let th = thetas[mu - 1 - t]; // row bit xn + t; the top column bit takes theta_1
                    let f = tm.bits[xn + t];
                    tm.phi *= (F::ONE + th) * f[0] + th * f[1];
                }
                tm.bits.truncate(xn);
            }
            // dense tail: reshape (column e div C, row e mod C), fold the C x m matrix, place at carried_start
            let (m, c) = (lv.m(), lv.c);
            assert!(self.rest.len() <= m * c);
            let mut cols = vec![vec![F::ZERO; c]; m];
            for (e, &v) in self.rest.iter().enumerate() {
                cols[e / c][e % c] = v;
            }
            for &th in thetas {
                cols = fold_cols(&cols, th);
            }
            self.rest = vec![F::ZERO; lv.k() - lv.b];
            for i in 0..c {
                self.rest[lv.carried_start() - lv.b + i] = cols[0][i];
            }
        }
        self.stats.max_terms = self.stats.max_terms.max(self.terms.len());
        Ok(())
    }

    fn switch(&mut self, p: &Params, ctx: &BasisCtx, s: usize, queries: &[(F, F)]) -> Result<(), VerifyError> {
        let _fg = span("factored: switch");
        let lv = &p.levels[s];
        let x = lv.x();
        let t_cnt = lv.b >> x;
        let nb = top_bits(lv.k() - 1).max(x + top_bits(t_cnt - 1));
        let rl = lv.k() - lv.b;
        let mut racc = vec![flock_core::field::F256Unreduced::ZERO; rl];
        let mut lo_t = [F::ZERO; 32];
        let mut hi_t = vec![F::ZERO; rl.div_ceil(32).max(1)];
        for &(pt, w) in queries {
            let xh = ctx.xhat(pt, nb);
            let bits: Vec<[F; 2]> = (0..x).map(|t| [F::ONE, xh[t]]).collect();
            let tau: Vec<F> = (0..t_cnt).map(|top| (0..top_bits(top)).filter(|j| (top >> j) & 1 == 1).fold(F::ONE, |a, j| a * xh[x + j])).collect();
            self.terms.push(Term { phi: w, tau, bits });
            // dense tail: b_(B+e)(P) = b_B(P) * b_e(P) for e < 2^x (B = T 2^x has no bits below x); the table b_e comes from the lowest-set-bit
            // recurrence, one multiplication per entry; accumulated unreduced and reduced once per switch
            let b_big = (0..top_bits(lv.b)).filter(|t| (lv.b >> t) & 1 == 1).fold(F::ONE, |a, t| a * xh[t]);
            let c = w * b_big;
            let fast = rl.min(1 << x);
            // b_e(P) = H[e >> 5] * L[e & 31] with L over the factors Wh_0..Wh_4 and H over Wh_5..: 31 + ceil(fast/32) reductions instead of
            // `fast`, then one unreduced multiplication per entry
            lo_t[0] = F::ONE;
            for e in 1..32usize.min(fast.max(1)) {
                lo_t[e] = lo_t[e & (e - 1)] * xh[e.trailing_zeros() as usize];
            }
            hi_t[0] = c;
            for h in 1..fast.div_ceil(32) {
                hi_t[h] = hi_t[h & (h - 1)] * xh[5 + h.trailing_zeros() as usize];
            }
            for e in 0..fast {
                racc[e] ^= hi_t[e >> 5].mul_unreduced(lo_t[e & 31]);
            }
            for e in (1usize << x)..rl {
                let j = lv.b + e;
                let mut b = F::ONE;
                for t in 0..top_bits(j) {
                    if (j >> t) & 1 == 1 {
                        b *= xh[t];
                    }
                }
                racc[e] ^= w.mul_unreduced(b);
            }
        }
        for e in 0..rl {
            self.rest[e] += racc[e].reduce();
        }
        self.stats.query_terms += queries.len();
        self.stats.max_terms = self.stats.max_terms.max(self.terms.len());
        Ok(())
    }

    fn terminal(&mut self, p: &Params, _ctx: &BasisCtx) -> Result<Vec<F>, VerifyError> {
        let _fg = span("factored: terminal expand");
        let lv = p.levels.last().unwrap();
        let x = lv.x();
        let mut out = vec![F::ZERO; lv.k()];
        // out[top 2^x + low] = sum_terms phi tau[top] V_term[low], V_term built by doubling over the bits (one multiplication per entry
        // per set factor); accumulated unreduced
        let nlow = 1usize << x;
        let t_cnt = lv.b >> x;
        let mut acc = vec![flock_core::field::F256Unreduced::ZERO; lv.b];
        let mut v = vec![F::ZERO; nlow];
        for tm in &self.terms {
            v[0] = F::ONE;
            let mut len = 1usize;
            for t in 0..x {
                let [f0, f1] = tm.bits[t];
                for i in 0..len {
                    v[len + i] = v[i] * f1;
                }
                if f0 != F::ONE {
                    for i in 0..len {
                        v[i] = v[i] * f0;
                    }
                }
                len *= 2;
            }
            for top in 0..t_cnt {
                let c = tm.phi * tm.tau[top];
                let base = top * nlow;
                for low in 0..nlow {
                    acc[base + low] ^= c.mul_unreduced(v[low]);
                }
            }
        }
        for i in 0..lv.b {
            out[i] = acc[i].reduce();
        }
        out[lv.b..].copy_from_slice(&self.rest);
        Ok(out)
    }
}

// ---------------------------------------------------------------- entry points for the integrated flow

/// ENTRY POINT 1: the link kernel's public data as the front end hands it over (`qfe_front::Hlc`): the two cell points `x^C`, `x^AB`
/// (25 coordinates: lane bits 0..5, `c_hi` bits, block bits, sub-instance bits, each low first) and the two coefficient vectors
/// `lam^C`, `lam^AB` (`Lambda(X) = sum_k lam_k Frob^-k(X)`), plus `sigma1` on the coins in COIN ORDER (coin `t` sits at lane `t div C_0`,
/// row `t mod C_0` of the carried rows, INTERFACES 2; unused cells weigh 0).
pub fn link_spec_from_front(p: &Params, x_c: &[F], x_ab: &[F], lam_c: &[F], lam_ab: &[F], sigma1_coins: &[F]) -> LinkSpec {
    let l0 = &p.levels[0];
    let (c0, m0) = (l0.c, l0.m());
    assert!(sigma1_coins.len() <= c0 * m0);
    let mut carried = vec![F::ZERO; c0 * m0];
    for (t, &v) in sigma1_coins.iter().enumerate() {
        carried[(t % c0) * m0 + t / c0] = v;
    }
    let t_cnt = l0.b >> l0.x();
    let k_bits = if t_cnt == 1 { 0 } else { 2 };
    let spec = LinkSpec {
        claims: vec![LinkClaim { x: x_ab.to_vec(), lam: lam_ab.to_vec() }, LinkClaim { x: x_c.to_vec(), lam: lam_c.to_vec() }],
        k_bits,
        carried,
    };
    spec.check(p);
    spec
}

/// `sigma2` on `W2`'s coefficient vector from the 129 aux values (`rho_sq, s_sq, q_1 .. q_127` order): zero on the pads and the masks (INV-1).
pub fn sigma2_from_aux(p: &Params, aux_sigma2: &[F]) -> Vec<F> {
    assert_eq!(aux_sigma2.len(), p.w2.n_aux);
    let mut v = vec![F::ZERO; p.k2()];
    v[p.w2.kappa..p.w2.kappa + p.w2.n_aux].copy_from_slice(aux_sigma2);
    v
}

/// ENTRY POINT 2: verify the opening with the factored kernel. `ch` is the front end's challenger positioned just after `eta'`
/// (the W2 root already absorbed after `eta`; `mu` is NOT absorbed); `mu` and `sigma2` come from the front-end verifier
/// (`verify_front`: INTERFACES 3.3). Cost is independent of the number of body rows.
pub fn verify_factored<C: flock_core::challenger::Challenger>(p: &Params, mu: F, sigma2: &[F], spec: &LinkSpec, proof: &crate::qverify_proof::Proof, ch: &mut C) -> Result<(), VerifyError> {
    let mut e = FactoredEngine::new(spec.clone());
    crate::qverify_fold::verify_with_engine(p, mu, sigma2, &mut e, proof, ch)
}

