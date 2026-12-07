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
use crate::qverify_fold::{KernelEngine, Level0Kernel, VerifyError, eq_lsb_table, eq_weights, fold_cols, frob_inv};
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

fn eq_lsb(x: &[F], idx: usize) -> F {
    x.iter().enumerate().fold(F::ONE, |a, (j, &xj)| a * if (idx >> j) & 1 == 1 { xj } else { F::ONE + xj })
}

/// `Lambda(y) = sum_k lam_k Frob^-k(y)`, with the chain y^(2^j) computed once.
pub fn lambda_of(lam: &[F], y: F) -> F {
    let mut sq = [F::ZERO; 128];
    sq[0] = y;
    for j in 1..128 {
        sq[j] = sq[j - 1] * sq[j - 1];
    }
    let mut a = F::ZERO;
    for k in 0..128 {
        if !lam[k].is_zero() {
            a += lam[k] * sq[(128 - k) % 128];
        }
    }
    a
}

/// The dense reference kernel by the NAIVE definition (no conjugate-point identity).
pub struct LinkDense {
    pub spec: LinkSpec,
}
impl LinkDense {
    fn cell(&self, p: &Params, lane: usize, row: usize) -> F {
        let l0 = &p.levels[0];
        let (x0, mu) = (l0.x(), l0.mu);
        let (top, low) = (row >> x0, row & ((1 << x0) - 1));
        let mut tot = F::ZERO;
        for c in &self.spec.claims {
            let lane_w = eq_lsb(&c.x[..mu], lane);
            let row_w = eq_lsb(&c.x[mu..mu + x0], low) * eq_lsb(&c.x[mu + x0..], top);
            tot += lambda_of(&c.lam, lane_w * row_w);
        }
        tot
    }
}
impl Level0Kernel for LinkDense {
    fn folded(&self, p: &Params, w: &[F]) -> Vec<F> {
        let l0 = &p.levels[0];
        self.spec.check(p);
        let mut out = vec![F::ZERO; l0.k()];
        for r in 0..l0.b {
            for lane in 0..l0.m() {
                out[r] += w[lane] * self.cell(p, lane, r);
            }
        }
        for i in 0..l0.c {
            for lane in 0..l0.m() {
                out[l0.carried_start() + i] += w[lane] * self.spec.carried[i * l0.m() + lane];
            }
        }
        out
    }
    fn dense(&self, p: &Params) -> Vec<Vec<F>> {
        let l0 = &p.levels[0];
        (0..l0.m())
            .map(|lane| {
                let mut col = vec![F::ZERO; l0.k()];
                for r in 0..l0.b {
                    col[r] = self.cell(p, lane, r);
                }
                for i in 0..l0.c {
                    col[l0.carried_start() + i] = self.spec.carried[i * l0.m() + lane];
                }
                col
            })
            .collect()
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
    /// LD: OOD functionals `(z, xi)` added at the last switch whose NON-BODY part (rows `[B, K)` of the next level: carried rows,
    /// pads, slack) is applied after that level's fold (the body part is a `Term`)
    pending_ood: Vec<(Vec<F>, F)>,
}

impl FactoredEngine {
    pub fn new(spec: LinkSpec) -> Self {
        Self { spec, terms: Vec::new(), rest: Vec::new(), stats: Stats::default(), pending_ood: Vec::new() }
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
            // LD: OOD functionals of the switch into this level, on the non-body rows, folded over the columns
            for (z, xi) in std::mem::take(&mut self.pending_ood) {
                let (nr, nmu) = p.ood_vars(s);
                assert_eq!((nmu, z.len()), (mu, nr + mu));
                let mut colf = xi;
                for t in 0..mu {
                    let th = thetas[mu - 1 - t];
                    colf *= (F::ONE + th) * (F::ONE + z[nr + t]) + th * z[nr + t];
                }
                // only the rows [B, K) are needed: eq(z_row, r) directly, nr multiplications per row
                for r in lv.b..lv.k() {
                    let e = (0..nr).fold(F::ONE, |acc, j| acc * if (r >> j) & 1 == 1 { z[j] } else { F::ONE + z[j] });
                    self.rest[r - lv.b] += colf * e;
                }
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

    fn add_ood(&mut self, p: &Params, s: usize, z: &[F], xi: F) -> Result<(), VerifyError> {
        // body part as one term on level s's index i = top 2^x + col 2^sh + low (row r = top 2^sh + low of level s+1, column col):
        // eq(z_row, r) eq(z_col, col) = tau[top] * prod_{t<sh} eqbit(z_row[t], low_t) * prod_{t<mu} eqbit(z_col[t], col_t)
        let _fg = span("factored: ood");
        let (lv, nx) = (&p.levels[s], &p.levels[s + 1]);
        let (nr, mu) = p.ood_vars(s + 1);
        if z.len() != nr + mu { return Err(VerifyError::Shape("ood point")); }
        let x = lv.x();
        let sh = x - nx.mu;
        assert!(nr >= sh + top_bits((lv.b >> x) - 1));
        let t_cnt = lv.b >> x;
        let bits: Vec<[F; 2]> = (0..x).map(|t| { let v = if t < sh { z[t] } else { z[nr + t - sh] }; [F::ONE + v, v] }).collect();
        let tau: Vec<F> = (0..t_cnt).map(|top| (0..nr - sh).fold(F::ONE, |a, j| { let v = z[sh + j]; a * if (top >> j) & 1 == 1 { v } else { F::ONE + v } })).collect();
        self.terms.push(Term { phi: xi, tau, bits });
        self.pending_ood.push((z.to_vec(), xi));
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

/// ENTRY POINT 3 (single pass): as `verify_factored` but on the wire bytes of the opening part (from the first fold message to the end,
/// after the level-0 roots, the front cells, the W2 root and `z_sq`, which the front-end parser consumes). Verifies while parsing.
pub fn verify_factored_bytes<C: flock_core::challenger::Challenger>(p: &Params, mu: F, sigma2: &[F], spec: &LinkSpec, w1_roots: &[flock_core::merkle::Hash], w2_roots: &[flock_core::merkle::Hash], opening: &[u8], ch: &mut C) -> Result<(), VerifyError> {
    let mut e = FactoredEngine::new(spec.clone());
    crate::qverify_fold::verify_bytes_with_engine(p, mu, sigma2, &mut e, w1_roots, w2_roots, opening, ch)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::qverify_fold::*;
    use crate::qverify_ref::{Cheat, Instance, Rng, Witness, make_instance, prove};
    use std::sync::Arc;

    pub fn random_spec(p: &Params, r: &mut Rng) -> LinkSpec {
        let l0 = &p.levels[0];
        let t_cnt = l0.b >> l0.x();
        let k_bits = if t_cnt == 1 { 0 } else { 2 };
        let n = l0.mu + l0.x() + k_bits;
        LinkSpec { claims: (0..2).map(|_| LinkClaim { x: r.vec(n), lam: r.vec(128) }).collect(), k_bits, carried: r.vec(l0.c * l0.m()) }
    }

    fn all_params() -> Vec<Params> {
        vec![Params::reduced_a(), Params::reduced_b(), Params::reduced_c(), Params::reduced_d()]
    }

    /// (1) The conjugate-point identity: Lambda(eq(x, cell)) = sum_k lam_k eq(Frob^-k(x), cell), checked through the whole pipeline by
    /// driving the dense and the factored engine with the SAME random fold challenges and the SAME random query points and weights.
    #[test]
    fn factored_equals_dense_through_all_levels() {
        for p in all_params() {
            for seed in 1..=3u64 {
                let mut r = Rng(seed * 77 + p.levels[0].b as u64);
                let spec = random_spec(&p, &mut r);
                let ctx = basis_ctx_for(&p);
                let mut dense = DenseEngine::new(Arc::new(LinkDense { spec: spec.clone() }));
                let mut fact = FactoredEngine::new(spec);
                for s in 0..p.s() {
                    let th = r.vec(p.levels[s].mu);
                    dense.fold_level(&p, &ctx, s, &th).unwrap();
                    fact.fold_level(&p, &ctx, s, &th).unwrap();
                    if s + 1 < p.s() {
                        let nq = 1 + (r.u64() % 6) as usize;
                        let qs: Vec<(F, F)> = (0..nq).map(|_| (r.f(), r.f())).collect();
                        dense.switch(&p, &ctx, s, &qs).unwrap();
                        fact.switch(&p, &ctx, s, &qs).unwrap();
                    }
                }
                assert_eq!(dense.terminal(&p, &ctx).unwrap(), fact.terminal(&p, &ctx).unwrap(), "{} seed {seed}", p.name);
            }
        }
    }

    fn instance_with(p: &Params, spec: &LinkSpec, seed: u64) -> Instance {
        let base = make_instance(p, seed);
        let dk = LinkDense { spec: spec.clone() };
        let dense = dk.dense(p);
        let mut mu = crate::qverify_code::dot(&base.stmt.sigma2, &base.wit.f2);
        for c in 0..p.levels[0].m() {
            mu += crate::qverify_code::dot(&dense[c], &base.wit.cols0[c]);
        }
        Instance { stmt: Statement { mu, kernel0: Arc::new(dk), sigma2: base.stmt.sigma2.clone() }, wit: Witness { cols0: base.wit.cols0.clone(), f2: base.wit.f2.clone() } }
    }

    /// (2) Honest proofs by the reference prover (dense kernel) are accepted by BOTH engines; the same tamperings as the dense suite reject.
    #[test]
    fn both_engines_accept_honest_and_reject_tampering() {
        for p in all_params() {
            let mut r = Rng(5 + p.levels[0].b as u64);
            let spec = random_spec(&p, &mut r);
            let inst = instance_with(&p, &spec, 9);
            let good = prove(&p, &inst, 3, Cheat::None);
            let fverify = |mu: F, s2: &[F], pr: &crate::qverify_proof::Proof| {
                let mut e = FactoredEngine::new(spec.clone());
                let mut ch = crate::qverify_transcript::new_challenger();
                absorb_front(&mut ch, mu, pr);
                verify_with_engine(&p, mu, s2, &mut e, pr, &mut ch)
            };
            assert_eq!(verify(&p, &inst.stmt, &good), Ok(()), "{} dense", p.name);
            assert_eq!(fverify(inst.stmt.mu, &inst.stmt.sigma2, &good), Ok(()), "{} factored", p.name);
            // verify-while-parsing on the wire bytes: accepts honest, rejects truncation, trailing bytes and bit flips
            {
                let wire = good.to_bytes();
                let pre = 32 * good.w1_roots.len() + 16 * good.front_cells.len() + 32 * good.w2_roots.len();
                let bverify = |bytes: &[u8]| {
                    let mut e = FactoredEngine::new(spec.clone());
                    let mut ch = crate::qverify_transcript::new_challenger();
                    absorb_front(&mut ch, inst.stmt.mu, &good);
                    verify_bytes_with_engine(&p, inst.stmt.mu, &inst.stmt.sigma2, &mut e, &good.w1_roots, &good.w2_roots, bytes, &mut ch)
                };
                assert_eq!(bverify(&wire[pre..]), Ok(()), "{} bytes", p.name);
                assert!(matches!(bverify(&wire[pre..wire.len() - 1]), Err(VerifyError::Shape(_))));
                let mut longer = wire[pre..].to_vec();
                longer.push(0);
                assert_eq!(bverify(&longer), Err(VerifyError::Shape("trailing bytes")));
                let mut rr = Rng(99);
                for _ in 0..40 {
                    let mut b = wire[pre..].to_vec();
                    let off = (rr.u64() as usize) % b.len();
                    b[off] ^= 1 << (rr.u64() % 8);
                    assert!(bverify(&b).is_err(), "{} flip at {off} accepted", p.name);
                }
            }
            // tamperings (each must reject under the factored engine, with the same error class as the dense engine)
            let mut muts: Vec<Box<dyn Fn(&mut crate::qverify_proof::Proof)>> = vec![
                Box::new(|x| x.open[0].cells[0] += F::ONE),
                Box::new(|x| x.open[0].siblings[0][0] ^= 1),
                Box::new(|x| x.open[1].salts[0][0] ^= 1),
                Box::new(|x| x.folds[0][0][0] += F::ONE),
                Box::new(|x| x.nonces[0] = x.nonces[0].wrapping_add(1)),
                Box::new(|x| x.u_a[1] += F::ONE),
                Box::new(|x| x.mu_prime += F::ONE),
                Box::new(|x| { let o = x.open.len() - 1; let m = x.open[o].cells.len(); x.open[o].cells[m - 1] += F::ONE }), // merged G_a lane
                Box::new(|x| x.w2_open.siblings[0][1] ^= 1),
            ];
            let kappa = p.w2.kappa;
            muts.push(Box::new(move |x| x.u2[kappa] += F::ONE));
            for (i, f) in muts.iter().enumerate() {
                let mut bad = good.clone();
                f(&mut bad);
                let (a, b) = (verify(&p, &inst.stmt, &bad), fverify(inst.stmt.mu, &inst.stmt.sigma2, &bad));
                assert!(b.is_err(), "{} tamper {i} accepted by the factored engine", p.name);
                assert_eq!(a, b, "{} tamper {i}: engines disagree", p.name);
            }
            // wrong claim, wrong sigma2, wrong link coefficient (a different kernel) and a cheating prover
            assert!(fverify(inst.stmt.mu + F::ONE, &inst.stmt.sigma2, &good).is_err());
            let mut s2 = inst.stmt.sigma2.clone();
            s2[kappa] += F::ONE;
            assert!(fverify(inst.stmt.mu, &s2, &good).is_err());
            let mut spec2 = spec.clone();
            spec2.claims[1].lam[7] += F::ONE;
            let mut e = FactoredEngine::new(spec2);
            let mut ch = crate::qverify_transcript::new_challenger();
            absorb_front(&mut ch, inst.stmt.mu, &good);
            assert!(verify_with_engine(&p, inst.stmt.mu, &inst.stmt.sigma2, &mut e, &good, &mut ch).is_err(), "{} wrong lam", p.name);
            let mut spec3 = spec.clone();
            spec3.carried[0] += F::ONE;
            let mut e = FactoredEngine::new(spec3);
            let mut ch = crate::qverify_transcript::new_challenger();
            absorb_front(&mut ch, inst.stmt.mu, &good);
            assert!(verify_with_engine(&p, inst.stmt.mu, &inst.stmt.sigma2, &mut e, &good, &mut ch).is_err(), "{} wrong carried", p.name);
            let mut spec4 = spec.clone();
            spec4.claims[0].x[0] += F::ONE;
            let mut e = FactoredEngine::new(spec4);
            let mut ch = crate::qverify_transcript::new_challenger();
            absorb_front(&mut ch, inst.stmt.mu, &good);
            assert!(verify_with_engine(&p, inst.stmt.mu, &inst.stmt.sigma2, &mut e, &good, &mut ch).is_err(), "{} wrong point", p.name);
            for s in 0..p.s() - 1 {
                let bad = prove(&p, &inst, 3, Cheat::BadFold { stage: s });
                assert_eq!(fverify(inst.stmt.mu, &inst.stmt.sigma2, &bad), Err(VerifyError::TerminalKernel), "{} bad fold {s}", p.name);
            }
        }
    }

    #[test]
    fn front_entry_point_places_coins_column_major() {
        let p = Params::design_q();
        let coins: Vec<F> = (0..163).map(|t| F { lo: t as u64 + 1, hi: 0 }).collect();
        let n = 7 + 18 + 2 - 0;
        let x: Vec<F> = (0..n - 0).map(|j| F { lo: j as u64 + 3, hi: 0 }).collect();
        let lam = vec![F::ONE; 128];
        let sp = link_spec_from_front(&p, &x[..25], &x[..25], &lam, &lam, &coins);
        let (c0, m0) = (6, 32);
        assert_eq!(sp.carried[2 * m0 + 5], coins[5 * c0 + 2]); // coin 32: lane 5, row 2
        assert_eq!(sp.carried[(162 % c0) * m0 + 162 / c0], coins[162]);
        assert_eq!(sp.carried.iter().filter(|v| !v.is_zero()).count(), 163);
        assert_eq!(sigma2_from_aux(&p, &vec![F::ONE; 129]).iter().filter(|v| !v.is_zero()).count(), 129);
    }

    #[test]
    fn lambda_chain_matches_frob_inv() {
        let mut r = Rng(3);
        let lam = r.vec(128);
        let y = r.f();
        let naive = (0..128).fold(F::ZERO, |a, k| a + lam[k] * frob_inv(y, k));
        assert_eq!(naive, lambda_of(&lam, y));
        // F2-linear
        let z = r.f();
        assert_eq!(lambda_of(&lam, y + z), lambda_of(&lam, y) + lambda_of(&lam, z));
    }
}
