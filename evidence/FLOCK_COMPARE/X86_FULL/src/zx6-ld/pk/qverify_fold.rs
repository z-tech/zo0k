//! qverify: the VERIFIER side of Design Q's opening: masked fold sumcheck over the column bits, fold-consistency between levels
//! (switch rounds), Merkle/forest checks of the opened rows, proof-of-work, and the blinded terminal. This follows SPEC v3.4 section
//! 5 / 7.2 (`evidence/G03/SPEC.md`: LAY-DP, masked fold stages, switch, blinded terminal) with Design Q's level shapes.
//!
//! STATUS: UNPROVED prototype, written against SPEC 7.2 because `DESIGN_Q/protocol/{PROTOCOL_Q,INTERFACES}.md` do not exist yet.
//! SCOPE: the back end only (from the initial claim `mu = <sigma1, W1> + <sigma2, f2>` to the terminal). The front end (zero-check,
//! lincheck, the hidden product gadget, the derivation of `sigma1`, `sigma2`, `mu` from the public statement) is NOT here: it enters as
//! the `Statement`. Level-0 kernel: only its lane fold over K_0 rows is built (`Level0Kernel::folded`, INTERFACES 5.1); the query
//! terms `sum zeta Bas(Q)` of the switches are still added DENSELY (K_s cells per distinct query): correct, not yet the factored form
//! of SPEC 12.4 / INTERFACES 5.1 step 4, so the full-size verifier is not run.
use crate::qverify_code::{BasisCtx, Domain, F, dot, prof::span};
use crate::qverify_merkle::verify_forest;
use crate::qverify_params::{LevelShape, Params};
use crate::qverify_proof::{Opening, Proof};
use crate::qverify_transcript::{check_pow, draw_queries, draw_zetas, new_challenger};
use flock_core::challenger::Challenger;
use std::borrow::Cow;
use flock_core::merkle::Hash;

/// The level-0 kernel `sigma1` as the verifier uses it (INTERFACES 5.1): never a dense `3 * 2^23`-cell object. After the five lane
/// challenges the verifier needs only `folded` = the lane-folded kernel on the `K_0` rows of level 0 (body rows: MATERIALISED, `3 * 2^18`
/// values, because the link kernel is F2-linear and not a K-tensor; carried rows: lane fold of the explicit coin coefficients; pad
/// rows and unused rows: zero). `dense` (m_0 columns of K_0 cells) is for the reference prover and tests only.
pub trait Level0Kernel: Send + Sync {
    fn folded(&self, p: &Params, eqw_lane: &[F]) -> Vec<F>;
    fn dense(&self, p: &Params) -> Vec<Vec<F>>;
}

/// A plain dense kernel (columns of K_0 cells).
pub struct DenseKernel(pub Vec<Vec<F>>);
impl Level0Kernel for DenseKernel {
    fn folded(&self, _p: &Params, w: &[F]) -> Vec<F> {
        let k = self.0[0].len();
        (0..k).map(|e| (0..self.0.len()).fold(F::ZERO, |a, c| a + w[c] * self.0[c][e])).collect()
    }
    fn dense(&self, _p: &Params) -> Vec<Vec<F>> { self.0.clone() }
}

/// Frob^-k(x) = x^(2^(128-k)) (k = 0 is the identity).
pub fn frob_inv(x: F, k: usize) -> F {
    let mut y = x;
    for _ in 0..(128 - k) % 128 {
        y = y * y;
    }
    y
}

/// Toy of the real link kernel: body cell `(lane, R)` has `sigma1 = Lambda(eq(x_lane, lane) * e[R])` with the F2-linear (not K-linear)
/// `Lambda(X) = sum_k lam_k Frob^-k(X)`; carried rows hold explicit per-lane coefficients; pads are zero.
/// `e[R]` stands for `sum_iota eq(x_i, i) eq(x_k, k')`-type row weights.
#[derive(Clone)]
pub struct LinkKernel {
    pub lam: Vec<(usize, F)>,
    pub x_lane: Vec<F>,
    pub e: Vec<F>,
    /// coins[lane][i], i < C_0
    pub coins: Vec<Vec<F>>,
}
impl LinkKernel {
    fn lambda(&self, x: F) -> F {
        self.lam.iter().fold(F::ZERO, |a, &(k, l)| a + l * frob_inv(x, k))
    }
}
impl Level0Kernel for LinkKernel {
    fn folded(&self, p: &Params, w: &[F]) -> Vec<F> {
        let l0 = &p.levels[0];
        let eql = eq_weights(&self.x_lane);
        let mut out = vec![F::ZERO; l0.k()];
        for r in 0..l0.b {
            for lane in 0..l0.m() {
                out[r] += w[lane] * self.lambda(eql[lane] * self.e[r]);
            }
        }
        for i in 0..l0.c {
            for lane in 0..l0.m() {
                out[l0.carried_start() + i] += w[lane] * self.coins[lane][i];
            }
        }
        out
    }
    fn dense(&self, p: &Params) -> Vec<Vec<F>> {
        let l0 = &p.levels[0];
        let eql = eq_weights(&self.x_lane);
        (0..l0.m())
            .map(|lane| {
                let mut col = vec![F::ZERO; l0.k()];
                for r in 0..l0.b {
                    col[r] = self.lambda(eql[lane] * self.e[r]);
                }
                for i in 0..l0.c {
                    col[l0.carried_start() + i] = self.coins[lane][i];
                }
                col
            })
            .collect()
    }
}

/// What the front end hands to the back end.
#[derive(Clone)]
pub struct Statement {
    /// initial claim `mu = <sigma1, W1 columns> + <sigma2, f2>`
    pub mu: F,
    pub kernel0: std::sync::Arc<dyn Level0Kernel>,
    /// kernel on W2's coefficient vector (length K2); zero on the pads and the fold-mask cells (INV-1), the front end's values on
    /// the 129 aux cells
    pub sigma2: Vec<F>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum VerifyError {
    Shape(&'static str),
    Pow { round: usize },
    Merkle { what: &'static str, level: usize },
    TerminalKernel,
    TerminalLevelRows,
    TerminalW2,
    /// LD: fold-grinding nonce of round `round` of level `level` fails its target
    FoldPow { level: usize, round: usize },
    /// LD: grinding nonce before gamma fails its target
    GammaPow,
}

// ---------------------------------------------------------------- algebra shared with the reference prover

/// Tensor weights of folding `thetas.len()` column bits, top bit first: column `c` gets prod_j (bit_j(c) ? θ_j : 1 + θ_j).
/// (`fold_θ(cols)[i] = cols[i] + θ (cols[i] + cols[i + m/2])`, SPEC section 5.)
pub fn eq_weights(thetas: &[F]) -> Vec<F> {
    let mut w = vec![F::ONE];
    for &t in thetas {
        let mut n = Vec::with_capacity(w.len() * 2);
        for &x in &w {
            n.push(x * (F::ONE + t));
            n.push(x * t);
        }
        w = n;
    }
    w
}

/// LD: `eq(z, r) = prod_j (bit_j(r) ? z_j : 1 + z_j)` for `r < len`, bits LOW FIRST (`len <= 2^z.len()`).
pub fn eq_lsb_table(z: &[F], len: usize) -> Vec<F> {
    assert!(len <= 1usize << z.len());
    let mut w = vec![F::ONE];
    for &zj in z {
        let n = w.len();
        let mut nw = vec![F::ZERO; 2 * n];
        for i in 0..n {
            nw[i] = w[i] * (F::ONE + zj);
            nw[n + i] = w[i] * zj;
        }
        w = nw;
    }
    w.truncate(len);
    w
}

/// LD: the OOD functional on the message of level `s1` (`K x m`, LAY-DP layout): `E[r][c] = eq(z_row, r) eq(z_col, c)`, with
/// `z = z_row (ceil log2 K coordinates) || z_col (mu coordinates)`. Returns the row and column factors.
pub fn ood_factors(p: &Params, s1: usize, z: &[F]) -> (Vec<F>, Vec<F>) {
    let (nr, mu) = p.ood_vars(s1);
    assert_eq!(z.len(), nr + mu);
    (eq_lsb_table(&z[..nr], p.levels[s1].k()), eq_lsb_table(&z[nr..], 1 << mu))
}

/// One fold round on columns (top bit): `m` columns become `m/2`.
pub fn fold_cols(cols: &[Vec<F>], theta: F) -> Vec<Vec<F>> {
    let h = cols.len() / 2;
    (0..h).map(|i| cols[i].iter().zip(&cols[i + h]).map(|(&a, &b)| a + theta * (a + b)).collect()).collect()
}

/// Reshape map and layout (INTERFACES 6; replaces SPEC 3.3's `body_c = v[c B_s, (c+1) B_s)`). With `B_prev = top_count * 2^x`
/// (`top_count` odd: 3 at the real levels) and `m = 2^mu` columns, body index `i = top 2^x + col 2^(x-mu) + low` goes to column `col`,
/// row `top 2^(x-mu) + low`; the rest `v[B_prev + e]` goes to column `e div C`, row `carried_start + (e mod C)`; fresh `pads` (or zeros: the
/// kernel) at `pad_start`; every other row is zero. For a power-of-two body (top_count 1) this is SPEC's map.
pub fn lay_dp(prev: &LevelShape, next: &LevelShape, v: &[F], pads: Option<&[Vec<F>]>) -> Vec<Vec<F>> {
    assert_eq!(v.len(), prev.k());
    let m = next.m();
    assert_eq!(m * next.b, prev.b, "m_(s+1) B_(s+1) must equal B_s");
    let x = prev.x();
    assert!(x >= next.mu);
    let sh = x - next.mu;
    let mut cols = vec![vec![F::ZERO; next.k()]; m];
    for i in 0..prev.b {
        let top = i >> x;
        let r = i & ((1 << x) - 1);
        let (col, low) = (r >> sh, r & ((1 << sh) - 1));
        cols[col][(top << sh) | low] = v[i];
    }
    let rest = &v[prev.b..];
    assert!(rest.len() <= m * next.c);
    for (e, &val) in rest.iter().enumerate() {
        cols[e / next.c][next.carried_start() + e % next.c] = val;
    }
    if let Some(p) = pads {
        for c in 0..m {
            cols[c][next.pad_start()..next.pad_start() + next.kappa].copy_from_slice(&p[c]);
        }
    }
    cols
}

/// The stage mask `M_s(X) = tail + sum_j s_j(X_j) prod_{l>j} X_l` for the 2μ coins
/// `(m_1, m_{2,1}, m_{2,2}, ..., m_{μ,1}, m_{μ,2}, tail)`; `s_1(Y) = m_1 (Y^2 + Y)`, `s_j(Y) = m_{j,1} Y + m_{j,2} Y^2`.
pub fn mask_eval(coins: &[F], x: &[F]) -> F {
    let mu = x.len();
    assert_eq!(coins.len(), 2 * mu);
    let mut tot = coins[2 * mu - 1];
    for j in 1..=mu {
        let y = x[j - 1];
        let sj = if j == 1 { coins[0] * (y * y + y) } else { coins[2 * (j - 1) - 1] * y + coins[2 * (j - 1)] * y * y };
        let mut p = F::ONE;
        for l in j + 1..=mu {
            p *= x[l - 1];
        }
        tot += sj * p;
    }
    tot
}

/// Coefficients `c` with `M_s(θ) = <c, coins>` (SPEC section 5: the sigma2 update on the mask cells).
pub fn mask_coeffs(thetas: &[F]) -> Vec<F> {
    let mu = thetas.len();
    let tail_prod = |j: usize| { let mut p = F::ONE; for l in j + 1..=mu { p *= thetas[l - 1]; } p };
    let mut c = vec![F::ZERO; 2 * mu];
    for j in 1..=mu {
        let t = thetas[j - 1];
        let p = tail_prod(j);
        if j == 1 {
            c[0] = (t * t + t) * p;
        } else {
            c[2 * (j - 1) - 1] = t * p;
            c[2 * (j - 1)] = t * t * p;
        }
    }
    c[2 * mu - 1] = F::ONE;
    c
}

/// `sigma2 := (prod θ) sigma2 + coeff(M_s(θ))` on the mask cells of stage `s`.
pub fn sigma2_update(p: &Params, s: usize, sigma2: &mut [F], thetas: &[F]) {
    let prod = thetas.iter().fold(F::ONE, |a, &t| a * t);
    for x in sigma2.iter_mut() {
        *x = *x * prod;
    }
    let off = p.mask_offset(s);
    for (i, c) in mask_coeffs(thetas).into_iter().enumerate() {
        sigma2[off + i] += c;
    }
}

/// TEST-ONLY transcript prefix (INTERFACES 0.3 section 0, row 1: in the integrated flow the front end owns the transcript up to
/// `eta'`, `mu` is not absorbed, and the opening starts with the first level-0 fold message).
pub fn absorb_front<C: Challenger>(ch: &mut C, mu: F, proof: &Proof) {
    ch.observe_label(b"qverify-front");
    absorb_roots(ch, &proof.w1_roots);
    absorb_roots(ch, &proof.w2_roots);
    ch.observe_f128_slice(&proof.front_cells);
    ch.observe_f128(mu);
}

pub fn absorb_roots<C: Challenger>(ch: &mut C, roots: &[Hash]) {
    for r in roots {
        ch.observe_bytes(r);
    }
}

// ---------------------------------------------------------------- verifier

/// Merkle check of an opening of `pos` (distinct, ascending) of a `cpr`-cells-per-row oracle.
pub fn rows_ok(dom: &Domain, roots: &[Hash], pos: &[usize], cpr: usize, op: &Opening) -> bool {
    if op.cells.len() != pos.len() * cpr || op.salts.len() != pos.len() {
        return false;
    }
    let g = span("merkle: leaf hashes");
    let refs: Vec<&[F]> = (0..pos.len()).map(|i| &op.cells[i * cpr..(i + 1) * cpr]).collect();
    let lh = crate::qverify_merkle::leaf_hashes_batched(&refs, &op.salts);
    drop(g);
    let _g = span("merkle: paths");
    verify_forest(dom, roots, pos, &lh, &op.siblings)
}

/// z for each distinct position: `<eqw, row>` (the folded read row).
fn folded_rows(eqw: &[F], op: &Opening, n: usize) -> Vec<F> {
    (0..n).map(|i| dot(eqw, &op.cells[i * eqw.len()..(i + 1) * eqw.len()])).collect()
}

/// Per-distinct-position weights `sum of ζ over the draws that hit it`.
fn merge_zetas(draws: &[usize], distinct: &[usize], zetas: &[F]) -> Vec<F> {
    let mut w = vec![F::ZERO; distinct.len()];
    for (d, z) in draws.iter().zip(zetas) {
        w[distinct.binary_search(d).unwrap()] += *z;
    }
    w
}

pub fn basis_ctx_for(p: &Params) -> BasisCtx {
    let dim = p.levels.iter().map(|l| l.domain.d).chain([p.w2.domain.d]).max().unwrap();
    BasisCtx::new(dim)
}

pub fn verify(p: &Params, stmt: &Statement, proof: &Proof) -> Result<(), VerifyError> {
    let mut ch = new_challenger();
    absorb_front(&mut ch, stmt.mu, proof);
    verify_with_challenger(p, stmt, proof, &mut ch)
}

/// The kernel side of the verifier, level by level. Two implementations: `DenseEngine` (this file; the reference, uses a
/// `Level0Kernel` and adds the query terms densely) and `qverify_factored::FactoredEngine` (INTERFACES 0.4 5.1: no vector indexed by
/// body rows of levels 0..S-2 is ever built).
pub trait KernelEngine {
    /// After the fold challenges `thetas` (mu_s of them, theta_1 first) of level `s` are known: level 0 folds the 32 lanes, level `s > 0`
    /// folds the columns of the kernel left by `switch(s-1)`.
    fn fold_level(&mut self, p: &Params, ctx: &BasisCtx, s: usize, thetas: &[F]) -> Result<(), VerifyError>;
    /// Switch after level `s < S-1`: add `sum_q w_q Bas_s(P_q)` for the queried field points `P_q` (repeats merged, weights summed) and
    /// reshape to level `s+1`.
    fn switch(&mut self, p: &Params, ctx: &BasisCtx, s: usize, queries: &[(F, F)]) -> Result<(), VerifyError>;
    /// The folded kernel `k'` of the last level (length `K_{S-1}`), after its `fold_level`.
    fn terminal(&mut self, p: &Params, ctx: &BasisCtx) -> Result<Vec<F>, VerifyError>;
    /// LD: after `switch(s)`, add `xi * E_z` (the OOD functional on the message of level `s+1`, `ood_factors`) to the kernel.
    fn add_ood(&mut self, p: &Params, s: usize, z: &[F], xi: F) -> Result<(), VerifyError>;
}

pub struct DenseEngine {
    pub kernel0: std::sync::Arc<dyn Level0Kernel>,
    k: Vec<Vec<F>>,
    kp: Vec<F>,
}
impl DenseEngine {
    pub fn new(kernel0: std::sync::Arc<dyn Level0Kernel>) -> Self { Self { kernel0, k: Vec::new(), kp: Vec::new() } }
}
impl KernelEngine for DenseEngine {
    fn fold_level(&mut self, p: &Params, _ctx: &BasisCtx, s: usize, thetas: &[F]) -> Result<(), VerifyError> {
        if s == 0 {
            self.kp = self.kernel0.folded(p, &eq_weights(thetas));
            if self.kp.len() != p.levels[0].k() {
                return Err(VerifyError::Shape("level-0 kernel length"));
            }
        } else {
            for &th in thetas {
                self.k = fold_cols(&self.k, th);
            }
            self.kp = self.k[0].clone();
        }
        Ok(())
    }
    fn switch(&mut self, p: &Params, ctx: &BasisCtx, s: usize, queries: &[(F, F)]) -> Result<(), VerifyError> {
        let lv = &p.levels[s];
        let mut kk = self.kp.clone();
        for &(pt, w) in queries {
            for (e, x) in ctx.bas(lv.k(), pt).iter().enumerate() {
                kk[e] += w * *x;
            }
        }
        self.k = lay_dp(lv, &p.levels[s + 1], &kk, None);
        Ok(())
    }
    fn terminal(&mut self, _p: &Params, _ctx: &BasisCtx) -> Result<Vec<F>, VerifyError> { Ok(self.kp.clone()) }
    fn add_ood(&mut self, p: &Params, s: usize, z: &[F], xi: F) -> Result<(), VerifyError> {
        let (er, ec) = ood_factors(p, s + 1, z);
        for (c, col) in self.k.iter_mut().enumerate() {
            let w = xi * ec[c];
            for (r, x) in col.iter_mut().enumerate() {
                *x += w * er[r];
            }
        }
        Ok(())
    }
}

/// `ch` must carry the transcript up to and including the front end (`absorb_front` for this crate's standalone tests).
pub fn verify_with_challenger<C: Challenger>(p: &Params, stmt: &Statement, proof: &Proof, ch: &mut C) -> Result<(), VerifyError> {
    let mut eng = DenseEngine::new(stmt.kernel0.clone());
    verify_with_engine(p, stmt.mu, &stmt.sigma2, &mut eng, proof, ch)
}

/// Where the verifier gets the proof's opening part from, in wire order (INTERFACES 4 / `qverify_proof` doc). Lets one verifier core run
/// on a parsed `Proof` (`StructSource`) or verify WHILE PARSING bytes (`ByteSource`): the lengths of the openings depend on the queries,
/// which the verifier derives anyway, so no second replay of the transcript is needed.
pub trait ProofSource {
    fn fold(&mut self, s: usize, j: usize) -> Result<[F; 2], VerifyError>;
    fn next_roots(&mut self, s: usize, count: usize) -> Result<Vec<Hash>, VerifyError>;
    fn nonce(&mut self, s: usize) -> Result<u64, VerifyError>;
    /// opening of O_s at the distinct sorted positions `pos` (a forest `dom`, `cpr` cells per row). At the last level (s = S-1) the
    /// caller passes `cpr = m+1`: the m data lanes then the merged G_a blinder lane.
    fn open_level<'a>(&'a mut self, s: usize, dom: &Domain, pos: &[usize], cpr: usize) -> Result<Cow<'a, Opening>, VerifyError>;
    fn mu_prime(&mut self) -> Result<F, VerifyError>;
    fn u_a(&mut self, len: usize) -> Result<Vec<F>, VerifyError>;
    fn u2(&mut self, len: usize) -> Result<Vec<F>, VerifyError>;
    /// opening of W2 at the distinct sorted positions `pos`: 2 cells per row, the W2 cell then the merged G2 blinder cell.
    fn open_w2<'a>(&'a mut self, dom: &Domain, pos: &[usize]) -> Result<Cow<'a, Opening>, VerifyError>;
    /// LD: fold-grinding nonce of round j of level s
    fn fold_nonce(&mut self, s: usize, j: usize) -> Result<u64, VerifyError>;
    /// LD: the `count` OOD answers of the switch s -> s+1
    fn ood(&mut self, s: usize, count: usize) -> Result<Vec<F>, VerifyError>;
    /// LD: grinding nonce before gamma
    fn gamma_nonce(&mut self) -> Result<u64, VerifyError>;
}

pub struct StructSource<'a>(pub &'a Proof);
impl<'a> ProofSource for StructSource<'a> {
    fn fold(&mut self, s: usize, j: usize) -> Result<[F; 2], VerifyError> { Ok(self.0.folds[s][j]) }
    fn next_roots(&mut self, s: usize, _c: usize) -> Result<Vec<Hash>, VerifyError> { Ok(self.0.next_roots[s].clone()) }
    fn nonce(&mut self, s: usize) -> Result<u64, VerifyError> { Ok(self.0.nonces[s]) }
    fn open_level<'b>(&'b mut self, s: usize, _d: &Domain, _p: &[usize], _c: usize) -> Result<Cow<'b, Opening>, VerifyError> { Ok(Cow::Borrowed(&self.0.open[s])) }
    fn mu_prime(&mut self) -> Result<F, VerifyError> { Ok(self.0.mu_prime) }
    fn u_a(&mut self, _l: usize) -> Result<Vec<F>, VerifyError> { Ok(self.0.u_a.clone()) }
    fn u2(&mut self, _l: usize) -> Result<Vec<F>, VerifyError> { Ok(self.0.u2.clone()) }
    fn open_w2<'b>(&'b mut self, _d: &Domain, _p: &[usize]) -> Result<Cow<'b, Opening>, VerifyError> { Ok(Cow::Borrowed(&self.0.w2_open)) }
    fn fold_nonce(&mut self, s: usize, j: usize) -> Result<u64, VerifyError> { self.0.fold_nonces.get(s).and_then(|v| v.get(j)).copied().ok_or(VerifyError::Shape("fold nonce")) }
    fn ood(&mut self, s: usize, count: usize) -> Result<Vec<F>, VerifyError> { match self.0.ood.get(s) { Some(v) if v.len() == count => Ok(v.clone()), _ => Err(VerifyError::Shape("ood answers")) } }
    fn gamma_nonce(&mut self) -> Result<u64, VerifyError> { self.0.gamma_nonce.first().copied().ok_or(VerifyError::Shape("gamma nonce")) }
}

/// Reads the opening part of the wire format (`Proof::to_bytes`, from the first fold message on) as the verifier asks for it.
pub struct ByteSource<'a> {
    b: &'a [u8],
    at: usize,
}
impl<'a> ByteSource<'a> {
    pub fn new(b: &'a [u8]) -> Self { Self { b, at: 0 } }
    pub fn consumed(&self) -> usize { self.at }
    pub fn finished(&self) -> bool { self.at == self.b.len() }
    fn take(&mut self, n: usize) -> Result<&'a [u8], VerifyError> {
        if self.at + n > self.b.len() {
            return Err(VerifyError::Shape("truncated proof"));
        }
        let r = &self.b[self.at..self.at + n];
        self.at += n;
        Ok(r)
    }
    fn cells(&mut self, n: usize) -> Result<Vec<F>, VerifyError> {
        let r = self.take(n * 16)?;
        Ok(r.chunks_exact(16).map(|c| F { lo: u64::from_le_bytes(c[..8].try_into().unwrap()), hi: u64::from_le_bytes(c[8..].try_into().unwrap()) }).collect())
    }
    fn hashes(&mut self, n: usize) -> Result<Vec<Hash>, VerifyError> {
        let r = self.take(n * 32)?;
        Ok(r.chunks_exact(32).map(|c| c.try_into().unwrap()).collect())
    }
    fn opening(&mut self, dom: &Domain, pos: &[usize], cpr: usize) -> Result<Opening, VerifyError> {
        let cells = self.cells(pos.len() * cpr)?;
        let sr = self.take(pos.len() * 16)?;
        let salts = sr.chunks_exact(16).map(|c| c.try_into().unwrap()).collect();
        let siblings = self.hashes(crate::qverify_merkle::forest_proof_len(dom, pos))?;
        Ok(Opening { cells, salts, siblings })
    }
}
impl<'a> ProofSource for ByteSource<'a> {
    fn fold(&mut self, _s: usize, _j: usize) -> Result<[F; 2], VerifyError> { let v = self.cells(2)?; Ok([v[0], v[1]]) }
    fn next_roots(&mut self, _s: usize, count: usize) -> Result<Vec<Hash>, VerifyError> { self.hashes(count) }
    fn nonce(&mut self, _s: usize) -> Result<u64, VerifyError> { Ok(u64::from_le_bytes(self.take(8)?.try_into().unwrap())) }
    fn open_level<'b>(&'b mut self, _s: usize, dom: &Domain, pos: &[usize], cpr: usize) -> Result<Cow<'b, Opening>, VerifyError> { Ok(Cow::Owned(self.opening(dom, pos, cpr)?)) }
    fn mu_prime(&mut self) -> Result<F, VerifyError> { Ok(self.cells(1)?[0]) }
    fn u_a(&mut self, len: usize) -> Result<Vec<F>, VerifyError> { self.cells(len) }
    fn u2(&mut self, len: usize) -> Result<Vec<F>, VerifyError> { self.cells(len) }
    fn open_w2<'b>(&'b mut self, dom: &Domain, pos: &[usize]) -> Result<Cow<'b, Opening>, VerifyError> { Ok(Cow::Owned(self.opening(dom, pos, 2)?)) }
    fn fold_nonce(&mut self, _s: usize, _j: usize) -> Result<u64, VerifyError> { Ok(u64::from_le_bytes(self.take(8)?.try_into().unwrap())) }
    fn ood(&mut self, _s: usize, count: usize) -> Result<Vec<F>, VerifyError> { self.cells(count) }
    fn gamma_nonce(&mut self) -> Result<u64, VerifyError> { Ok(u64::from_le_bytes(self.take(8)?.try_into().unwrap())) }
}

/// The verifier proper, generic in the kernel engine, on a parsed proof. `mu` and `sigma2` are INPUTS (INTERFACES 0.4 3.3: the integrated
/// verifier derives them with the front-end verifier).
pub fn verify_with_engine<C: Challenger, E: KernelEngine>(p: &Params, mu: F, sigma2_in: &[F], eng: &mut E, proof: &Proof, ch: &mut C) -> Result<(), VerifyError> {
    if !proof.shape_ok(p) {
        return Err(VerifyError::Shape("proof shape"));
    }
    if proof.w1_roots.len() != p.levels[0].domain.trees.len() || proof.w2_roots.len() != p.w2.domain.trees.len() {
        return Err(VerifyError::Shape("w roots"));
    }
    verify_core(p, mu, sigma2_in, eng, &mut StructSource(proof), &proof.w1_roots, &proof.w2_roots, ch)
}

/// Verify WHILE PARSING: `opening` is the wire bytes from the first fold message to the end (after the level-0 roots, front cells, W2
/// root and `z_sq`, which the front-end parser consumes). Lengths come from the verifier's own query draws; truncated or trailing
/// bytes are rejected. One pass over the transcript.
pub fn verify_bytes_with_engine<C: Challenger, E: KernelEngine>(p: &Params, mu: F, sigma2_in: &[F], eng: &mut E, w1_roots: &[Hash], w2_roots: &[Hash], opening: &[u8], ch: &mut C) -> Result<(), VerifyError> {
    if w1_roots.len() != p.levels[0].domain.trees.len() || w2_roots.len() != p.w2.domain.trees.len() {
        return Err(VerifyError::Shape("w roots"));
    }
    let mut src = ByteSource::new(opening);
    verify_core(p, mu, sigma2_in, eng, &mut src, w1_roots, w2_roots, ch)?;
    if !src.finished() {
        return Err(VerifyError::Shape("trailing bytes"));
    }
    Ok(())
}

pub fn verify_core<C: Challenger, E: KernelEngine, S: ProofSource>(p: &Params, mu: F, sigma2_in: &[F], eng: &mut E, src: &mut S, w1_roots: &[Hash], w2_roots: &[Hash], ch: &mut C) -> Result<(), VerifyError> {
    let s_n = p.s();
    if sigma2_in.len() != p.k2() {
        return Err(VerifyError::Shape("statement shape"));
    }
    let ctx = basis_ctx_for(p);
    let mut run = mu;
    let mut sigma2 = sigma2_in.to_vec();
    let mut roots_s: Vec<Hash> = w1_roots.to_vec();
    for s in 0..s_n {
        let lv = &p.levels[s];
        // ---- fold rounds
        let mut thetas = Vec::with_capacity(lv.mu);
        for j in 0..lv.mu {
            let [c0, c2] = src.fold(s, j)?;
            let _g = span("fold rounds (transcript)");
            ch.observe_f128_slice(&[c0, c2]);
            if p.fold_bits(s) > 0 {
                // LD: fold grinding immediately before the fold challenge it protects
                let nonce = src.fold_nonce(s, j)?;
                if !check_pow(ch, nonce, p.fold_bits(s)) {
                    return Err(VerifyError::FoldPow { level: s, round: j });
                }
            }
            let th = ch.sample_f128();
            let c1 = run + c2; // char 2: h(0) + h(1) = c1 + c2
            run = c0 + c1 * th + c2 * th * th;
            thetas.push(th);
        }
        { let _g = span("sigma2 update"); sigma2_update(p, s, &mut sigma2, &thetas); }
        { let _g = span("engine fold_level"); eng.fold_level(p, &ctx, s, &thetas)?; }
        let eqw = eq_weights(&thetas);
        if s + 1 < s_n {
            // ---- switch: commit O_{s+1}, proof-of-work, queries on O_s, fold consistency
            let next_roots = src.next_roots(s, p.levels[s + 1].domain.trees.len())?;
            if next_roots.len() != p.levels[s + 1].domain.trees.len() {
                return Err(VerifyError::Shape("next roots"));
            }
            absorb_roots(ch, &next_roots);
            // LD: OOD points for O_{s+1} drawn after its root; the prover's answers are absorbed before the query proof-of-work
            let n_ood = p.ood_at(s);
            let (nr, nmu) = if n_ood > 0 { p.ood_vars(s + 1) } else { (0, 0) };
            let ood_z: Vec<Vec<F>> = (0..n_ood).map(|_| ch.sample_f128_vec(nr + nmu)).collect();
            let ood_y = if n_ood > 0 { let y = src.ood(s, n_ood)?; ch.observe_f128_slice(&y); y } else { Vec::new() };
            let nonce = src.nonce(s)?;
            let _g = span("pow check");
            if !check_pow(ch, nonce, p.pow_bits[s]) {
                return Err(VerifyError::Pow { round: s });
            }
            drop(_g);
            let _g = span("draw queries+zetas");
            let (draws, distinct) = draw_queries(ch, lv.domain.n(), lv.t);
            let zetas = draw_zetas(ch, lv.t);
            let xis = if n_ood > 0 { ch.sample_f128_vec(n_ood) } else { Vec::new() };
            drop(_g);
            let op = src.open_level(s, &lv.domain, &distinct, lv.m())?;
            let _g = span("merkle level rows");
            if !rows_ok(&lv.domain, &roots_s, &distinct, lv.m(), &op) {
                return Err(VerifyError::Merkle { what: "level rows", level: s });
            }
            drop(_g);
            let z = folded_rows(&eqw, &op, distinct.len());
            let w = merge_zetas(&draws, &distinct, &zetas);
            let mut qs = Vec::with_capacity(distinct.len());
            for (i, &pos) in distinct.iter().enumerate() {
                run += w[i] * z[i];
                qs.push((lv.domain.point(pos), w[i]));
            }
            drop(op);
            for (xi, y) in xis.iter().zip(&ood_y) {
                run += *xi * *y;
            }
            let _g = span("engine switch");
            eng.switch(p, &ctx, s, &qs)?;
            for (z, xi) in ood_z.iter().zip(&xis) {
                eng.add_ood(p, s, z, *xi)?;
            }
            roots_s = next_roots;
        } else {
            // ---- blinded terminal (merged blinders, change (A): G_a is the last lane of O_{S-1}, G2 the second lane of W2; their
            // roots are O_{S-1}'s (roots_s) and W2's (w2_roots), already absorbed, so only mu' is absorbed here)
            let _g = span("engine terminal");
            let kp = eng.terminal(p, &ctx)?;
            drop(_g);
            let mu_prime = src.mu_prime()?;
            ch.observe_f128(mu_prime);
            if p.fold_bits(s) > 0 {
                // LD: the last level's grinding also protects gamma (the base-case MCA challenge)
                let nonce = src.gamma_nonce()?;
                if !check_pow(ch, nonce, p.fold_bits(s)) {
                    return Err(VerifyError::GammaPow);
                }
            }
            let gamma = ch.sample_f128();
            let u_a = src.u_a(p.n_s())?;
            let u2 = src.u2(p.k2())?;
            ch.observe_f128_slice(&u_a);
            ch.observe_f128_slice(&u2);
            let nonce = src.nonce(s)?;
            let _g = span("pow check");
            if !check_pow(ch, nonce, p.pow_bits[s]) {
                return Err(VerifyError::Pow { round: s });
            }
            drop(_g);
            let (_, q_dist) = draw_queries(ch, lv.domain.n(), lv.t);
            let (_, s2_dist) = draw_queries(ch, p.w2.domain.n(), p.w2.t);
            let _g = span("terminal: identity");
            // (1) main identity  <u_a, k'> + <u2, sigma2> = mu' + gamma * run
            if dot(&u_a, &kp) + dot(&u2, &sigma2) != mu_prime + gamma * run {
                return Err(VerifyError::TerminalKernel);
            }
            drop(_g);
            // (2) last-level rows: m data lanes then the merged G_a blinder lane, against O_{S-1}'s roots
            let m = lv.m();
            let op = src.open_level(s, &lv.domain, &q_dist, m + 1)?.into_owned();
            let _g = span("terminal: merkle (level|G_a)");
            if !rows_ok(&lv.domain, &roots_s, &q_dist, m + 1, &op) {
                return Err(VerifyError::Merkle { what: "level rows", level: s });
            }
            drop(_g);
            let _g = span("terminal: G_a encode checks");
            for (i, &pos) in q_dist.iter().enumerate() {
                let row = &op.cells[i * (m + 1)..(i + 1) * (m + 1)];
                let z = dot(&eqw, &row[..m]); // folded data read of the m data lanes
                if ctx.eval(&u_a, lv.domain.point(pos)) != row[m] + gamma * z {
                    return Err(VerifyError::TerminalLevelRows);
                }
            }
            drop(_g);
            drop(op);
            // (3) W2 | G2: W2 cell then the merged G2 blinder cell, against W2's roots
            let w2o = src.open_w2(&p.w2.domain, &s2_dist)?;
            let _g = span("terminal: merkle (W2|G2)");
            if !rows_ok(&p.w2.domain, w2_roots, &s2_dist, 2, &w2o) {
                return Err(VerifyError::Merkle { what: "W2 cells", level: s });
            }
            drop(_g);
            let _g = span("terminal: W2 encode checks");
            for (i, &pos) in s2_dist.iter().enumerate() {
                let (w2c, g2c) = (w2o.cells[2 * i], w2o.cells[2 * i + 1]);
                if ctx.eval(&u2, p.w2.domain.point(pos)) != g2c + gamma * w2c {
                    return Err(VerifyError::TerminalW2);
                }
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    fn rnd(s: &mut u64) -> F {
        let mut n = || { *s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407); *s };
        F { lo: n(), hi: n() }
    }

    #[test]
    fn eq_weights_match_fold() {
        let mut s = 3u64;
        for mu in 1..=4usize {
            let m = 1 << mu;
            let cols: Vec<Vec<F>> = (0..m).map(|_| (0..3).map(|_| rnd(&mut s)).collect()).collect();
            let th: Vec<F> = (0..mu).map(|_| rnd(&mut s)).collect();
            let mut f = cols.clone();
            for &t in &th {
                f = fold_cols(&f, t);
            }
            let w = eq_weights(&th);
            for e in 0..3 {
                let want = (0..m).fold(F::ZERO, |a, c| a + w[c] * cols[c][e]);
                assert_eq!(f[0][e], want);
            }
            assert_eq!(w.iter().fold(F::ZERO, |a, &x| a + x), F::ONE, "weights sum to 1");
        }
    }

    #[test]
    fn mask_coeffs_are_the_linear_form() {
        let mut s = 8u64;
        for mu in 1..=5usize {
            let th: Vec<F> = (0..mu).map(|_| rnd(&mut s)).collect();
            let coins: Vec<F> = (0..2 * mu).map(|_| rnd(&mut s)).collect();
            assert_eq!(mask_eval(&coins, &th), dot(&mask_coeffs(&th), &coins));
        }
    }

    /// SM1: the mask sums to zero over the boolean cube, for every coin value (characteristic 2).
    #[test]
    fn mask_sums_to_zero_on_the_cube() {
        let mut s = 13u64;
        for mu in 1..=5usize {
            let coins: Vec<F> = (0..2 * mu).map(|_| rnd(&mut s)).collect();
            let mut tot = F::ZERO;
            for b in 0..1usize << mu {
                let x: Vec<F> = (0..mu).map(|j| if (b >> (mu - 1 - j)) & 1 == 1 { F::ONE } else { F::ZERO }).collect();
                tot += mask_eval(&coins, &x);
            }
            assert_eq!(tot, F::ZERO, "mu={mu}");
        }
    }

    #[test]
    fn lay_dp_preserves_inner_products() {
        // <v, k> over level s == <LAYDP(v, pads), LAYDP(k, 0)> for any pads: the kernel is zero on the fresh pads
        for p in [Params::reduced_a(), Params::reduced_b()] {
            for s_ in 0..p.s() - 1 {
                let (pv, nx) = (&p.levels[s_], &p.levels[s_ + 1]);
                let mut s = 21u64;
                let v: Vec<F> = (0..pv.k()).map(|_| rnd(&mut s)).collect();
                let k: Vec<F> = (0..pv.k()).map(|_| rnd(&mut s)).collect();
                let pads: Vec<Vec<F>> = (0..nx.m()).map(|_| (0..nx.kappa).map(|_| rnd(&mut s)).collect()).collect();
                let a = lay_dp(pv, nx, &v, Some(&pads));
                let b = lay_dp(pv, nx, &k, None);
                let lhs = (0..a.len()).fold(F::ZERO, |t, c| t + dot(&a[c], &b[c]));
                assert_eq!(lhs, dot(&v, &k), "{} level {s_}", p.name);
            }
        }
    }

    /// The reshape map of INTERFACES 6 on a body 3 * 2^x: column bits are the bits just below the sub-instance digit.
    #[test]
    fn reshape_puts_column_bits_below_the_top_digit() {
        let p = Params::reduced_a(); // B_0 = 48 = 3 * 2^4, m_1 = 4: i = top*16 + col*4 + low
        let v: Vec<F> = (0..p.levels[0].k()).map(|i| F { lo: i as u64 + 1, hi: 0 }).collect();
        let c = lay_dp(&p.levels[0], &p.levels[1], &v, None);
        for (top, col, low) in [(0usize, 0usize, 0usize), (1, 2, 3), (2, 3, 1), (2, 1, 0)] {
            let i = top * 16 + col * 4 + low;
            assert_eq!(c[col][top * 4 + low], v[i], "i={i}");
        }
        // carried rows: rest[e] -> column e div C, row carried_start + e mod C
        let (pv, nx) = (&p.levels[0], &p.levels[1]);
        for e in 0..pv.k() - pv.b {
            assert_eq!(c[e / nx.c][nx.carried_start() + e % nx.c], v[pv.b + e]);
        }
    }

    /// The materialised-link-kernel path: `folded` (what the verifier builds) equals the lane fold of the dense kernel, and the
    /// link kernel is not K-linear (scaling a row weight by a does not scale the cell by a).
    #[test]
    fn link_kernel_folded_equals_dense_fold_and_is_not_k_linear() {
        let p = Params::reduced_a();
        let mut r = crate::qverify_ref::Rng(5);
        let l0 = &p.levels[0];
        let lk = LinkKernel { lam: vec![(0, r.f()), (1, r.f()), (7, r.f()), (127, r.f())], x_lane: r.vec(l0.mu), e: r.vec(l0.b), coins: (0..l0.m()).map(|_| r.vec(l0.c)).collect() };
        let th = r.vec(l0.mu);
        let w = eq_weights(&th);
        let dense = lk.dense(&p);
        assert_eq!(lk.folded(&p, &w), DenseKernel(dense.clone()).folded(&p, &w));
        let mut f = dense;
        for &t in &th { f = fold_cols(&f, t); }
        assert_eq!(lk.folded(&p, &w), f[0]);
        assert!(dense_pad_rows_zero(&lk, &p));
        let a = r.f();
        let x = r.f();
        assert_ne!(lk.lambda(a * x), a * lk.lambda(x), "Lambda must not be K-linear");
        assert_eq!(lk.lambda(a + x), lk.lambda(a) + lk.lambda(x), "Lambda is F2-linear");
    }
    fn dense_pad_rows_zero(lk: &LinkKernel, p: &Params) -> bool {
        let l0 = &p.levels[0];
        lk.dense(p).iter().all(|c| c[l0.b..l0.b + l0.kappa].iter().all(|x| x.is_zero()))
    }
}
