//! qopen_prover: the OPENING prover of Design Q (SPEC v3.4 section 7.1 `P^sm`, from the first fold round to the blinded terminal), on
//! the level-0 oracle committed by the front end (`q_commit2.rs`). UNPROVED prototype: packed Zook and Design Q have no proof.
//!
//! INTERFACE (what the front end must hand over; nothing else is read):
//!   * `QOpenProver::new(shape, rng, aux_f2)`: samples the fold-mask coins `M_s`, the W2 pads, builds W2 and returns its root
//!     (`w2_root()`). `aux_f2` are the `n_aux = 129` front-end cells of f2, in the order `rho_sq, s_sq, q_1, .., q_127`
//!     (INTERFACES 0.4 section 3.1; the link chain; the product-gadget cells are carried rows of O_0, not W2 cells). The cells depend on
//!     `eta`, so the front end calls `new` after `eta` (qfe_front: callback `aux cells -> W2 root`) and absorbs the root itself
//!     (INTERFACES 4 row 11: after `eta`, before `mu`; INV-3 is met because `W2` precedes every fold challenge of the opening).
//!     `prove` never absorbs the W2 root and never absorbs `mu`.
//!   * `L0Input`: the level-0 message `msg` (`K0 x m0`: body rows, the `kappa0` random pad rows, carried rows = the 163 coins column-major),
//!     its oracle (rows, salts and Merkle forest, from the commitment), the level-0 kernel in statistics form (`qopen_fold::L0Kernel`:
//!     per claim the 128 images `Lambda(beta_b)` (NOT the Frobenius coefficients `lam_k`), the tensor factors of the cell point, and the
//!     lane-bank statistic `s[lane*128+v]` combined over sub-instances; `carried` = sigma1 on the coin cells), and `aux_sigma2`, the sigma2
//!     values on the 129 aux cells (zero on pads and mask cells: INV-1). `qopen_front_adapter` converts `qfe_front`'s outputs to these.
//!   * a transcript positioned just after the front end's last challenge `eta'` (W2 root already absorbed after `eta`, `mu` not absorbed).
//!
//! TRANSCRIPT ORDER implemented here (INV-3; `Challenger` of `flock_core`; roots as bytes, cells as `observe_f128_slice`):
//!   for each stage s = 0..S-1, for each round j: observe [c0, c2] (masked), sample theta_{s,j};
//!   switch s < S-1: observe root(O_{s+1}); grind_pow(pow_bits[s]); sample t_s query values then t_s zeta values, where query i is
//!       `lo mod n_s` of the i-th element of one `sample_f128_vec(t_s)`, then `zeta = sample_f128_vec(t_s)`;
//!   terminal: observe root(G_a), root(G2), mu'; sample gamma; observe u_a, u2; grind_pow(pow_bits[S-1]); sample t_{S-1} indices into
//!       the last level, then t2 indices into W2/G2 (same index rule).
//! LD PROFILE (zx6-ld, `OpenShape::design_q_ld`): in every fold round of a level with `fold_bits(s) > 0`, grind_pow(fold_bits) between
//!   observe [c0, c2] and sample theta; at switch s with `ood_at(s) = t_ood > 0`: after observe root(O_{s+1}), sample t_ood points
//!   z = sample_f128_vec(ceil log2 K_{s+1} + mu_{s+1}), observe the answers y = <msg_{s+1}, eq(z_row, r) eq(z_col, c)>, then the query
//!   PoW, queries and zeta as above, then xi = sample_f128_vec(t_ood); claim += xi y, next kernel += xi eq(z, .); the carried block's
//!   slack cells of msg_{s+1} hold fresh randomness. Terminal: after observe mu', grind_pow(fold_bits(S-1)) before gamma.
//! The opened rows, salts and Merkle siblings are NOT absorbed (they are determined by the commitments).
//! `QOpenProof::bytes()` counts cells, salts, siblings, roots, messages and nonces (8 bytes each); level 0's own roots belong to the
//! front end's W1 message.
use crate::open_stat::{dot, fold_weight};
use crate::qopen_code::*;
use crate::qopen_fold::*;
use crate::qopen_merkle::{Opening, Oracle, SALT_BYTES, opened_row};
use crate::qopen_params::OpenShape;
use flock_core::challenger::Challenger;
use flock_core::merkle::Hash;
use std::time::Instant;

/// Query index: `lo mod n` of one transcript sample (INTERFACES section 0, row 2; `qverify_transcript::draw_queries`).
pub fn index_of(x: F, n: usize) -> usize { (x.lo % n as u64) as usize }

/// `t` draws with replacement: one `sample_f128_vec(t)`.
pub fn draw_indices<C: Challenger>(tr: &mut C, n: usize, t: usize) -> Vec<usize> { tr.sample_f128_vec(t).iter().map(|&x| index_of(x, n)).collect() }

pub fn sorted_unique(v: &[usize]) -> Vec<usize> {
    let mut s = v.to_vec();
    s.sort_unstable();
    s.dedup();
    s
}

/// TEST ONLY (LD): a cheating prover that sends a wrong OOD answer at this switch and otherwise follows the protocol (the transcript,
/// proof-of-work and openings are consistent with the wrong answer). usize::MAX = honest.
pub static BAD_OOD: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(usize::MAX);

pub struct L0Input<'a> {
    /// the level-0 message is `msg || msg_tail` (x86 port: the body read in place, then the pad and carried rows)
    pub msg: &'a [F],
    pub msg_tail: &'a [F],
    pub oracle: &'a Oracle,
    pub kernel: &'a L0Kernel,
    pub aux_sigma2: &'a [F],
}

#[derive(Clone, Debug)]
pub struct QOpenProof {
    pub w2_root: Hash,
    /// roots of O_1 .. O_{S-1}
    pub o_roots: Vec<Hash>,
    /// `fold_msgs[s][j] = (c0, c2)` (masked)
    pub fold_msgs: Vec<Vec<(F, F)>>,
    pub mu_prime: F,
    pub u_a: Vec<F>,
    pub u2: Vec<F>,
    /// proof-of-work nonces, one per query round (S)
    pub nonces: Vec<u64>,
    /// rows of O_s at Q_s, s = 0..S-1. The last level's opening carries `m+1` lanes: the m data lanes then the G_a blinder lane
    /// (merged blinders, change (A)).
    pub openings: Vec<Opening>,
    /// opening of W2 at Q_{S-1}: 2 lanes, the W2 cell then the G2 blinder cell (merged blinders, change (A)).
    pub w2_open: Opening,
    /// LD: OOD answers per switch (S-1 entries, each `shape.ood_at(s)` cells)
    pub ood: Vec<Vec<F>>,
    /// LD: fold-grinding nonces per level (empty for levels without fold grinding)
    pub fold_nonces: Vec<Vec<u64>>,
    /// LD: grinding nonce before gamma (empty unless the last level grinds)
    pub gamma_nonce: Vec<u64>,
}

impl QOpenProof {
    /// byte count by component (cells 16 B, salts 16 B, siblings and roots 32 B, nonces 8 B)
    pub fn breakdown(&self) -> Vec<(String, usize)> {
        let mut rows = vec![];
        rows.push(("roots O_1..O_{S-1}, W2 (G_a, G2 merged)".to_string(), (self.o_roots.len() + 1) * 32));
        rows.push(("fold messages (c0, c2)".to_string(), self.fold_msgs.iter().map(|m| m.len() * 32).sum()));
        rows.push(("mu' + u_a + u2".to_string(), (1 + self.u_a.len() + self.u2.len()) * 16));
        rows.push(("proof-of-work nonces".to_string(), self.nonces.len() * 8));
        rows.push(("LD: OOD answers".to_string(), self.ood.iter().map(|v| v.len() * 16).sum()));
        rows.push(("LD: fold + gamma grinding nonces".to_string(), 8 * (self.fold_nonces.iter().map(|v| v.len()).sum::<usize>() + self.gamma_nonce.len())));
        for (s, o) in self.openings.iter().enumerate() {
            let cells = o.rows.len() * 16;
            let salts = o.salts.len() * SALT_BYTES;
            let sib: usize = o.proofs.iter().map(|p| p.len() * 32).sum();
            rows.push((format!("O_{s} openings: {} B cells + {} B salts + {} B siblings", cells, salts, sib), cells + salts + sib));
        }
        rows.push(("W2|G2 openings".to_string(), self.w2_open.bytes()));
        rows
    }
    pub fn bytes(&self) -> usize { self.breakdown().iter().map(|r| r.1).sum() }
}

pub struct QOpenProver {
    pub shape: OpenShape,
    rng: QRand,
    /// fold-mask coins M_s (2 mu_s each)
    coins: Vec<Vec<F>>,
    /// f2 = (p2 || aux || M_0 || ... || M_{S-1})
    pub f2: Vec<F>,
    /// the W2 blinder G2 (length K2), committed as the second lane of W2's tree (merged blinders, change (A))
    g2: Vec<F>,
    pub w2: Oracle,
    pub timings: Vec<(String, f64)>,
}

fn rand_salts(rng: &mut QRand, n: usize) -> Vec<u8> {
    let mut s = vec![0u8; n * SALT_BYTES];
    rng.fill(&mut s);
    s
}

fn log2_exact(n: usize) -> usize {
    assert!(n.is_power_of_two());
    n.trailing_zeros() as usize
}

fn secs(t: Instant) -> f64 { t.elapsed().as_secs_f64() }
/// Encode an inner level and hash its leaves in one pass structure (ZC_L1_FUSED=0: encode, then hash).
fn fused_levels() -> bool {
    static ON: std::sync::LazyLock<bool> = std::sync::LazyLock::new(|| std::env::var("ZC_L1_FUSED").map(|v| v != "0").unwrap_or(true));
    *ON
}

impl QOpenProver {
    pub fn new(shape: OpenShape, mut rng: QRand, aux_f2: &[F]) -> Self {
        shape.validate().expect("shape");
        assert_eq!(aux_f2.len(), shape.w2.n_aux);
        let t = Instant::now();
        let coins: Vec<Vec<F>> = shape.levels.iter().map(|l| rng.vec(2 * l.mu)).collect();
        let mut f2 = rng.vec(shape.w2.kappa);
        f2.extend_from_slice(aux_f2);
        for c in &coins { f2.extend_from_slice(c); }
        assert_eq!(f2.len(), shape.k2());
        // (A) merged blinders: G2 rides as a second lane of W2's tree (same domain, same query positions). Sampled here so the
        // W2 root (absorbed after eta) also binds G2; committed earlier than in SPEC, which only helps binding.
        let g2 = rng.vec(shape.k2());
        let mut f2g2 = zeroed_f128(2 * shape.k2());
        for i in 0..shape.k2() { f2g2[2 * i] = f2[i]; f2g2[2 * i + 1] = g2[i]; }
        let enc = encode_upper_fast(&f2g2, 2, log2_exact(shape.w2.domain.n()));
        let salts = rand_salts(&mut rng, shape.w2.domain.n());
        let w2 = Oracle::commit(enc, shape.w2.domain.clone(), salts);
        let timings = vec![("W2|G2 encode + commit (2 lanes)".to_string(), secs(t))];
        Self { shape, rng, coins, f2, g2, w2, timings }
    }

    pub fn w2_root(&self) -> Hash { self.w2.roots()[0] }

    fn sigma2_update(&self, sigma2: &mut [F], s: usize, theta: &[F]) {
        let prod = theta.iter().fold(F::ONE, |a, &b| a * b);
        for x in sigma2.iter_mut() { *x = *x * prod; }
        let off = self.shape.mask_offset(s);
        let co = mask_coeffs(self.shape.levels[s].mu, theta);
        for (i, c) in co.iter().enumerate() { sigma2[off + i] = sigma2[off + i] + *c; }
    }

    /// Run the opening. `claim0`: if given (the honest level-0 claim `<msg, sigma1> + <f2, sigma2>`), the prover also replays the
    /// verifier's run (claim chain, kernel/witness consistency at every switch, the final decision and the terminal query equations)
    /// and PANICS on any mismatch. Leave `None` when timing.
    pub fn prove<C: Challenger>(&mut self, tr: &mut C, inp: &L0Input, claim0: Option<F>) -> QOpenProof {
        let sh = self.shape.clone();
        let s_n = sh.s();
        let n_aux = sh.w2.n_aux;
        assert_eq!(inp.aux_sigma2.len(), n_aux);
        let mut tm: Vec<(String, f64)> = std::mem::take(&mut self.timings);
        let mut sigma2 = vec![F::ZERO; sh.k2()];
        for i in 0..n_aux { sigma2[sh.w2.kappa + i] = inp.aux_sigma2[i]; }
        let mut run = claim0;
        let mut fold_msgs: Vec<Vec<(F, F)>> = Vec::new();
        let mut o_roots: Vec<Hash> = Vec::new();
        let mut nonces: Vec<u64> = Vec::new();
        let mut openings: Vec<Opening> = Vec::new();
        let mut ood_out: Vec<Vec<F>> = Vec::new();
        let mut fold_nonces: Vec<Vec<u64>> = Vec::new();
        let mut gamma_nonce: Vec<u64> = Vec::new();
        // LD self-check: the OOD points of the switch into the current level, checked for simulability once its queries are drawn
        let mut cur_ood: Vec<Vec<F>> = Vec::new();

        // ---- stage 0, from the front-end statistics
        let mask0 = stage_mask(sh.levels[0].mu, &self.coins[0]);
        let mut msgs0 = Vec::new();
        let mut fn0: Vec<u64> = Vec::new();
        let gf0 = sh.fold_bits(0);
        let out0 = {
            let run_ref = &mut run;
            let mut ask = |_: usize, c0: F, c2: F| -> F {
                tr.observe_f128_slice(&[c0, c2]);
                msgs0.push((c0, c2));
                if gf0 > 0 { fn0.push(tr.grind_pow(gf0)); }
                let th = tr.sample_f128();
                if let Some(r) = run_ref.as_mut() { let c1 = *r + c2; *r = c0 + c1 * th + c2 * th * th; }
                th
            };
            stage0(&sh, inp.msg, inp.msg_tail, inp.kernel, &mask0, &mut ask, &mut tm)
        };
        fold_msgs.push(msgs0);
        fold_nonces.push(fn0);
        let Stage0Out { v: mut v, kfold: mut kp, theta: mut theta } = out0;
        self.sigma2_update(&mut sigma2, 0, &theta);
        if let Some(r) = run { assert_eq!(r, dot(&v, &kp) + dot(&self.f2, &sigma2), "self check: end of stage 0"); }

        // ---- switches and later stages
        let mut prev: Option<Oracle> = None;
        // (A) merged blinders: the terminal blinder G_a of the last level is sampled when that level's oracle is committed (below)
        // and rides as its last lane, so O_{S-1}'s root (absorbed at the last switch) also binds G_a.
        let mut g_a: Vec<F> = Vec::new();
        for s in 0..s_n - 1 {
            let ls = &sh.levels[s];
            let nx = &sh.levels[s + 1];
            let m1 = nx.m();
            let lv = s + 1;
            let is_last = s + 1 == s_n - 1;
            let t = Instant::now();
            let pads = self.rng.vec(nx.kappa * m1);
            let mut cols = lay_dp(&v, ls, nx, Some(&pads));
            let n_ood = sh.ood_at(s);
            if n_ood > 0 {
                // LD: fresh random values in the carried block's slack cells (kernel zero there): r_ood >= t_ood ([Z] Sec. 11 Eq. (10))
                let sl = slack_cells(ls, nx);
                assert!(sl.len() >= n_ood, "slack {} < t_ood {}", sl.len(), n_ood);
                let rv = self.rng.vec(sl.len());
                for (&(r, c), &x) in sl.iter().zip(&rv) { cols[r * m1 + c] = x; }
            }
            tm.push((format!("L{lv} LAY-DP columns"), secs(t)));
            let t = Instant::now();
            let lanes = if is_last { m1 + 1 } else { m1 };
            let fused = !is_last && fused_levels() && nx.n() >= (1 << 16) && (m1 * 16) % 64 == 0 && nx.domain.trees.len() == 1 && nx.domain.trees[0] == (nx.n(), nx.n());
            let oracle = if fused {
                // x86: the salts are drawn first (the encoding draws nothing, so the stream is unchanged) and the leaves are
                // hashed inside the encoding's cache-resident stage; only the parents remain
                let salts = rand_salts(&mut self.rng, nx.n());
                let (enc, mut tree) = encode_upper_hashed(&cols, m1, log2_exact(nx.n()), &salts);
                tm.push((format!("L{lv} encode ({} lanes, n = {})", lanes, nx.n()), secs(t)));
                tm.push((format!("L{lv} salts"), 0.0));
                let t = Instant::now();
                crate::zc::tree_fill_parents(&mut tree, nx.n());
                tm.push((format!("L{lv} salted leaves + Merkle tree"), secs(t)));
                Oracle { lanes: m1, domain: nx.domain.clone(), enc, salts, trees: vec![tree] }
            } else {
                let enc = if is_last {
                    g_a = self.rng.vec(nx.k());
                    let mut data = zeroed_f128(nx.k() * lanes);
                    for i in 0..nx.k() {
                        data[i * lanes..i * lanes + m1].copy_from_slice(&cols[i * m1..(i + 1) * m1]);
                        data[i * lanes + m1] = g_a[i];
                    }
                    encode_upper_fast(&data, lanes, log2_exact(nx.n()))
                } else {
                    encode_upper_fast(&cols, m1, log2_exact(nx.n()))
                };
                tm.push((format!("L{lv} encode ({} lanes, n = {})", lanes, nx.n()), secs(t)));
                let t = Instant::now();
                let salts = rand_salts(&mut self.rng, nx.n());
                tm.push((format!("L{lv} salts"), secs(t)));
                let t = Instant::now();
                let oracle = Oracle::commit(enc, nx.domain.clone(), salts);
                tm.push((format!("L{lv} salted leaves + Merkle tree"), secs(t)));
                oracle
            };
            let root = oracle.roots()[0];
            o_roots.push(root);
            tr.observe_bytes(&root);
            // LD: OOD samples on O_{s+1}: points after its root; answers y = <msg_{s+1}, eq(z_row, r) eq(z_col, c)>, absorbed
            let t = Instant::now();
            let (nr, nmu) = ood_vars(nx.k(), nx.mu);
            let ood_z: Vec<Vec<F>> = (0..n_ood).map(|_| tr.sample_f128_vec(nr + nmu)).collect();
            let ood_e: Vec<(Vec<F>, Vec<F>)> = ood_z.iter().map(|z| (eq_lsb(&z[..nr], nx.k()), eq_lsb(&z[nr..], m1))).collect();
            let mut ood_y: Vec<F> = ood_e.iter().map(|(er, ec)| ood_answer(&cols, m1, er, ec)).collect();
            if n_ood > 0 && BAD_OOD.load(std::sync::atomic::Ordering::Relaxed) == s { ood_y[0] = xor(ood_y[0], F::ONE); } // TEST ONLY: cheating prover
            if n_ood > 0 { tr.observe_f128_slice(&ood_y); tm.push((format!("L{lv} OOD answer ({n_ood} x eq over {} x {m1})", nx.k()), secs(t))); }
            ood_out.push(ood_y.clone());
            let t = Instant::now();
            nonces.push(tr.grind_pow(sh.pow_bits[s]));
            tm.push((format!("grind {} bits before Q_{s}", sh.pow_bits[s]), secs(t)));
            let idx = draw_indices(tr, ls.n(), ls.t);
            let zeta: Vec<F> = tr.sample_f128_vec(ls.t);
            let xis: Vec<F> = if n_ood > 0 { tr.sample_f128_vec(n_ood) } else { Vec::new() };
            if run.is_some() && !cur_ood.is_empty() { ood_onto_selfcheck(&sh, s, &idx, &cur_ood); }
            cur_ood = ood_z.clone();

            // answer Q_s from O_s
            let t = Instant::now();
            let sel = sorted_unique(&idx);
            let src: &Oracle = if s == 0 { inp.oracle } else { prev.as_ref().unwrap() };
            let op = src.open(&sel);
            tm.push((format!("O_{s} query answers (rows, salts, multiproofs)"), secs(t)));

            // new kernel: LAY-DP( k' + sum_q zeta_q Bas_s(Q_q), zero pads )
            let t = Instant::now();
            let pts: Vec<(usize, F)> = idx.iter().zip(&zeta).map(|(&p, &z)| (ls.domain.ambient(p), z)).collect();
            let mut kvec = bas_combination(ls.domain.dim, ls.k(), &pts);
            {
                use rayon::prelude::*;
                let kk = ls.k();
                kvec[..kk].par_chunks_mut(16384).zip(kp[..kk].par_chunks(16384)).for_each(|(a, b)| for i in 0..a.len() { a[i] = a[i] + b[i]; });
            }
            let mut kcols = lay_dp(&kvec, ls, nx, None);
            tm.push((format!("L{lv} kernel update (transposed transform of {} query rows) + LAY-DP", ls.t), secs(t)));
            if n_ood > 0 {
                let t = Instant::now();
                for ((er, ec), &xi) in ood_e.iter().zip(&xis) { ood_add_kernel(&mut kcols, m1, er, ec, xi); }
                tm.push((format!("L{lv} OOD kernel term"), secs(t)));
            }

            if let Some(r) = run.as_mut() {
                let w: Vec<F> = (0..ls.m()).map(|c| fold_weight(ls.mu, c, &theta)).collect();
                for (&p, &z) in idx.iter().zip(&zeta) {
                    let row = opened_row(&op, ls.m(), p).expect("opened");
                    *r = *r + z * dot(&w, row);
                }
                for (&xi, &y) in xis.iter().zip(&ood_y) { *r = *r + xi * y; }
                assert_eq!(*r, dot(&cols, &kcols) + dot(&self.f2, &sigma2), "self check: stage {lv} start (switch {s})");
            }
            openings.push(op);

            // stage s+1 (dense)
            let t = Instant::now();
            let mask = stage_mask(nx.mu, &self.coins[s + 1]);
            let mut msgs = Vec::new();
            let mut fnn: Vec<u64> = Vec::new();
            let gf = sh.fold_bits(s + 1);
            let mut t_gr = 0.0f64;
            let (v2, kp2, th2) = {
                let run_ref = &mut run;
                let mut ask = |_: usize, c0: F, c2: F| -> F {
                    tr.observe_f128_slice(&[c0, c2]);
                    msgs.push((c0, c2));
                    // LD: fold grinding immediately before the fold challenge
                    if gf > 0 { let tg = Instant::now(); fnn.push(tr.grind_pow(gf)); t_gr += secs(tg); }
                    let th = tr.sample_f128();
                    if let Some(r) = run_ref.as_mut() { let c1 = *r + c2; *r = c0 + c1 * th + c2 * th * th; }
                    th
                };
                run_dense_stage(DenseStage::new(cols, kcols, nx.k(), m1), nx.mu, &mask, &mut ask)
            };
            tm.push((format!("L{lv} fold stage ({} rows x {} lanes){}", nx.k(), m1, if gf > 0 { format!(", incl. fold grinding {gf} bits x {}", nx.mu) } else { String::new() }), secs(t)));
            if gf > 0 { tm.push((format!("  of which: fold grinding {gf} bits x {} (L{lv})", nx.mu), t_gr)); }
            fold_msgs.push(msgs);
            fold_nonces.push(fnn);
            v = v2;
            kp = kp2;
            theta = th2;
            self.sigma2_update(&mut sigma2, s + 1, &theta);
            if let Some(r) = run { assert_eq!(r, dot(&v, &kp) + dot(&self.f2, &sigma2), "self check: end of stage {lv}"); }
            prev = Some(oracle);
        }

        // ---- blinded terminal (merged blinders, change (A): G_a is the last lane of O_{S-1}, committed above; G2 is the second lane
        // of W2, committed in `new`. No separate G_a/G2 oracles, roots or openings; their roots are O_{S-1}'s and W2's.)
        assert!(s_n >= 2, "merged-blinder terminal needs at least one switch (s_n >= 2)");
        let last = &sh.levels[s_n - 1];
        let o_last: &Oracle = prev.as_ref().unwrap();
        let m_last = last.m();
        let t = Instant::now();
        let n_s = last.k();
        assert_eq!(v.len(), n_s);
        assert_eq!(g_a.len(), n_s, "G_a must have been sampled at the last switch");
        let mu_prime = dot(&g_a, &kp) + dot(&self.g2, &sigma2);
        tm.push(("terminal: mu' (merged blinders)".to_string(), secs(t)));
        tr.observe_f128(mu_prime);
        let gfl = sh.fold_bits(s_n - 1);
        if gfl > 0 {
            // LD: the last level's grinding also protects gamma (base-case MCA challenge)
            let t = Instant::now();
            gamma_nonce.push(tr.grind_pow(gfl));
            tm.push((format!("grind {gfl} bits before gamma"), secs(t)));
        }
        let gamma = tr.sample_f128();
        let u_a: Vec<F> = g_a.iter().zip(&v).map(|(&g, &x)| g + gamma * x).collect();
        let u2: Vec<F> = self.g2.iter().zip(&self.f2).map(|(&g, &x)| g + gamma * x).collect();
        tr.observe_f128_slice(&u_a);
        tr.observe_f128_slice(&u2);
        let t = Instant::now();
        nonces.push(tr.grind_pow(sh.pow_bits[s_n - 1]));
        tm.push((format!("grind {} bits before Q_{}", sh.pow_bits[s_n - 1], s_n - 1), secs(t)));
        let idx_last = draw_indices(tr, last.n(), last.t);
        let idx_w2 = draw_indices(tr, sh.w2.domain.n(), sh.w2.t);
        if run.is_some() && !cur_ood.is_empty() { ood_onto_selfcheck(&sh, s_n - 1, &idx_last, &cur_ood); }
        let t = Instant::now();
        let (sel_last, sel_w2) = (sorted_unique(&idx_last), sorted_unique(&idx_w2));
        let op_last = o_last.open(&sel_last); // m_last + 1 lanes: the m_last data lanes then the G_a lane
        let w2_open = self.w2.open(&sel_w2);  // 2 lanes: the W2 cell then the G2 cell
        tm.push(("terminal query answers (O_{S-1}|G_a, W2|G2)".to_string(), secs(t)));

        if let Some(r) = run {
            // the verifier's decision and the two terminal query equations
            assert_eq!(dot(&u_a, &kp) + dot(&u2, &sigma2), mu_prime + gamma * r, "self check: final decision");
            let w: Vec<F> = (0..m_last).map(|c| fold_weight(last.mu, c, &theta)).collect();
            let ctx_a = BasisCtx::new(last.domain.dim);
            for &p in &idx_last {
                let row = opened_row(&op_last, m_last + 1, p).unwrap();
                let zq = dot(&w, &row[..m_last]);
                let b = ctx_a.bas(n_s, last.domain.point(p));
                assert_eq!(dot(&u_a, &b), row[m_last] + gamma * zq, "self check: G_a query {p}");
            }
            let ctx_2 = BasisCtx::new(sh.w2.domain.dim);
            for &x in &idx_w2 {
                let row = opened_row(&w2_open, 2, x).unwrap();
                let b = ctx_2.bas(sh.k2(), sh.w2.domain.point(x));
                assert_eq!(dot(&u2, &b), row[1] + gamma * row[0], "self check: G2/W2 query {x}");
            }
        }
        openings.push(op_last);
        self.timings = tm;
        QOpenProof { w2_root: self.w2_root(), o_roots, fold_msgs, mu_prime, u_a, u2, nonces, openings, w2_open, ood: ood_out, fold_nonces, gamma_nonce }
    }
}

/// LD self-check (prover, self-check mode only): the OOD answer on the message of level `s` (s >= 1) is simulatable together with the
/// opened rows at the distinct queries `idx` of O_s, i.e. the map from this level's FRESH randomness (kappa pad rows x m lanes, plus the
/// slack cells of the carried block) to (opened data lanes, OOD answer) is onto. Per lane the opened values are `A u_c + S_c s_c` with
/// `A[q][j] = X_{pad_at + j}(x_q)` (the same for every lane); the OOD answer is `sum_c ec[c] (er_pad . u_c + er_slack . s_c)`. Onto iff
/// rank A = d (the existing PAD lemma) and the OOD functional is not in the span of the query functionals: either `A^T lam = er_pad` has
/// no solution, or for its solution some slack cell `(r, c)` has `sum_q lam_q X_r(x_q) != er[r]` (ec[c] != 0). PANICS otherwise.
pub fn ood_onto_selfcheck(sh: &OpenShape, s: usize, idx: &[usize], oods: &[Vec<F>]) {
    let (pv, lv) = (&sh.levels[s - 1], &sh.levels[s]);
    let sel = sorted_unique(idx);
    let ctx = BasisCtx::new(lv.domain.dim);
    let basis: Vec<Vec<F>> = sel.iter().map(|&p| ctx.bas(lv.k(), lv.domain.point(p))).collect();
    let pa = lv.pad_at();
    let slack = slack_cells(pv, lv);
    for z in oods {
        let (nr, _) = ood_vars(lv.k(), lv.mu);
        let er = eq_lsb(&z[..nr], lv.k());
        let ec = eq_lsb(&z[nr..], lv.m());
        // M = A^T: kappa rows (pad j), d columns (query q)
        let m: Vec<Vec<F>> = (0..lv.kappa).map(|j| basis.iter().map(|b| b[pa + j]).collect()).collect();
        let e: Vec<F> = (0..lv.kappa).map(|j| er[pa + j]).collect();
        let (rank, sol) = solve_f(m, e);
        assert_eq!(rank, sel.len(), "LD self check: level {s}: the pad map is not onto the {} distinct query rows", sel.len());
        let how = match sol {
            None => "the OOD functional is independent of the query functionals on the pad rows alone".to_string(),
            Some(lam) => {
                let hit = slack.iter().find(|&&(r, c)| {
                    let a = basis.iter().zip(&lam).fold(F::ZERO, |acc, (b, &l)| xor(acc, l * b[r]));
                    a != er[r] && !ec[c].is_zero()
                });
                assert!(hit.is_some(), "LD self check: level {s}: OOD answer NOT simulatable (in the span of the query rows on pads and slack)");
                format!("pads alone are not enough (d = kappa); slack cell {:?} makes the map onto", hit.unwrap())
            }
        };
        println!("LD self-check level {s}: {} distinct queries, kappa {}, {} slack cells: rank {} = d; {}", sel.len(), lv.kappa, slack.len(), rank, how);
    }
}
