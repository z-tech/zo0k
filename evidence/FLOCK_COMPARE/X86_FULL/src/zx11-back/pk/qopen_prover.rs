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
}

impl QOpenProof {
    /// byte count by component (cells 16 B, salts 16 B, siblings and roots 32 B, nonces 8 B)
    pub fn breakdown(&self) -> Vec<(String, usize)> {
        let mut rows = vec![];
        rows.push(("roots O_1..O_{S-1}, W2 (G_a, G2 merged)".to_string(), (self.o_roots.len() + 1) * crate::zc::NODE_BYTES));
        rows.push(("fold messages (c0, c2)".to_string(), self.fold_msgs.iter().map(|m| m.len() * 32).sum()));
        rows.push(("mu' + u_a + u2".to_string(), (1 + self.u_a.len() + self.u2.len()) * 16));
        rows.push(("proof-of-work nonces".to_string(), self.nonces.len() * 8));
        for (s, o) in self.openings.iter().enumerate() {
            let cells = o.rows.len() * 16;
            let salts = o.salts.len() * SALT_BYTES;
            let sib: usize = o.proofs.iter().map(|p| p.len() * crate::zc::NODE_BYTES).sum();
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
    if !crate::zc::salted() { return Vec::new(); } // ZK_OFF >= 1: unsalted leaves, nothing drawn
    // T12: no zero fill before the stream overwrites every byte (the fill is the whole buffer)
    let mut s = crate::zc::take_u8(n * SALT_BYTES);
    rng.fill(&mut s);
    s
}

fn log2_exact(n: usize) -> usize {
    assert!(n.is_power_of_two());
    n.trailing_zeros() as usize
}

fn secs(t: Instant) -> f64 { t.elapsed().as_secs_f64() }
/// T12: the grinds are Flock's team search, whose helpers are rayon jobs; after a serial or short step the workers sleep
/// and the caller grinds almost alone (measured 1.2 to 4.4 threads). Flock's own pre-warm puts holders on CPU ahead of the grind
/// (they run pending rayon work while they wait). Same smallest nonce. `ZC_GRIND_WARM_US` (0 = off).
fn grind_warm() {
    static US: std::sync::LazyLock<u64> = std::sync::LazyLock::new(|| std::env::var("ZC_GRIND_WARM_US").ok().and_then(|s| s.parse().ok()).unwrap_or(0));
    if *US > 0 { flock_core::challenger::sl1_grind_prewarm(*US); }
}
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
        crate::zc::um("W2: shape, coins, pads, G2");
        let enc = encode_upper_fast(&f2g2, 2, log2_exact(shape.w2.domain.n()));
        crate::zc::um("W2: encode (2 lanes, n = 2048)");
        let salts = rand_salts(&mut rng, shape.w2.domain.n());
        let w2 = Oracle::commit(enc, shape.w2.domain.clone(), salts);
        crate::zc::um("W2: salts + 2048 leaves + tree");
        let timings = vec![("W2|G2 encode + commit (2 lanes)".to_string(), secs(t))];
        Self { shape, rng, coins, f2, g2, w2, timings }
    }

    pub fn w2_root(&self) -> Hash { self.w2.roots()[0] }

    /// DIAGNOSTIC ONLY (ZK_OFF >= 2, revealed claims; NOT zero knowledge): no W2, no fold masks (zero coins), no blinders.
    /// With no pads and no salts the plain opening draws nothing from `rng`.
    pub fn new_plain(shape: OpenShape, rng: QRand) -> Self {
        assert!(!crate::zc::hidden());
        shape.validate().expect("shape");
        let coins: Vec<Vec<F>> = shape.levels.iter().map(|l| vec![F::ZERO; 2 * l.mu]).collect();
        let w2 = Oracle { lanes: 1, domain: shape.w2.domain.clone(), enc: Encoded { data: Vec::new(), lanes: 1 }, salts: Vec::new(), trees: Vec::new() };
        Self { shape, rng, coins, f2: Vec::new(), g2: Vec::new(), w2, timings: Vec::new() }
    }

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
        // ZK_OFF >= 2: no W2 (f2, sigma2 empty), zero fold masks, no pads, no G_a lane, plain terminal
        let plain = !crate::zc::hidden();
        let n_aux = sh.w2.n_aux;
        assert_eq!(inp.aux_sigma2.len(), n_aux);
        let mut tm: Vec<(String, f64)> = std::mem::take(&mut self.timings);
        crate::zc::uctx("L0 ");
        let mut sigma2 = vec![F::ZERO; sh.k2()];
        for i in 0..n_aux { sigma2[sh.w2.kappa + i] = inp.aux_sigma2[i]; }
        let mut run = claim0;
        let mut fold_msgs: Vec<Vec<(F, F)>> = Vec::new();
        let mut o_roots: Vec<Hash> = Vec::new();
        let mut nonces: Vec<u64> = Vec::new();
        let mut openings: Vec<Opening> = Vec::new();

        // ---- stage 0, from the front-end statistics
        let mask0 = stage_mask(sh.levels[0].mu, &self.coins[0]);
        let mut msgs0 = Vec::new();
        let out0 = {
            let run_ref = &mut run;
            let mut ask = |_: usize, c0: F, c2: F| -> F {
                tr.observe_f128_slice(&[c0, c2]);
                msgs0.push((c0, c2));
                let th = tr.sample_f128();
                if let Some(r) = run_ref.as_mut() { let c1 = *r + c2; *r = c0 + c1 * th + c2 * th * th; }
                th
            };
            stage0(&sh, inp.msg, inp.msg_tail, inp.kernel, &mask0, &mut ask, &mut tm)
        };
        fold_msgs.push(msgs0);
        let Stage0Out { v: mut v, kfold: mut kp, theta: mut theta } = out0;
        if !plain { self.sigma2_update(&mut sigma2, 0, &theta); }
        if let Some(r) = run { assert_eq!(r, dot(&v, &kp) + dot(&self.f2, &sigma2), "self check: end of stage 0"); }
        crate::zc::um("stage end: sigma2 update, glue");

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
            crate::hot_rearm();
            let t = Instant::now();
            crate::zc::uctx(&format!("L{lv} "));
            let pads = self.rng.vec(nx.kappa * m1);
            crate::zc::um("pads (XOF)");
            let cols = lay_dp(&v, ls, nx, Some(&pads));
            tm.push((format!("L{lv} LAY-DP columns"), secs(t)));
            crate::zc::um("LAY-DP columns");
            let t = Instant::now();
            let lanes = if is_last && !plain { m1 + 1 } else { m1 };
            let fused = !is_last && fused_levels() && nx.n() >= (1 << 16) && (m1 * 16) % 64 == 0 && nx.domain.trees.len() == 1 && nx.domain.trees[0] == (nx.n(), nx.n());
            let oracle = if fused {
                // x86: the salts are drawn first (the encoding draws nothing, so the stream is unchanged) and the leaves are
                // hashed inside the encoding's cache-resident stage; only the parents remain
                let salts = rand_salts(&mut self.rng, nx.n());
                crate::zc::um("salts (XOF)");
                grind_warm();
                let (enc, mut tree) = encode_upper_hashed(&cols, m1, log2_exact(nx.n()), &salts);
                tm.push((format!("L{lv} encode ({} lanes, n = {})", lanes, nx.n()), secs(t)));
                tm.push((format!("L{lv} salts"), 0.0));
                crate::zc::um("encode + leaf hashes");
                let t = Instant::now();
                crate::zc::tree_fill_parents_sub(&mut tree, nx.n());
                tm.push((format!("L{lv} salted leaves + Merkle tree"), secs(t)));
                crate::zc::um("tree parents (level by level)");
                Oracle { lanes: m1, domain: nx.domain.clone(), enc, salts, trees: vec![tree] }
            } else {
                let enc = if is_last && !plain {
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
                crate::zc::um("encode");
                let t = Instant::now();
                let salts = rand_salts(&mut self.rng, nx.n());
                tm.push((format!("L{lv} salts"), secs(t)));
                crate::zc::um("salts (XOF)");
                grind_warm();
                let t = Instant::now();
                let oracle = Oracle::commit(enc, nx.domain.clone(), salts);
                tm.push((format!("L{lv} salted leaves + Merkle tree"), secs(t)));
                crate::zc::um("leaves + tree (Oracle::commit)");
                oracle
            };
            let root = oracle.roots()[0];
            o_roots.push(root);
            tr.observe_bytes(&root);
            crate::zc::um("root observe");
            let t = Instant::now();
            nonces.push(tr.grind_pow(sh.pow_bits[s]));
            tm.push((format!("grind {} bits before Q_{s}", sh.pow_bits[s]), secs(t)));
            crate::zc::um("grind 19 bits");
            let idx = draw_indices(tr, ls.n(), ls.t);
            let zeta: Vec<F> = tr.sample_f128_vec(ls.t);
            crate::zc::um("draw queries + zetas");

            // answer Q_s from O_s
            let t = Instant::now();
            let sel = sorted_unique(&idx);
            let src: &Oracle = if s == 0 { inp.oracle } else { prev.as_ref().unwrap() };
            let op = src.open(&sel);
            tm.push((format!("O_{s} query answers (rows, salts, multiproofs)"), secs(t)));
            crate::zc::um("query answers of the previous oracle (rows, multiproofs)");

            // new kernel: LAY-DP( k' + sum_q zeta_q Bas_s(Q_q), zero pads )
            let t = Instant::now();
            let pts: Vec<(usize, F)> = idx.iter().zip(&zeta).map(|(&p, &z)| (ls.domain.ambient(p), z)).collect();
            let mut kvec = bas_combination(ls.domain.dim, ls.k(), &pts);
            crate::zc::um("kupd: bas_combination returns");
            // R8 back end: `kvec += kp` happens inside the layout pass (ZC_KUPD_FUSE=0: the two passes)
            let kcols = if kvec.len() == ls.k() && kp.len() >= ls.k() && crate::envflag("ZC_KUPD_FUSE", true) {
                lay_dp_add(&kvec, Some(&kp), ls, nx, None)
            } else {
                use rayon::prelude::*;
                let kk = ls.k();
                kvec[..kk].par_chunks_mut(16384).zip(kp[..kk].par_chunks(16384)).for_each(|(a, b)| for i in 0..a.len() { a[i] = a[i] + b[i]; });
                crate::zc::um("kupd: kvec += kp");
                lay_dp(&kvec, ls, nx, None)
            };
            tm.push((format!("L{lv} kernel update (transposed transform of {} query rows) + LAY-DP", ls.t), secs(t)));
            crate::zc::um("kupd: LAY-DP of the kernel");

            if let Some(r) = run.as_mut() {
                let w: Vec<F> = (0..ls.m()).map(|c| fold_weight(ls.mu, c, &theta)).collect();
                for (&p, &z) in idx.iter().zip(&zeta) {
                    let row = opened_row(&op, ls.m(), p).expect("opened");
                    *r = *r + z * dot(&w, row);
                }
                assert_eq!(*r, dot(&cols, &kcols) + dot(&self.f2, &sigma2), "self check: stage {lv} start (switch {s})");
            }
            openings.push(op);

            // stage s+1 (dense)
            let t = Instant::now();
            let mask = stage_mask(nx.mu, &self.coins[s + 1]);
            let mut msgs = Vec::new();
            let (v2, kp2, th2) = {
                let run_ref = &mut run;
                let mut ask = |_: usize, c0: F, c2: F| -> F {
                    tr.observe_f128_slice(&[c0, c2]);
                    msgs.push((c0, c2));
                    let th = tr.sample_f128();
                    if let Some(r) = run_ref.as_mut() { let c1 = *r + c2; *r = c0 + c1 * th + c2 * th * th; }
                    th
                };
                run_dense_stage(DenseStage::new(cols, kcols, nx.k(), m1), nx.mu, &mask, &mut ask)
            };
            tm.push((format!("L{lv} fold stage ({} rows x {} lanes)", nx.k(), m1), secs(t)));
            fold_msgs.push(msgs);
            v = v2;
            kp = kp2;
            theta = th2;
            if !plain { self.sigma2_update(&mut sigma2, s + 1, &theta); }
            if let Some(r) = run { assert_eq!(r, dot(&v, &kp) + dot(&self.f2, &sigma2), "self check: end of stage {lv}"); }
            prev = Some(oracle);
            crate::zc::um("stage end: sigma2 update, glue (drops)");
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
        if plain {
            // ---- plain terminal (ZK_OFF >= 2): the folded last-level vector v goes in the clear. The verifier checks <v, k'> = claim
            // and, at every queried position, that the opened row of O_{S-1} folds to the codeword of v.
            tr.observe_f128_slice(&v);
            let t = Instant::now();
            nonces.push(tr.grind_pow(sh.pow_bits[s_n - 1]));
            tm.push((format!("grind {} bits before Q_{}", sh.pow_bits[s_n - 1], s_n - 1), secs(t)));
            let idx_last = draw_indices(tr, last.n(), last.t);
            let t = Instant::now();
            let op_last = o_last.open(&sorted_unique(&idx_last));
            tm.push(("terminal query answers (O_{S-1})".to_string(), secs(t)));
            if let Some(r) = run {
                assert_eq!(dot(&v, &kp), r, "self check: final decision (plain terminal)");
                let w: Vec<F> = (0..m_last).map(|c| fold_weight(last.mu, c, &theta)).collect();
                let ctx_a = BasisCtx::new(last.domain.dim);
                for &p in &idx_last {
                    let row = opened_row(&op_last, m_last, p).unwrap();
                    assert_eq!(dot(&v, &ctx_a.bas(n_s, last.domain.point(p))), dot(&w, row), "self check: terminal query {p} (plain terminal)");
                }
            }
            openings.push(op_last);
            self.timings = tm;
            return QOpenProof { w2_root: [0u8; 32], o_roots, fold_msgs, mu_prime: F::ZERO, u_a: v, u2: Vec::new(), nonces, openings, w2_open: Opening::default() };
        }
        assert_eq!(g_a.len(), n_s, "G_a must have been sampled at the last switch");
        crate::zc::uctx("T ");
        let mu_prime = dot(&g_a, &kp) + dot(&self.g2, &sigma2);
        tm.push(("terminal: mu' (merged blinders)".to_string(), secs(t)));
        grind_warm();
        tr.observe_f128(mu_prime);
        let gamma = tr.sample_f128();
        let u_a: Vec<F> = g_a.iter().zip(&v).map(|(&g, &x)| g + gamma * x).collect();
        let u2: Vec<F> = self.g2.iter().zip(&self.f2).map(|(&g, &x)| g + gamma * x).collect();
        tr.observe_f128_slice(&u_a);
        tr.observe_f128_slice(&u2);
        crate::zc::um("terminal: mu', gamma, u_a, u2");
        let t = Instant::now();
        nonces.push(tr.grind_pow(sh.pow_bits[s_n - 1]));
        crate::zc::um("grind 19 bits");
        tm.push((format!("grind {} bits before Q_{}", sh.pow_bits[s_n - 1], s_n - 1), secs(t)));
        let idx_last = draw_indices(tr, last.n(), last.t);
        let idx_w2 = draw_indices(tr, sh.w2.domain.n(), sh.w2.t);
        let t = Instant::now();
        let (sel_last, sel_w2) = (sorted_unique(&idx_last), sorted_unique(&idx_w2));
        let op_last = o_last.open(&sel_last); // m_last + 1 lanes: the m_last data lanes then the G_a lane
        let w2_open = self.w2.open(&sel_w2);  // 2 lanes: the W2 cell then the G2 cell
        tm.push(("terminal query answers (O_{S-1}|G_a, W2|G2)".to_string(), secs(t)));
        crate::zc::um("terminal query answers");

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
        QOpenProof { w2_root: self.w2_root(), o_roots, fold_msgs, mu_prime, u_a, u2, nonces, openings, w2_open }
    }
}
