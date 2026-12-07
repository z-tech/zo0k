//! qopen_front_adapter: converts the front end's outputs (`DESIGN_Q/frontend/qfe_front.rs`: `Hlc`, `Stats`, `aux`, the coins) into the
//! opening's inputs (`qopen_fold::L0Kernel`, `aux_f2`, `aux_sigma2`, `mu`, carried rows). UNPROVED prototype.
//!
//! `qfe_front.rs` is an example of the scratch `flock-prover` tree (it includes `q4_triple.rs`, needs `flock_prover::challenger`, rayon pools
//! and Flock's kernels) and cannot be built inside this crate without editing it; the structs below therefore MIRROR its private structs
//! field by field (`FrontHlc` = `Hlc`, `FrontStats` = `Stats`); a harness inside the scratch tree fills them from a `FrontOut`.
//!
//! Layout agreed between the two sides (each point checked against qfe_front.rs and `qopen_fold::claim_from_point`):
//!  * points: `x_c`, `x_ab` have 25 coordinates, low bit first: lane (5), `c_hi` (2), block (16), sub-instance (2); `eq` tables have index
//!    bit j = coordinate j (`qfe_front::eqtab` = `open_sigma::eq_table`);
//!  * statistics: `s[lane * 128 + v]`, combined over sub-instances AND `c_hi` AND blocks (qfe's `Stats.s_c`, `Stats.s_ab`; NOT the
//!    `*_sub` forms): this is `L0Claim.s`;
//!  * images: `Stats.img_c`, `Stats.img_ab` = `Lambda_iota(beta_b)`, `beta_b = x^b` (`qopen_code::beta`) = `L0Claim.lam`. `Hlc.lam_*` are
//!    the Frobenius coefficients `lam_k`; they go to the verifier (`qverify_factored::link_spec_from_front`), not to the prover;
//!  * `sig1_coins` in coin order: coin `t` -> carried row `t mod C_0`, lane `t div C_0` (`kernel.carried[row * m0 + lane]`);
//!  * aux cells `rho_sq, s_sq, q_1..q_127` -> `aux_f2`; `sig2_aux` -> `aux_sigma2`; `Hlc.mu` -> the claim `mu`.
use crate::qopen_code::F;
use crate::qopen_fold::{L0Claim, L0Kernel, claim_from_point};
use crate::qopen_params::OpenShape;

/// mirror of `qfe_front::Hlc`
#[derive(Clone, Debug)]
pub struct FrontHlc { pub x_c: Vec<F>, pub x_ab: Vec<F>, pub lam_c: Vec<F>, pub lam_ab: Vec<F>, pub sig1_coins: Vec<F>, pub sig2_aux: Vec<F>, pub mu: F }

/// the part of `qfe_front::Stats` the opening consumes (`s_*_sub` are the per-sub-instance forms, not used)
#[derive(Clone, Debug)]
pub struct FrontStats { pub s_ab: Vec<F>, pub s_c: Vec<F>, pub img_ab: Vec<F>, pub img_c: Vec<F> }

pub struct OpenInputs {
    pub kernel: L0Kernel,
    pub aux_f2: Vec<F>,
    pub aux_sigma2: Vec<F>,
    /// the opening's initial claim (`Hlc.mu`)
    pub mu: F,
}

/// coins (coin order) -> the `C_0 x m0` carried rows, row-major, coin `t` at row `t mod C_0`, lane `t div C_0` (`Coins::to_carried`)
pub fn carried_from_coins(coins: &[F], c0: usize, m0: usize) -> Vec<F> {
    assert!(coins.len() <= c0 * m0, "{} coins do not fit {} carried rows of {} lanes", coins.len(), c0, m0);
    let mut c = vec![F::ZERO; c0 * m0];
    for (t, v) in coins.iter().enumerate() { c[(t % c0) * m0 + t / c0] = *v; }
    c
}

/// Front-end outputs -> opening inputs. Claim order: AB, C (the opening is symmetric in the claims).
pub fn adapt(shape: &OpenShape, h: &FrontHlc, st: &FrontStats, aux: &[F]) -> OpenInputs {
    let (l0, g, m0) = (&shape.levels[0], shape.geom, shape.m0());
    let npts = m0.trailing_zeros() as usize + g.hrows.trailing_zeros() as usize + g.log_blocks + 2;
    assert_eq!(h.x_c.len(), npts, "x^C length");
    assert_eq!(h.x_ab.len(), npts, "x^AB length");
    for (n, v) in [("img_ab", &st.img_ab), ("img_c", &st.img_c)] { assert_eq!(v.len(), 128, "{n}"); }
    for (n, v) in [("s_ab", &st.s_ab), ("s_c", &st.s_c)] { assert_eq!(v.len(), m0 * 128, "{n}: lane-bank layout lane*128+v"); }
    assert_eq!(aux.len(), shape.w2.n_aux, "aux cells");
    assert_eq!(h.sig2_aux.len(), shape.w2.n_aux, "sigma2 on aux");
    let cl = |x: &[F], img: &[F], s: &[F]| -> L0Claim { claim_from_point(&g, m0, x, img.to_vec(), s.to_vec()) };
    let claims = vec![cl(&h.x_ab, &st.img_ab, &st.s_ab), cl(&h.x_c, &st.img_c, &st.s_c)];
    OpenInputs { kernel: L0Kernel { claims, carried: carried_from_coins(&h.sig1_coins, l0.c, m0) }, aux_f2: aux.to_vec(), aux_sigma2: h.sig2_aux.clone(), mu: h.mu }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::open_sigma::eq_table;
    use crate::open_stat::bit;
    use crate::qopen_bridge::*;
    use crate::qopen_code::QRand;
    use crate::qopen_fold::{l0_gram, l0_stats_naive};
    use crate::qopen_params::{L0Geom, OpenShape};
    use crate::qopen_prover::{L0Input, QOpenProver};
    use crate::qopen_standin::build_standin;
    use crate::qverify_fold::{Statement, verify_with_challenger};
    use crate::qverify_params::Params;
    use std::sync::Arc;

    /// qfe_front's statistic formulas (tail(), "statistics in lane-bank form"), re-implemented from the z-fold / bank inputs, applied to a
    /// reduced-size message. `rows_fold(k, h, lane, v)` = sum_i eq_i * bit_v(M0[(k nblk + i) hrows + h][lane]) is what `zvec` / the bank hold.
    fn qfe_stat(m0: usize, g: L0Geom, msg: &[F], x: &[F], c_side: bool) -> Vec<F> {
        let lb = m0.trailing_zeros() as usize;
        let cb = lb + g.hrows.trailing_zeros() as usize;
        let nb = g.log_blocks;
        // C: the point is x = r[1..]; AB: x_ab = (rl[..cb], rho-block, rl[cb..]) — in both, the same slots hold the same roles
        let (w_hi, ek, blk) = (eq_table(&x[lb..cb]), eq_table(&x[cb + nb..]), eq_table(&x[cb..cb + nb]));
        let _ = c_side;
        let mut s = vec![F::ZERO; m0 * 128];
        for k in 0..g.nsub {
            for (h, wh) in w_hi.iter().enumerate() { for lane in 0..m0 {
                for v in 0..128 {
                    let mut fold = F::ZERO; // zvec^(k)[v + 128 (lane + m0 h)]
                    for i in 0..g.nblk() { if bit(msg[((k * g.nblk() + i) * g.hrows + h) * m0 + lane], v) { fold = fold + blk[i]; } }
                    s[lane * 128 + v] = s[lane * 128 + v] + ek[k] * *wh * fold;
                }
            } }
        }
        s
    }

    #[test]
    fn adapter_matches_front_layout_and_opening_verifies() {
        let seed = 11u8;
        let sh = params_to_shape(&Params::reduced_a(), L0Geom { nsub: 3, log_blocks: 3, hrows: 2 });
        let m0 = sh.m0();
        let (si, _) = build_standin(&sh, seed, 2, false);
        let mut r = QRand::from_seed([seed + 100; 32]);
        let npts = 2 + 1 + 3 + 2;
        let (x_c, x_ab) = (r.vec(npts), r.vec(npts));
        let coins = r.vec(sh.levels[0].c * m0 - 1);
        let aux = r.vec(sh.w2.n_aux);
        let hlc = FrontHlc { x_c: x_c.clone(), x_ab: x_ab.clone(), lam_c: r.vec(128), lam_ab: r.vec(128), sig1_coins: coins.clone(), sig2_aux: r.vec(sh.w2.n_aux), mu: F::ZERO };
        let st = FrontStats { s_ab: qfe_stat(m0, sh.geom, &si.msg, &x_ab, false), s_c: qfe_stat(m0, sh.geom, &si.msg, &x_c, true), img_ab: r.vec(128), img_c: r.vec(128) };
        let oi = adapt(&sh, &hlc, &st, &aux);
        // statistics in the opening's definition equal the front end's lane-bank form
        for cl in &oi.kernel.claims {
            let want = l0_stats_naive(&sh.geom, m0, &si.msg, cl);
            assert!(want == cl.s, "lane-bank statistic differs from the definition");
        }
        // carried layout: coin t at row t mod C0, lane t div C0
        let c0 = sh.levels[0].c;
        for (t, c) in coins.iter().enumerate() { assert!(oi.kernel.carried[(t % c0) * m0 + t / c0] == *c); }
        // honest claim for this message (carried rows of the message hold the coins in the same layout)
        let mut msg = si.msg.clone();
        let ca = sh.levels[0].carried_at();
        msg[ca * m0..(ca + c0) * m0].copy_from_slice(&carried_from_coins(&coins, c0, m0));
        let gm = l0_gram(m0, &oi.kernel);
        let mut mu = crate::open_stat::dot(&oi.aux_f2, &oi.aux_sigma2);
        for c in 0..m0 { mu = mu + gm[c * m0 + c]; }
        mu = mu + crate::open_stat::dot(&msg[ca * m0..(ca + c0) * m0], &oi.kernel.carried);
        // the body statistics came from si.msg's body rows (unchanged); commit the message with the coin carried rows
        let enc = crate::qopen_code::encode_sixteenths(&msg, m0, sh.levels[0].domain.dim, 6);
        let mut salts = vec![0u8; sh.levels[0].n() * 16];
        r.fill(&mut salts);
        let oracle = crate::qopen_merkle::Oracle::commit(enc, sh.levels[0].domain.clone(), salts);
        let mut pr = QOpenProver::new(sh.clone(), QRand::from_seed([seed; 32]), &oi.aux_f2);
        let w1 = oracle.roots();
        // integrated order: the front end absorbs the W2 root after eta and leaves the transcript after eta'; qopen starts there
        let mut tr = front_prefix(&w1, &pr.w2_root());
        let inp = L0Input { msg: &msg, msg_tail: &[], oracle: &oracle, kernel: &oi.kernel, aux_sigma2: &oi.aux_sigma2 };
        let pf = pr.prove(&mut tr, &inp, Some(mu)); // self-check mode replays the claim chain and panics on any mismatch
        let p = shape_to_params(&sh, 9);
        let qp = to_qverify_proof(&pf, &w1, &vec![F::ONE; 9]);
        let stmt = Statement { mu, kernel0: Arc::new(QopenKernel::new(sh.clone(), oi.kernel.clone())), sigma2: statement_sigma2(&sh, &oi.aux_sigma2) };
        verify_with_challenger(&p, &stmt, &qp, &mut front_prefix(&w1, &pf.w2_root)).expect("verifier accepts");
        let mut bad = stmt.clone(); bad.mu = bad.mu + F::ONE;
        assert!(verify_with_challenger(&p, &bad, &qp, &mut front_prefix(&w1, &pf.w2_root)).is_err());
        let _ = OpenShape::design_q;
    }
}
