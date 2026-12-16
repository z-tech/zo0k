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
#[allow(dead_code)] pub struct FrontHlc { pub x_c: Vec<F>, pub x_ab: Vec<F>, pub lam_c: Vec<F>, pub lam_ab: Vec<F>, pub sig1_coins: Vec<F>, pub sig2_aux: Vec<F>, pub mu: F }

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
