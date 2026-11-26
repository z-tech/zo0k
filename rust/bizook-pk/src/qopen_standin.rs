//! qopen_standin: STAND-IN inputs for the opening prover where the front end is not yet available (random level-0 message, random
//! kernel generators, statistics computed from the message). The interfaces are the real ones (`qopen_prover::L0Input`); only the
//! VALUES are random. A real front end supplies: the packed witness rows (and the pad rows), the claims' block tensors `e`, the
//! generators of the per-cell F2-linear maps (bridge + link operands), the bit-slice statistics (captured from its own passes; the
//! standalone four-Russians pass used here costs about 0.4 s per claim at full size and is NOT part of the opening), and the aux cells.
use crate::open_stat::dot;
use crate::qopen_code::*;
use crate::qopen_fold::*;
use crate::qopen_merkle::Oracle;
use crate::qopen_params::OpenShape;

pub struct Standin {
    pub msg: Vec<F>,
    pub oracle: Oracle,
    pub kernel: L0Kernel,
    pub aux_f2: Vec<F>,
    pub aux_sigma2: Vec<F>,
    /// honest claim `<msg, sigma1> + <f2, sigma2>` (from the Gram matrix, dense-free)
    pub claim0: F,
}

/// Stand-in claims: random cell points (`claim_from_point`, the real eq structure) and random `Lambda` images; the lane-bank statistics
/// are computed from the message by the standalone four-Russians pass (`mfr_stats`) or from the definition (reduced sizes). The wall
/// time of the standalone statistic of one claim is returned in `stat_seconds` (NOT part of the opening).
pub fn build_standin(shape: &OpenShape, seed: u8, claims: usize, mfr_stats: bool) -> (Standin, Vec<f64>) {
    let mut r = QRand::from_seed([seed; 32]);
    let l0 = &shape.levels[0];
    let (m0, g) = (l0.m(), shape.geom);
    let msg = r.vec(l0.k() * m0);
    let npts = m0.trailing_zeros() as usize + g.hrows.trailing_zeros() as usize + g.log_blocks + 2;
    let mut stat_seconds = vec![];
    let cl: Vec<L0Claim> = (0..claims).map(|_| {
        let x = r.vec(npts);
        let lam = r.vec(128);
        let mut c = claim_from_point(&g, m0, &x, lam, vec![]);
        let t = std::time::Instant::now();
        c.s = if mfr_stats { l0_s_from_a(m0, &l0_stat_a_mfr(&g, m0, &msg, &l0_row_weights(&c, &g))) } else { l0_stats_naive(&g, m0, &msg, &c) };
        stat_seconds.push(t.elapsed().as_secs_f64());
        c
    }).collect();
    let kernel = L0Kernel { claims: cl, carried: r.vec(l0.c * m0) };
    let enc = encode_sixteenths(&msg, m0, l0.domain.dim, 6);
    let mut salts = vec![0u8; l0.n() * 16];
    r.fill(&mut salts);
    let oracle = Oracle::commit(enc, l0.domain.clone(), salts);
    let aux_f2 = r.vec(shape.w2.n_aux);
    let aux_sigma2 = r.vec(shape.w2.n_aux);
    // honest claim: <body, sigma1> = trace of the Gram matrix, plus carried rows, plus <aux_f2, aux_sigma2>
    let gm = l0_gram(m0, &kernel);
    let mut claim0 = dot(&aux_f2, &aux_sigma2);
    for c in 0..m0 { claim0 = claim0 + gm[c * m0 + c]; }
    claim0 = claim0 + dot(&msg[l0.carried_at() * m0..(l0.carried_at() + l0.c) * m0], &kernel.carried);
    (Standin { msg, oracle, kernel, aux_f2, aux_sigma2, claim0 }, stat_seconds)
}
