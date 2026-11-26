//! qverify: proof-size accountant. Builds a SHAPE-ONLY proof at the full Design Q parameters (every length exactly as an honest proof
//! would have it, since lengths depend only on `Params` and on the Fiat-Shamir queries; cells, salts and hashes are placeholders, so
//! it does NOT verify), serialises it with `Proof::to_bytes`, and compares with the byte model of `DESIGN_Q_CHECK/qprofile.py`
//! (`bytes_model`, as printed in `PROTO/qverify_params_python.txt`).
use crate::qverify_code::F;
use crate::qverify_fold::absorb_roots;
use crate::qverify_merkle::forest_proof_len;
use crate::qverify_params::Params;
use crate::qverify_proof::{Opening, Proof};
use crate::qverify_transcript::{draw_queries, new_challenger};
use flock_core::challenger::Challenger;

/// The author's estimate (`DESIGN_Q/protocol/q_shape.py`, output `q_shape.out`, INTERFACES 0.3 section 5): 471,747 bytes.
pub const AUTHOR_MODEL: [(&str, f64); 13] = [
    ("L0 opened cells", 138_752.0),
    ("L0 salts", 4_336.0),
    ("L0 siblings", 98_573.0),
    ("later levels+W2+G2+G_a cells", 94_608.0),
    ("later salts", 10_848.0),
    ("later siblings", 110_886.0),
    ("roots", 224.0),
    ("front msgs cells", 2_608.0),
    ("fold msgs", 544.0),
    ("1 cell (mu')", 16.0),
    ("terminal N_S cells (u_a)", 5_936.0),
    ("W2 explicit K2 cells (u2)", 4_384.0),
    ("proof-of-work nonces", 32.0),
];

/// P(no draw lands in a fixed set of `s` of the `n` positions) for `t` draws: with replacement `(1 - s/n)^t`; distinct draws (the
/// author's convention) `prod_{i<t} (n - s - i)/(n - i)`.
fn p_none(n: usize, s: usize, t: usize, replacement: bool) -> f64 {
    if replacement {
        (1.0 - s as f64 / n as f64).powi(t as i32)
    } else {
        (0..t).map(|i| (n - s - i) as f64 / (n - i) as f64).product()
    }
}
fn exp_distinct(n: usize, t: usize, replacement: bool) -> f64 {
    if replacement { n as f64 * (1.0 - p_none(n, 1, t, true)) } else { t as f64 }
}
/// Exact expectation (no sampling) of the number of siblings of a multiproof of `t` draws over the forest `dom`:
/// per pair of sibling nodes of height h (2^h leaves each), 2 [P(sibling inactive) - P(both inactive)].
fn exp_siblings(dom: &crate::qverify_code::Domain, t: usize, replacement: bool) -> f64 {
    let n = dom.n();
    let mut tot = 0.0;
    for &(_, len) in &dom.trees {
        let lg = len.trailing_zeros() as usize;
        for h in 0..lg {
            let s = 1usize << h;
            let pairs = (len >> (h + 1)) as f64;
            tot += pairs * 2.0 * (p_none(n, s, t, replacement) - p_none(n, 2 * s, t, replacement));
        }
    }
    tot
}

/// INDEPENDENT SECOND COUNT: the expected bytes by category, computed analytically from `Params` (no transcript, no sampling, no python).
pub fn expected_breakdown(p: &Params, replacement: bool) -> Vec<(&'static str, f64)> {
    let s_n = p.s();
    let l0 = &p.levels[0];
    let d0 = exp_distinct(l0.domain.n(), l0.t, replacement);
    let (mut lc, mut ls, mut lsib) = (0.0, 0.0, 0.0);
    for lv in &p.levels[1..] {
        let d = exp_distinct(lv.domain.n(), lv.t, replacement);
        lc += d * lv.m() as f64;
        ls += d;
        lsib += exp_siblings(&lv.domain, lv.t, replacement);
    }
    let last = &p.levels[s_n - 1];
    let dl = exp_distinct(last.domain.n(), last.t, replacement); // G_a on the last level's positions
    let d2 = exp_distinct(p.w2.domain.n(), p.w2.t, replacement);
    lc += dl + 2.0 * d2;
    ls += dl + 2.0 * d2;
    lsib += exp_siblings(&last.domain, last.t, replacement) + 2.0 * exp_siblings(&p.w2.domain, p.w2.t, replacement);
    // roots: O_0 (two trees), O_1..O_{S-1}, G_a (last level's trees), W2 and G2
    let roots = p.levels.iter().map(|l| l.domain.trees.len()).sum::<usize>() + last.domain.trees.len() + 2 * p.w2.domain.trees.len();
    let sum_mu: usize = p.levels.iter().map(|l| l.mu).sum();
    vec![
        ("L0 opened cells", 16.0 * d0 * l0.m() as f64),
        ("L0 salts", 16.0 * d0),
        ("L0 siblings", 32.0 * exp_siblings(&l0.domain, l0.t, replacement)),
        ("later levels+W2+G2+G_a cells", 16.0 * lc),
        ("later salts", 16.0 * ls),
        ("later siblings", 32.0 * lsib),
        ("roots", 32.0 * (roots as f64)),
        ("front msgs cells", 16.0 * p.front_cells as f64),
        ("fold msgs", 32.0 * sum_mu as f64),
        ("1 cell (mu')", 16.0),
        ("terminal N_S cells (u_a)", 16.0 * p.n_s() as f64),
        ("W2 explicit K2 cells (u2)", 16.0 * p.k2() as f64),
        ("proof-of-work nonces", 8.0 * s_n as f64),
    ]
}

fn placeholder_open(cells: usize, rows: usize, siblings: usize) -> Opening {
    Opening { cells: vec![F::ZERO; cells], salts: vec![[0u8; 16]; rows], siblings: vec![[0u8; 32]; siblings] }
}

/// Shape-only proof; queries come from a transcript seeded by `seed` and chained on the placeholder roots like the real flow.
pub fn synthetic_proof(p: &Params, seed: u64) -> Proof {
    let s_n = p.s();
    let mut ch = new_challenger();
    ch.observe_bytes(&seed.to_le_bytes());
    let mut pr = Proof {
        w1_roots: vec![[0u8; 32]; p.levels[0].domain.trees.len()],
        w2_roots: vec![[0u8; 32]; p.w2.domain.trees.len()],
        front_cells: vec![F::ZERO; p.front_cells],
        ..Default::default()
    };
    for s in 0..s_n {
        let lv = &p.levels[s];
        pr.folds.push(vec![[F::ZERO; 2]; lv.mu]);
        ch.observe_f128_slice(&vec![F::ZERO; 2 * lv.mu]);
        ch.observe_bytes(&(s as u64).to_le_bytes()); // stands for the roots / challenges of the round
        pr.nonces.push(0);
        if s + 1 < s_n {
            let roots = vec![[0u8; 32]; p.levels[s + 1].domain.trees.len()];
            absorb_roots(&mut ch, &roots);
            pr.next_roots.push(roots);
            let (_, d) = draw_queries(&mut ch, lv.domain.n(), lv.t);
            pr.open.push(placeholder_open(d.len() * lv.m(), d.len(), forest_proof_len(&lv.domain, &d)));
        } else {
            pr.ga_roots = vec![[0u8; 32]; lv.domain.trees.len()];
            pr.g2_roots = vec![[0u8; 32]; p.w2.domain.trees.len()];
            pr.u_a = vec![F::ZERO; p.n_s()];
            pr.u2 = vec![F::ZERO; p.k2()];
            let (_, d) = draw_queries(&mut ch, lv.domain.n(), lv.t);
            let (_, d2) = draw_queries(&mut ch, p.w2.domain.n(), p.w2.t);
            pr.open.push(placeholder_open(d.len() * lv.m(), d.len(), forest_proof_len(&lv.domain, &d)));
            pr.ga_open = placeholder_open(d.len(), d.len(), forest_proof_len(&lv.domain, &d));
            pr.w2_open = placeholder_open(d2.len(), d2.len(), forest_proof_len(&p.w2.domain, &d2));
            pr.g2_open = placeholder_open(d2.len(), d2.len(), forest_proof_len(&p.w2.domain, &d2));
        }
    }
    pr
}
