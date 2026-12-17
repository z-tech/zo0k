// Design Q FRONT END (PROTOCOL_Q steps 2 to 9, INTERFACES rows 2 to 14): prover, the verifier's recomputation, and checks.
// UNPROVED PROTOTYPE. Packed Zook and Design Q have no proof; a passing check is evidence of completeness and of the algebra only.
//
// Layers:
//   generic core   `Zc` (masked zero-check adapter: combines three sub-instance kernels' messages, adds the masks) and `tail`
//                  (product gadget, masked lincheck on triples, link chain, squaring check, hidden linear claim, statistics);
//                  `verify_front` (what the verifier recomputes). Parametrised by (KS, CB, NB, LB), the skip domain and the pins,
//                  so the same code runs the reference's toy shapes.
//   toy kernels    dense sub-instance zero-check in Flock's message format (P^AB, P^C on Lambda; (G(1), G(inf)); final a, b).
//   real kernels   Flock's round-1 projection and zero-check at m = 30, called directly (no lincheck of Flock's), three in lockstep;
//                  Flock's stripe fold for the three z-folds; `transpose_triple` of q4_triple.rs for the circuit.
// Modes:
//   toy <vectors.txt>          messages, claim data and statistics equal the Python reference's (export_ref_vectors.py)
//   check [none|z|a|zero]      full size once: verifier recomputation, dense hidden linear claim, slow-path recomputation of every
//                              zero-check round, statistics on sampled lanes, prove_fast_core replay; optional corrupted witness
//   time <runs>                single-thread time of the front end against three plain prove_fast_core runs, alternating
// env (real modes): source env1t.sh; FLOCK_WIDE_M=30 Q_SKIP_L0_COMMIT=1
use flock_core::field::{F128, F256Unreduced, PHI_8_TABLE};
use flock_core::hash::HashKind;
use flock_core::zerocheck::{self, PaddingSpec};
use flock_prover::challenger::{Challenger, FsChallenger};
use flock_prover::r1cs_hashes::blake3::Compression;
use std::sync::Mutex;
use std::time::Instant;

#[path = "/work/zx9-nzmatched/src/q4_triple.rs"]
mod q4;

type F = F128;
const Z0: F = F128::ZERO;
const ONE: F = F128::ONE;
fn sq(x: F) -> F { x * x }
fn fx(v: u128) -> F { F128 { lo: v as u64, hi: (v >> 64) as u64 } }
fn xf(x: F) -> u128 { x.lo as u128 | (x.hi as u128) << 64 }
fn dot(a: &[F], b: &[F]) -> F {
    debug_assert_eq!(a.len(), b.len());
    let mut acc = F256Unreduced::ZERO;
    for (x, y) in a.iter().zip(b) { acc ^= x.mul_unreduced(*y); }
    acc.reduce()
}
fn prod(a: &[F]) -> F { a.iter().fold(ONE, |x, y| x * *y) }
fn horner(c: &[F], x: F) -> F { c.iter().rev().fold(Z0, |acc, v| acc * x + *v) }
/// (x, x^2, x^4, .., x^(2^127))
fn orbit(x: F) -> Vec<F> { let mut o = Vec::with_capacity(128); let mut c = x; for _ in 0..128 { o.push(c); c = sq(c); } o }
/// index into an orbit for Frob^-k
fn fi(k: usize) -> usize { (128 - k) % 128 }
/// eq(pt, .) on the cube; index bit j belongs to pt[j]
fn eqtab(pt: &[F]) -> Vec<F> {
    let mut t = vec![ONE];
    for p in pt { let n = t.len(); let mut u = Vec::with_capacity(2 * n); for e in &t { u.push(*e * (ONE + *p)); } for e in &t { u.push(*e * *p); } t = u; }
    t
}
fn eqpt(a: &[F], b: &[F]) -> F { a.iter().zip(b).fold(ONE, |r, (x, y)| r * (ONE + *x + *y)) }
/// trace-dual basis of beta_v = x^v: Tr(beta_u * dual_v) = [u = v]
fn trace_dual() -> Vec<F> {
    let mut tmask = 0u128;
    for i in 0..128 { let t = orbit(fx(1 << i)).iter().fold(Z0, |a, b| a + *b); assert!(t == Z0 || t == ONE); if t == ONE { tmask |= 1 << i; } }
    let tr = |x: F| (xf(x) & tmask).count_ones() & 1;
    let mut a: Vec<(u128, u128)> = (0..128).map(|u| { let mut g = 0u128; for v in 0..128 { if tr(fx(1 << u) * fx(1 << v)) == 1 { g |= 1 << v; } } (g, 1u128 << u) }).collect();
    for col in 0..128 {
        let piv = (col..128).find(|&r| (a[r].0 >> col) & 1 == 1).expect("Gram matrix singular");
        a.swap(col, piv);
        let (x, y) = a[col];
        for r in 0..128 { if r != col && (a[r].0 >> col) & 1 == 1 { a[r].0 ^= x; a[r].1 ^= y; } }
    }
    let dual: Vec<F> = a.iter().map(|r| fx(r.1)).collect();
    for (u, v) in [(0usize, 0usize), (1, 5), (77, 77), (127, 127), (5, 1)] { assert_eq!(tr(fx(1 << u) * dual[v]), (u == v) as u32); }
    dual
}
/// Public constants of the link: the dual basis and Frob^-k(beta_b) (index k * 128 + b).
struct LinkConst { dual: Vec<F>, finvb: Vec<F> }
impl LinkConst {
    fn new() -> Self {
        let orbs: Vec<Vec<F>> = (0..128).map(|b| orbit(fx(1 << b))).collect();
        let mut finvb = vec![Z0; 128 * 128];
        for k in 0..128 { for b in 0..128 { finvb[k * 128 + b] = orbs[b][fi(k)]; } }
        LinkConst { dual: trace_dual(), finvb }
    }
    /// the 128 images Lambda(beta_b) of Lambda(X) = sum_k lam_k Frob^-k(X)
    fn images(&self, lam: &[F]) -> Vec<F> {
        let mut acc = vec![F256Unreduced::ZERO; 128];
        for k in 0..128 { let row = &self.finvb[k * 128..(k + 1) * 128]; for b in 0..128 { acc[b] ^= lam[k].mul_unreduced(row[b]); } }
        acc.into_iter().map(|x| x.reduce()).collect()
    }
}
/// omega_k = sum_v coef_v Frob^-k(w_v), k < 128 (coef = dual basis: link_omega; coef = beta_v: link_tsum)
/// T9e: the 128 orbits are computed interleaved (step i squares all 128 values: independent chains, throughput- instead of
/// latency-bound) and stored step-major (`orb[i][v] = w_v^(2^i)`), so each output is a contiguous 128-term dot product.
/// Same field values as the incumbent's orbit-by-orbit loop (identical products, XOR accumulation is order-independent).
fn frob_sum(coef: &[F], w: &[F]) -> Vec<F> {
    let n = w.len();
    assert_eq!(coef.len(), n);
    let mut orb = vec![Z0; 128 * n];
    orb[..n].copy_from_slice(w);
    for i in 1..128 { let (prev, cur) = orb[(i - 1) * n..(i + 1) * n].split_at_mut(n); for v in 0..n { cur[v] = sq(prev[v]); } }
    (0..128).map(|k| { let row = &orb[fi(k) * n..(fi(k) + 1) * n]; let mut acc = F256Unreduced::ZERO; for v in 0..n { acc ^= coef[v].mul_unreduced(row[v]); } acc.reduce() }).collect()
}
/// The incumbent's orbit-by-orbit form (T9e stage comparison only: T9E_MODE=old).
fn frob_sum_old(coef: &[F], w: &[F]) -> Vec<F> {
    let orbs: Vec<Vec<F>> = w.iter().map(|x| orbit(*x)).collect();
    (0..128).map(|k| { let i = fi(k); let mut acc = F256Unreduced::ZERO; for v in 0..128 { acc ^= coef[v].mul_unreduced(orbs[v][i]); } acc.reduce() }).collect()
}
/// T9E_MODE: old (incumbent, serial), serial (default: interleaved orbits, serial calls), par (interleaved, four rayon workers; measured no median gain).
fn t9e_mode() -> u8 {
    static M: std::sync::LazyLock<u8> = std::sync::LazyLock::new(|| match std::env::var("T9E_MODE").as_deref() { Ok("old") => 0, Ok("par") => 2, _ => 1 });
    *M
}
/// T9e: four independent `frob_sum`s on separate rayon workers.
fn frob_sum4(a: (&[F], &[F]), b: (&[F], &[F]), c: (&[F], &[F]), d: (&[F], &[F])) -> (Vec<F>, Vec<F>, Vec<F>, Vec<F>) {
    match t9e_mode() {
        0 => (frob_sum_old(a.0, a.1), frob_sum_old(b.0, b.1), frob_sum_old(c.0, c.1), frob_sum_old(d.0, d.1)),
        1 => (frob_sum(a.0, a.1), frob_sum(b.0, b.1), frob_sum(c.0, c.1), frob_sum(d.0, d.1)),
        _ => {
            let ((x, y), (z, u)) = rayon::join(|| rayon::join(|| frob_sum(a.0, a.1), || frob_sum(b.0, b.1)), || rayon::join(|| frob_sum(c.0, c.1), || frob_sum(d.0, d.1)));
            (x, y, z, u)
        }
    }
}
fn betas() -> Vec<F> { (0..128).map(|v| fx(1 << v)).collect() }

// ---------------------------------------------------------------------------------------------------------------------------------
// Parameters, skip domain, coins
// ---------------------------------------------------------------------------------------------------------------------------------
#[derive(Clone)]
struct Par { ks: usize, cb: usize, nb: usize, lb: usize, pins: Vec<F>, nmsg: usize }
impl Par {
    fn vh(&self) -> usize { 7 - self.ks }
    fn l(&self) -> usize { self.vh() + self.cb + self.nb + 2 }
    fn l2(&self) -> usize { self.cb + 2 }
    fn jb(&self) -> usize { 128 << self.cb }
    fn ncoins(&self) -> usize { self.nmsg + 3 * self.l() + 3 + 2 * self.l2() }
}
struct Dom { s: Vec<F>, lam: Vec<F>, all: Vec<F>, dinv_s: Vec<F>, dinv_l: Vec<F>, dinv_all: Vec<F>, vs_lam: Vec<F> }
fn dinv(nodes: &[F]) -> Vec<F> {
    nodes.iter().enumerate().map(|(i, &x)| { let mut d = ONE; for (j, &y) in nodes.iter().enumerate() { if j != i { d *= x + y; } } d.inv() }).collect()
}
fn lagw(nodes: &[F], dinv: &[F], z: F) -> Vec<F> {
    let n = nodes.len();
    let mut pre = vec![ONE; n + 1];
    for i in 0..n { pre[i + 1] = pre[i] * (z + nodes[i]); }
    let mut suf = ONE;
    let mut w = vec![Z0; n];
    for i in (0..n).rev() { w[i] = pre[i] * suf * dinv[i]; suf *= z + nodes[i]; }
    w
}
impl Dom {
    fn new(s: Vec<F>, lam: Vec<F>) -> Self {
        let all: Vec<F> = s.iter().chain(lam.iter()).cloned().collect();
        let vs_lam = lam.iter().map(|&x| s.iter().fold(ONE, |a, &y| a * (x + y))).collect();
        Dom { dinv_s: dinv(&s), dinv_l: dinv(&lam), dinv_all: dinv(&all), s, lam, all, vs_lam }
    }
    /// Lagrange basis of S at z
    fn lag_s(&self, z: F) -> Vec<F> { lagw(&self.s, &self.dinv_s, z) }
    /// Lagrange basis of Lambda at z (degree < |Lambda|)
    fn lag_l(&self, z: F) -> Vec<F> { lagw(&self.lam, &self.dinv_l, z) }
    /// weights of the Lambda values for the polynomial of degree < 2|S| that vanishes on S
    fn lag_comb(&self, z: F) -> Vec<F> { lagw(&self.all, &self.dinv_all, z)[self.s.len()..].to_vec() }
    fn vs(&self, z: F) -> F { self.s.iter().fold(ONE, |a, &y| a * (z + y)) }
}
/// Everything the later front-end steps need from round one's challenge (z for the univariate skip; a curve point P for the
/// AG skip): the 64 weights that fold A and B (`la`), the 64 weights of the C bits (`lc`), the weights of the round-one message
/// cells in the running claim (`wmsg`), and the coefficients of the mask coins in that claim's mask term (`wmask`).
#[derive(Clone)]
struct R1Ev { la: Vec<F>, lc: Vec<F>, wmsg: Vec<F>, wmask: Vec<F> }
impl R1Ev {
    fn rs(dom: &Dom, z: F) -> Self {
        let la = dom.lag_s(z);
        let vs = dom.vs(z);
        let mut zp = ONE;
        let wmask = (0..la.len()).map(|_| { let w = vs * zp; zp *= z; w }).collect();
        R1Ev { lc: la.clone(), la, wmsg: dom.lag_comb(z), wmask }
    }
}
/// Front-end coins in the order of INTERFACES section 2, plus the W2 coin rho_sq.
#[derive(Clone)]
struct Coins { list: Vec<F>, rho_sq: F }
impl Coins {
    fn g<'a>(&'a self, p: &Par) -> &'a [F] { &self.list[..p.nmsg] }
    fn zcm<'a>(&'a self, p: &Par) -> &'a [F] { &self.list[p.nmsg..p.nmsg + 3 * p.l()] }
    fn gad(&self, p: &Par) -> (F, F, F) { let o = p.nmsg + 3 * p.l(); (self.list[o], self.list[o + 1], self.list[o + 2]) }
    fn lcm<'a>(&'a self, p: &Par) -> &'a [F] { let o = p.nmsg + 3 * p.l() + 3; &self.list[o..o + 2 * p.l2()] }
    /// from the carried rows of O_0 (C_0 rows of m_0 lanes, row-major): coin t at lane t div C_0, row t mod C_0
    fn from_carried(p: &Par, carried: &[F], c0: usize, m0: usize, rho_sq: F) -> Self {
        assert_eq!(carried.len(), c0 * m0);
        Coins { list: (0..p.ncoins()).map(|t| carried[(t % c0) * m0 + t / c0]).collect(), rho_sq }
    }
    fn to_carried(&self, c0: usize, m0: usize) -> Vec<F> {
        let mut c = vec![Z0; c0 * m0];
        for (t, v) in self.list.iter().enumerate() { c[(t % c0) * m0 + t / c0] = *v; }
        c
    }
}
/// zero-check mask coefficient m_(j,e), j 1-based, e in 1..=3 (s_1 = m_(1,2)(Y^2+Y) + m_(1,3)(Y^3+Y))
fn zs(zcm: &[F], j: usize, e: usize) -> F {
    if j == 1 { match e { 1 => zcm[0] + zcm[1], 2 => zcm[0], _ => zcm[1] } } else { zcm[2 + 3 * (j - 2) + (e - 1)] }
}
/// lincheck mask coefficient (s_1 = m_1 (Y^2 + Y); s_j = m_(j,1) Y + m_(j,2) Y^2)
fn ls(lcm: &[F], j: usize, e: usize) -> F { if j == 1 { lcm[0] } else { lcm[1 + 2 * (j - 2) + (e - 1)] } }

// ---------------------------------------------------------------------------------------------------------------------------------
// Dense helpers
// ---------------------------------------------------------------------------------------------------------------------------------

// ---------------------------------------------------------------------------------------------------------------------------------
// Messages and outputs
// ---------------------------------------------------------------------------------------------------------------------------------
#[derive(Clone, PartialEq, Debug, Default)]
struct Msgs { skip: Vec<F>, zc: Vec<[F; 3]>, t: F, u: F, lc: Vec<[F; 2]>, w2_root: [u8; 32], zsq: F,
    /// ZK_OFF >= 2 (revealed claims, DIAGNOSTIC): the zero-check evaluations (a, b, c) sent after the last zero-check round, the
    /// terminal lincheck claim `vab` sent after the last lincheck round, and the 128 packed-link values D_0..D_127 sent after eta.
    /// Empty / zero in the zero-knowledge protocol, where `t`, `u`, `w2_root`, `zsq` are used instead.
    abc: Vec<F>, vab: F, d: Vec<F> }
/// TEST ONLY (ZK_OFF >= 2): a cheating prover for the tamper tests. 0 = honest. 1 = shift the disclosed c by delta and a by the
/// amount that keeps the zero-check relation, then shift the lincheck claim and D_0 so that every disclosed relation still holds.
/// 2 = shift D_3 by delta and D_0 by delta^8 (the recombination still holds). The witness commitment is the honest one in both.
static ZK_CHEAT: std::sync::atomic::AtomicU8 = std::sync::atomic::AtomicU8::new(0);
/// Public data of the hidden linear claim (INTERFACES 3.1).
#[derive(Clone, PartialEq, Debug)]
struct Hlc { x_c: Vec<F>, x_ab: Vec<F>, lam_c: Vec<F>, lam_ab: Vec<F>, sig1_coins: Vec<F>, sig2_aux: Vec<F>, mu: F }
/// Prover-only data for the opening (INTERFACES 3.2) and the public images of the two link maps.
#[allow(dead_code)] struct Stats { s_ab: Vec<F>, s_c: Vec<F>, s_ab_sub: Vec<Vec<F>>, s_c_sub: Vec<Vec<F>>, img_ab: Vec<F>, img_c: Vec<F> }
#[allow(dead_code)] struct Hidden { a: F, b: F, vc: F, vab: F, w_c: Vec<F>, w_ab: Vec<F>, d: Vec<F>, star_ok: bool, r1_ok: bool, r2_ok: bool, chain_ok: bool, stat_ok: bool, hlc_ok: bool }
#[allow(dead_code)] struct FrontOut { msgs: Msgs, hlc: Hlc, stats: Stats, aux: Vec<F>, hid: Hidden, r: Vec<F>, z: F, rho: Vec<F>, unm: Vec<[F; 3]>, t_comb: f64, t_lc: f64, t_link: f64, t_stats: f64 }

// ---------------------------------------------------------------------------------------------------------------------------------
// Masked zero-check adapter (PROTOCOL_Q steps 2 to 4; INTERFACES 7.1)
// ---------------------------------------------------------------------------------------------------------------------------------
struct Zc<'a, Ch: Challenger> {
    p: &'a Par, dom: &'a Dom, co: &'a Coins, ch: &'a mut Ch,
    r: Vec<F>, ek: Vec<F>, skip: Vec<F>, z: F, ev: Option<R1Ev>, run: F, cc: F, epre: F, vc: F, vsg: F,
    rho: Vec<F>, msgs: Vec<[F; 3]>, unm: Vec<[F; 3]>, a: F, b: F, e: F,
}
impl<'a, Ch: Challenger> Zc<'a, Ch> {
    fn new(p: &'a Par, dom: &'a Dom, co: &'a Coins, ch: &'a mut Ch) -> Self {
        Zc { p, dom, co, ch, r: vec![], ek: vec![], skip: vec![], z: Z0, ev: None, run: Z0, cc: Z0, epre: ONE, vc: Z0, vsg: Z0, rho: vec![], msgs: vec![], unm: vec![], a: Z0, b: Z0, e: Z0 }
    }
    /// step 2: the zero-check point r = (pins, r_rand)
    fn start(&mut self) -> Vec<F> {
        let l = self.p.l();
        let mut r = self.p.pins.clone();
        r.extend(self.ch.sample_f128_vec(l - self.p.pins.len()));
        self.ek = eqtab(&r[l - 2..]);
        self.r = r.clone();
        r
    }
    fn emit(&mut self, p0: F, p2: F, p3: F) -> F {
        let l = self.p.l();
        let j = self.rho.len() + 1;
        let zcm = self.co.zcm(self.p);
        let nxt = if j < l { zs(zcm, j + 1, 1) + zs(zcm, j + 1, 2) + zs(zcm, j + 1, 3) } else { zcm[3 * l - 1] };
        let msg = [p0 + nxt, p2 + zs(zcm, j, 2), p3 + zs(zcm, j, 3)];
        self.unm.push([p0, p2, p3]);
        self.msgs.push(msg);
        let (next, rho) = ark_sc::verify_step(crate::zc::sc::zc_rule(), &mut crate::zc::sc::Ch(&mut *self.ch), El(self.run), &[El(msg[0]), El(msg[1]), El(msg[2])])
            .expect("a zero-check round");
        let rho = rho.0;
        self.run = next.0;
        self.rho.push(rho);
        rho
    }
    /// M(rho) of the zero-check mask
    fn mask_at_rho(&self) -> F { mask_zc(self.co.zcm(self.p), &self.rho) }
}
fn mask_zc(zcm: &[F], rho: &[F]) -> F {
    let l = rho.len();
    let mut acc = zcm[3 * l - 1];
    let mut suf = ONE;
    for j in (1..=l).rev() {
        let x = rho[j - 1];
        acc += (zs(zcm, j, 1) * x + zs(zcm, j, 2) * sq(x) + zs(zcm, j, 3) * sq(x) * x) * suf;
        suf *= x;
    }
    acc
}
fn mask_lc(lcm: &[F], rl: &[F]) -> F {
    let l2 = rl.len();
    let mut acc = lcm[2 * l2 - 1];
    let mut suf = ONE;
    for j in (1..=l2).rev() {
        let x = rl[j - 1];
        acc += if j == 1 { lcm[0] * (sq(x) + x) * suf } else { (ls(lcm, j, 1) * x + ls(lcm, j, 2) * sq(x)) * suf };
        suf *= x;
    }
    acc
}

// ---------------------------------------------------------------------------------------------------------------------------------
// Public recomputation shared by prover and verifier: coefficients of the coins, sigma2 on the aux cells, mu (PROTOCOL_Q step 9)
// ---------------------------------------------------------------------------------------------------------------------------------
#[allow(dead_code)] struct Pub<'a> { r: &'a [F], z: F, rho: &'a [F], lam: F, t: F, u: F, alpha: F, rl: &'a [F], eta: F, mu: F, zsq: F, etap: F, run_zc: F, run_lc: F }
fn coin_side(p: &Par, ev: &R1Ev, q: &Pub) -> (Vec<F>, Vec<F>, F) {
    let (l, l2) = (p.l(), p.l2());
    let lam2 = sq(q.lam);
    let e = eqpt(q.r, q.rho);
    let (prho, pl) = (prod(q.rho), prod(q.rl));
    let mut coef = vec![Z0; p.ncoins()];
    let lp = lam2 * prho;
    assert_eq!(ev.wmask.len(), p.nmsg);
    for t in 0..p.nmsg { coef[t] = lp * ev.wmask[t]; }
    let mut suf = vec![ONE; l + 2]; // suf[j] = prod_(i > j) rho_i, j 1-based
    for j in (1..=l).rev() { suf[j - 1] = suf[j] * q.rho[j - 1]; }
    let mut o = p.nmsg;
    let r1 = q.rho[0];
    coef[o] = lam2 * (sq(r1) + r1) * suf[1];
    coef[o + 1] = lam2 * (sq(r1) * r1 + r1) * suf[1];
    o += 2;
    for j in 2..=l { let rj = q.rho[j - 1]; let mut pw = rj; for e_ in 0..3 { coef[o + e_] = lam2 * pw * suf[j]; pw *= rj; } o += 3; }
    coef[o] = lam2;
    o += 1;
    coef[o] = e * q.u + q.eta * pl * q.alpha;
    coef[o + 1] = e * q.t + q.eta * pl;
    coef[o + 2] = e;
    o += 3;
    let mut sufl = vec![ONE; l2 + 2];
    for j in (1..=l2).rev() { sufl[j - 1] = sufl[j] * q.rl[j - 1]; }
    let el = q.eta * q.lam;
    coef[o] = el * (sq(q.rl[0]) + q.rl[0]) * sufl[1];
    o += 1;
    for j in 2..=l2 { let rj = q.rl[j - 1]; coef[o] = el * rj * sufl[j]; coef[o + 1] = el * sq(rj) * sufl[j]; o += 2; }
    coef[o] = el;
    assert_eq!(o + 1, p.ncoins());
    let etap2 = sq(q.etap);
    let mut mup = vec![ONE; 256];
    for i in 1..256 { mup[i] = mup[i - 1] * q.mu; }
    let mut s2 = vec![q.etap, etap2];
    for k in 1..128 { s2.push(etap2 * mup[2 * k] + if k == 1 { ONE } else { q.etap * mup[k - 1] }); }
    let mu_hlc = lam2 * q.run_zc + e * q.t * q.u + q.eta * (q.lam * q.run_lc + pl * (q.alpha * q.t + q.u)) + q.etap * q.zsq + etap2 * sq(q.zsq);
    (coef, s2, mu_hlc)
}
/// eqq(j', k'') = L_(j' mod 2^KS)(z) * eq(rho[0..VH+CB), j' div 2^KS) * eq(rho[L-2..L), k''), on the 3 * JB triple slots (j' + JB k'')
fn eqq(p: &Par, ev: &R1Ev, rho: &[F]) -> Vec<F> {
    let (ks, jb, l) = (p.ks, p.jb(), p.l());
    let lag = &ev.la;
    let e_in = eqtab(&rho[..p.vh() + p.cb]);
    let e_k = eqtab(&rho[l - 2..l]);
    let n = 1usize << ks;
    let mut base = vec![Z0; jb];
    for t in 0..jb >> ks { for u in 0..n { base[(t << ks) + u] = e_in[t] * lag[u]; } }
    let mut v = vec![Z0; 3 * jb];
    for k in 0..3 { for j in 0..jb { v[k * jb + j] = e_k[k] * base[j]; } }
    v
}
type Transpose<'a> = &'a dyn Fn(&[F]) -> (Vec<F>, Vec<F>);
/// Transpose contribution of the public fourth-quarter rows
/// A_dummy = Z_dummy = 0, B_dummy[j, i] = mask[j] * z_pin[i].
/// The witness still has three quarters; only its pinned input receives this coefficient.
fn canonical_dummy_coefficient(p: &Par, ev: &R1Ev, rho: &[F]) -> F {
    assert_eq!(p.ks, 6);
    assert_eq!(p.jb(), q4::K);
    assert_eq!(rho.len(), p.l());
    let lag = &ev.la;
    let local = eqtab(&rho[..p.vh() + p.cb]);
    let sub = eqtab(&rho[p.l() - 2..]);
    let mut total = Z0;
    for (word, &weight) in local.iter().enumerate() {
        let mut mask = q4::dummy_b_mask_word(word);
        let mut partial = Z0;
        while mask != 0 {
            let bit = mask.trailing_zeros() as usize;
            partial += lag[bit];
            mask &= mask - 1;
        }
        total += weight * partial;
    }
    sub[3] * total
}
fn comb_table_with_dummy(p: &Par, ev: &R1Ev, rho: &[F], alpha: F, beta: F, tr: Transpose, pin: usize, dummy_b: bool) -> Vec<F> {
    let (ca, cb) = tr(&eqq(p, ev, rho));
    comb_from_tr(p, ev, rho, alpha, beta, &ca, &cb, pin, dummy_b)
}
/// T12: what the tail needs that depends on no challenge after the zero-check: the transposes of eqq (alpha and beta enter
/// only in `comb_from_tr`), the C bit weights and their Frobenius sum. The prover computes it beside the z-fold.
struct TailPre { trq: (Vec<F>, Vec<F>), w_c: Vec<F>, om_c: Vec<F> }
fn tail_pre(p: &Par, lc: &LinkConst, ev: &R1Ev, r: &[F], rho: &[F], tr: Transpose) -> TailPre {
    let trq = tr(&eqq(p, ev, rho));
    let w_c = bit_weights_c(p, ev, r);
    let om_c = frob_sum(&lc.dual, &w_c);
    TailPre { trq, w_c, om_c }
}
fn comb_from_tr(p: &Par, ev: &R1Ev, rho: &[F], alpha: F, beta: F, ca: &[F], cb: &[F], pin: usize, dummy_b: bool) -> Vec<F> {
    let mut comb = vec![Z0; 4 * p.jb()];
    let n = 3 * p.jb();
    if n >= 1 << 14 {
        use rayon::prelude::*;
        comb[..n].par_chunks_mut(2048).zip(ca[..n].par_chunks(2048).zip(cb[..n].par_chunks(2048))).for_each(|(o, (a, b))| for i in 0..o.len() { o[i] = alpha * a[i] + b[i]; });
    } else { for i in 0..n { comb[i] = alpha * ca[i] + cb[i]; } }
    comb[pin] += beta;
    if dummy_b { comb[pin] += canonical_dummy_coefficient(p, ev, rho); }
    comb
}
/// A sparse explicit-matrix oracle for the added rows, independent of the grouped coefficient calculation.
/// This checks random pin values as well as zero, so the dummy is tied to z_pin rather than an affine one.
fn check_canonical_dummy_transpose(p: &Par, dom: &Dom) -> bool {
    let mut rng = Rng(0xD0BB_14B0);
    for trial in 0..6 {
        let z = rng.f();
        let rho: Vec<F> = (0..p.l()).map(|_| rng.f()).collect();
        let pin = if trial == 0 { Z0 } else { rng.f() };
        let lag = dom.lag_s(z);
        let mut explicit = Z0;
        for j in 0..p.jb() {
            if (q4::dummy_b_mask_word(j / 64) >> (j % 64)) & 1 == 0 { continue; }
            let mut weight = lag[j % 64];
            let local_index = j / 64;
            for (bit, &r) in rho[..p.vh() + p.cb].iter().enumerate() {
                weight *= if (local_index >> bit) & 1 == 0 { ONE + r } else { r };
            }
            // Both sub-instance bits of quarter 3 are one.
            weight *= rho[p.l() - 2] * rho[p.l() - 1];
            explicit += weight * pin;
        }
        if explicit != canonical_dummy_coefficient(p, &R1Ev::rs(dom, z), &rho) * pin { return false; }
    }
    true
}
fn bit_weights_c(p: &Par, ev: &R1Ev, r: &[F]) -> Vec<F> {
    let lag = &ev.lc;
    let evh = eqtab(&r[..p.vh()]);
    (0..128).map(|v| lag[v & ((1 << p.ks) - 1)] * evh[v >> p.ks]).collect()
}
fn lam_coefs(lc: &LinkConst, c: F, w: &[F], mu: F, etap: F) -> Vec<F> {
    let om = frob_sum(&lc.dual, w);
    let oc = orbit(c);
    let mut chi = ONE;
    let mut mp = ONE;
    (0..128).map(|k| { if k > 0 { mp *= mu; chi = etap * mp; } chi * oc[fi(k)] * om[k] }).collect()
}

// ---------------------------------------------------------------------------------------------------------------------------------
// Prover tail: steps 5 to 9 and the statistics
// ---------------------------------------------------------------------------------------------------------------------------------
fn tail_with_dummy<Ch: Challenger>(p: &Par, lc: &LinkConst, co: &Coins, zc: Zc<Ch>, zvec: &[F], banks: [&[F]; 3], eb: usize, tr: Transpose, pin: usize, dummy_b: bool, pre: Option<TailPre>, commit_w2: &mut dyn FnMut(&[F]) -> [u8; 32]) -> FrontOut {
    let (pre_trq, pre_w_c, pre_om_c) = match pre { Some(x) => (Some(x.trq), Some(x.w_c), Some(x.om_c)), None => (None, None, None) };
    let (l2, cb, nb, vh, lb, jb) = (p.l2(), p.cb, p.nb, p.vh(), p.lb, p.jb());
    let lanes = 1usize << lb;
    let (rho1, rho2, pi) = co.gad(p);
    let lcm = co.lcm(p);
    let (a, b, e, vc, vsg, run_zc, z) = (zc.a, zc.b, zc.e, zc.vc, zc.vsg, zc.run, zc.z);
    let ev = zc.ev.clone().expect("round one ran");
    let m_rho = zc.mask_at_rho();
    let (r, rho, ek) = (zc.r.clone(), zc.rho.clone(), zc.ek.clone());
    let prho = prod(&rho);
    let star_ok = e * a * b + m_rho + prho * (vc + vsg) == run_zc;
    let mut msgs = Msgs { skip: zc.skip.clone(), zc: zc.msgs.clone(), ..Default::default() };
    let unm = zc.unm.clone();
    let ch = zc.ch;
    // ZK_OFF >= 2 (DIAGNOSTIC, not zero knowledge): the coins are zero, so every round message above is the unmasked one. The
    // prover now sends (a, b, c) in the clear; there is no product gadget (lam = 1, T = a, U = b are not sent).
    let plain = !crate::zc::hidden();
    let cheat = if plain { ZK_CHEAT.load(std::sync::atomic::Ordering::Relaxed) } else { 0 };
    let delta = fx(0x0123_4567_89ab_cdef_0f1e_2d3c_4b5a_6978);
    // what the prover DISCLOSES (equal to the true a, vc unless the test's cheating prover is on)
    let (a_d, vc_d) = if cheat == 1 { (a + delta * prho * (e * b).inv(), vc + delta) } else { (a, vc) };
    // ---- step 5
    let lam = if plain { ONE } else { ch.sample_f128() };
    let (t, u) = (rho1 + lam * a, rho2 + lam * b);
    if plain { msgs.abc = vec![a_d, b, vc_d]; ch.observe_f128_slice(&msgs.abc); }
    else { msgs.t = t; msgs.u = u; ch.observe_f128_slice(&[t, u]); }
    // ---- step 6
    let alpha = ch.sample_f128();
    let beta = ch.sample_f128();
    crate::zc::um("tail: setup, gadget (lam, T, U, alpha, beta)");
    let t0 = Instant::now();
    let mut comb = match &pre_trq { Some((ca, cb)) => comb_from_tr(p, &ev, &rho, alpha, beta, ca, cb, pin, dummy_b), None => comb_table_with_dummy(p, &ev, &rho, alpha, beta, tr, pin, dummy_b) };
    let t_comb = t0.elapsed().as_secs_f64();
    crate::zc::um("tail: comb table (transpose of eqq)");
    let t0 = Instant::now();
    let mut zv = vec![Z0; 4 * jb];
    zv[..3 * jb].copy_from_slice(zvec);
    let mut run_lc = beta;
    let mut rl = Vec::with_capacity(l2);
    let mut rows = 4usize << cb;
    for j in 1..=l2 {
        let half = rows / 2;
        // T12: the wide rounds in parallel (row pairs are independent; the two sums are XORs of unreduced products, reduced
        // once: the same values in any grouping). `ZC_LC_PAR=0`: the serial loops.
        let lc_par = half >= 16 && crate::envflag("ZC_LC_PAR", true);
        let pair_sums = |cc: &[F], zz: &[F]| -> (F256Unreduced, F256Unreduced) {
            let (mut c0, mut c2) = (F256Unreduced::ZERO, F256Unreduced::ZERO);
            for (cp, zp) in cc.chunks_exact(256).zip(zz.chunks_exact(256)) {
                for v in 0..128 {
                    let (x0, x1, y0, y1) = (cp[v], cp[128 + v], zp[v], zp[128 + v]);
                    c0 ^= x0.mul_unreduced(y0);
                    c2 ^= (x0 + x1).mul_unreduced(y0 + y1);
                }
            }
            (c0, c2)
        };
        let (c0, c2) = if lc_par {
            use rayon::prelude::*;
            comb[..rows * 128].par_chunks(256 * 4).zip(zv[..rows * 128].par_chunks(256 * 4)).map(|(cc, zz)| pair_sums(cc, zz))
                .reduce(|| (F256Unreduced::ZERO, F256Unreduced::ZERO), |mut a, b| { a.0 ^= b.0; a.1 ^= b.1; a })
        } else { pair_sums(&comb[..rows * 128], &zv[..rows * 128]) };
        let nxt = if j < l2 { ls(lcm, j + 1, 1) + ls(lcm, j + 1, 2) } else { lcm[2 * l2 - 1] };
        let msg = [c0.reduce() + nxt, c2.reduce() + if j == 1 { lcm[0] } else { ls(lcm, j, 2) }];
        msgs.lc.push(msg);
        let (next, rj) = ark_sc::verify_step(crate::zc::sc::lc_rule(), &mut crate::zc::sc::Ch(&mut *ch), El(run_lc), &[El(msg[0]), El(msg[1])])
            .expect("a lincheck round");
        let rj = rj.0;
        run_lc = next.0;
        rl.push(rj);
        if lc_par {
            use rayon::prelude::*;
            let fold = |src: &[F]| -> Vec<F> {
                let mut d = vec![Z0; half * 128];
                d.par_chunks_mut(128 * 4).zip(src[..rows * 128].par_chunks(256 * 4)).for_each(|(dc, sc)| {
                    for (dp, sp) in dc.chunks_exact_mut(128).zip(sc.chunks_exact(256)) { for v in 0..128 { dp[v] = sp[v] + rj * (sp[v] + sp[128 + v]); } }
                });
                d
            };
            let (nc, nz) = rayon::join(|| fold(&comb), || fold(&zv));
            comb = nc; zv = nz;
        } else {
        for t_ in 0..half {
            let (lo, hi, dst) = (2 * t_ * 128, (2 * t_ + 1) * 128, t_ * 128);
            for v in 0..128 {
                let (x0, x1, y0, y1) = (comb[lo + v], comb[hi + v], zv[lo + v], zv[hi + v]);
                comb[dst + v] = x0 + rj * (x0 + x1);
                zv[dst + v] = y0 + rj * (y0 + y1);
            }
        }
        }
        rows = half;
    }
    let w_ab: Vec<F> = comb[..128].to_vec();
    let s_ab128: Vec<F> = zv[..128].to_vec();
    let vab = dot(&w_ab, &s_ab128);
    let pl = prod(&rl);
    let m_rl = mask_lc(lcm, &rl);
    let r2_ok = lam * vab + lam * m_rl + pl * alpha * rho1 + pl * rho2 == lam * run_lc + pl * (alpha * t + u);
    let lam2 = sq(lam);
    let r1_ok = e * pi + e * u * rho1 + e * t * rho2 + lam2 * m_rho + lam2 * prho * vsg + lam2 * prho * vc == lam2 * run_zc + e * t * u;
    let t_lc = t0.elapsed().as_secs_f64();
    crate::zc::um("tail: lincheck (9 rounds, 2 x 65536 cells)");
    // ---- statistics in lane-bank form (INTERFACES 3.2), per sub-instance and combined
    let t0 = Instant::now();
    let x_c: Vec<F> = r[vh..].to_vec();
    let mut x_ab: Vec<F> = rl[..cb].to_vec();
    x_ab.extend_from_slice(&rho[vh + cb..vh + cb + nb]);
    x_ab.extend_from_slice(&rl[cb..]);
    let w_hi_ab = eqtab(&rl[lb..cb]);
    let ek_ab = eqtab(&rl[cb..]);
    let w_hi_c = eqtab(&x_c[lb..eb]);
    let (mut s_ab_sub, mut s_c_sub) = (Vec::new(), Vec::new());
    let (mut s_ab, mut s_c) = (vec![Z0; lanes * 128], vec![Z0; lanes * 128]);
    for k in 0..3 {
        let mut sa = vec![F256Unreduced::ZERO; lanes * 128];
        for (h, wgt) in w_hi_ab.iter().enumerate() { for lane in 0..lanes {
            let src = &zvec[k * jb + (lane + (h << lb)) * 128..][..128];
            let dst = &mut sa[lane * 128..(lane + 1) * 128];
            for v in 0..128 { dst[v] ^= wgt.mul_unreduced(src[v]); }
        } }
        let sa: Vec<F> = sa.into_iter().map(|x| x.reduce()).collect();
        // x86 stacked front end: `banks[0]` is already the ek-combination over the sub-instances (banks[1], banks[2] empty)
        let comb_banks = banks[1].is_empty();
        let mut sc = vec![F256Unreduced::ZERO; lanes * 128];
        if !comb_banks || k == 0 { for (h, wgt) in w_hi_c.iter().enumerate() { for lane in 0..lanes {
            let src = &banks[k][(lane + (h << lb)) * 128..][..128];
            let dst = &mut sc[lane * 128..(lane + 1) * 128];
            for v in 0..128 { dst[v] ^= wgt.mul_unreduced(src[v]); }
        } } }
        let sc: Vec<F> = sc.into_iter().map(|x| x.reduce()).collect();
        for i in 0..lanes * 128 { s_ab[i] += ek_ab[k] * sa[i]; s_c[i] += if comb_banks { sc[i] } else { ek[k] * sc[i] }; }
        s_ab_sub.push(sa); s_c_sub.push(sc);
    }
    let el_c = eqtab(&x_c[..lb]);
    let el_ab = eqtab(&x_ab[..lb]);
    let mut s_c128 = vec![Z0; 128];
    let mut s_ab_chk = vec![Z0; 128];
    for lane in 0..lanes { for v in 0..128 { s_c128[v] += el_c[lane] * s_c[lane * 128 + v]; s_ab_chk[v] += el_ab[lane] * s_ab[lane * 128 + v]; } }
    let w_c = pre_w_c.unwrap_or_else(|| bit_weights_c(p, &ev, &r));
    let stat_ok = dot(&w_c, &s_c128) == vc && s_ab_chk == s_ab128;
    let t_stats = t0.elapsed().as_secs_f64();
    crate::zc::um("tail: lane-bank statistics");
    // ---- step 7: link chain
    let t0 = Instant::now();
    // revealed claims: the terminal lincheck claim goes in the clear before eta (the verifier checks vab = run_lc + P_L (alpha a + b))
    let vab_d = if cheat == 1 { vab + pl * alpha * (a_d + a) } else { vab };
    if plain { msgs.vab = vab_d; ch.observe_f128(vab_d); }
    let eta = ch.sample_f128();
    // revealed claims: batching coefficients (1, eta); the verifier checks sum_k D_k^(2^k) = c + eta * vab directly
    let (c_c, c_ab) = if plain { (ONE, eta) } else { (lam2 * prho, eta * lam) };
    let bet = betas();
    let (om_c, om_ab, ts_c, ts_ab) = match pre_om_c {
        // T12: om_c came from beside the z-fold; the other three sums are independent of each other
        Some(om_c) if t9e_mode() == 1 => {
            let (om_ab, (ts_c, ts_ab)) = rayon::join(|| frob_sum(&lc.dual, &w_ab), || rayon::join(|| frob_sum(&bet, &s_c128), || frob_sum(&bet, &s_ab128)));
            (om_c, om_ab, ts_c, ts_ab)
        }
        _ => frob_sum4((&lc.dual, &w_c), (&lc.dual, &w_ab), (&bet, &s_c128), (&bet, &s_ab128)),
    };
    crate::zc::um("tail: link frob_sum x4");
    let (oc, oab) = (orbit(c_c), orbit(c_ab));
    let mut d: Vec<F> = (0..128).map(|k| oc[fi(k)] * om_c[k] * ts_c[k] + oab[fi(k)] * om_ab[k] * ts_ab[k]).collect();
    if cheat == 1 { d[0] += c_c * (vc_d + vc) + c_ab * (vab_d + vab); }
    if cheat == 2 { d[3] += delta; let mut x = delta; for _ in 0..3 { x = sq(x); } d[0] += x; }
    let mut h = vec![Z0; 129];
    let mut q = vec![Z0; 129];
    for k in (1..128).rev() { h[k] = q[k + 1] + d[k]; q[k] = sq(h[k]); }
    // (with the cheating prover on, this is the relation on the DISCLOSED values, which the forgery keeps true)
    let chain_ok = q[1] + d[0] == c_c * vc_d + c_ab * vab_d;
    let (aux, mu, zsq, etap) = if plain {
        // revealed claims: no W2, no z_sq. The 128 link values go in the clear; a fresh challenge mu then batches their
        // authentication against the committed witness: the opening proves <body, sigma1(mu)> = sum_k mu^k D_k.
        msgs.d = d.clone();
        ch.observe_f128_slice(&d);
        (Vec::new(), ch.sample_f128(), Z0, ONE)
    } else {
        let mut aux = vec![co.rho_sq, sq(co.rho_sq)];
        aux.extend_from_slice(&q[1..128]);
        msgs.w2_root = commit_w2(&aux);
        ch.observe_bytes(&msgs.w2_root);
        // ---- step 8
        let mu = ch.sample_f128();
        let mut zsq = co.rho_sq;
        let mut mp = ONE;
        for k in 1..128 { mp *= mu; zsq += mp * h[k]; }
        msgs.zsq = zsq;
        ch.observe_f128(zsq);
        let etap = ch.sample_f128();
        (aux, mu, zsq, etap)
    };
    // ---- step 9
    let mut lam_c = Vec::with_capacity(128);
    let mut lam_ab = Vec::with_capacity(128);
    let mut chi = ONE;
    let mut mp = ONE;
    let mut body = Z0; // <body cells, sigma1> = sum_k chi_k D_k
    for k in 0..128 {
        if k > 0 { mp *= mu; chi = etap * mp; }
        lam_c.push(chi * oc[fi(k)] * om_c[k]);
        lam_ab.push(chi * oab[fi(k)] * om_ab[k]);
        body += chi * d[k];
    }
    // revealed claims: the opening's claim is the public value sum_k mu^k D_k (chi_k = mu^k above, since etap = 1); nothing on
    // coins or aux cells, so there is no coin-side identity to self-check.
    let (sig1_coins, sig2_aux, mu_hlc) = if plain { (Vec::new(), Vec::new(), body) }
        else { coin_side(p, &ev, &Pub { r: &r, z, rho: &rho, lam, t, u, alpha, rl: &rl, eta, mu, zsq, etap, run_zc, run_lc }) };
    let hlc_ok = plain || body + dot(&sig1_coins, &co.list) + dot(&sig2_aux, &aux) == mu_hlc;
    let (img_ab, img_c) = if t9e_mode() == 2 { rayon::join(|| lc.images(&lam_ab), || lc.images(&lam_c)) } else { (lc.images(&lam_ab), lc.images(&lam_c)) }; // T9e: the two image sets in parallel
    let t_link = t0.elapsed().as_secs_f64();
    crate::zc::um("tail: images x2 (128 x 128 products each)");
    FrontOut {
        msgs, hlc: Hlc { x_c, x_ab, lam_c, lam_ab, sig1_coins, sig2_aux, mu: mu_hlc },
        stats: Stats { s_ab, s_c, s_ab_sub, s_c_sub, img_ab, img_c }, aux,
        hid: Hidden { a, b, vc, vab, w_c, w_ab, d, star_ok, r1_ok, r2_ok, chain_ok, stat_ok, hlc_ok },
        r, z, rho, unm, t_comb, t_lc, t_link, t_stats,
    }
}

// ---------------------------------------------------------------------------------------------------------------------------------
// Verifier side of the front end: everything it recomputes from the transcript (PROTOCOL_Q section 3, "recomputed along the way")
// ---------------------------------------------------------------------------------------------------------------------------------
/// Round one's challenge on the verifier side: z (univariate skip) or, with AG on, a curve point drawn by the fixed sampler.
/// AG skip: the seven fixed eq coordinates r_i = X^(2^i) / (1 + X^(2^i)), X = x (polynomial basis), i = 0..6, so that the eq
/// weight of word j of a 128-word group is X^j / D7 (D7 = all-ones element).
fn ag_pins() -> Vec<F> {
    let x = F { lo: 2, hi: 0 };
    let mut xp = x;
    (0..7).map(|_| { let r = xp * (ONE + xp).inv(); xp = xp * xp; r }).collect()
}
/// Round one's challenge. Reed-Solomon skip: a field element `z`. AG skip: a uniform curve point drawn by the fixed sampler
/// (ag_code.rs); A and B fold with the base evaluator phi(P), the C bits with psi_0..63(P) (prefix embedding), the 158 message
/// cells and mask coins with psi_64..221(P). Both are `SkipRule::sample`.
use crate::zc::code::El;
/// Round one of the zero-check as an `ark-sc` step: the message is the `nmsg` skip cells (64 for the Reed-Solomon skip, 158 for
/// the AG skip), the challenge a field element or a curve point (with its weights), and the next claim `<wmsg, msg>`. Linear, no
/// consistency row: the relation the cells satisfy is proved through the hidden linear claim, not checked here.
struct SkipRule<'a> { p: &'a Par, dom: &'a Dom }
impl ark_sc::StepRule<El> for SkipRule<'_> {
    type Challenge = (F, R1Ev);
    fn message_len(&self) -> usize { self.p.nmsg }
    /// Reed-Solomon skip: two different messages give the same next claim at no more than `nmsg - 1` points `z`. For the AG skip
    /// the bound is the code's (ePrint 2026/2494); it is not restated here.
    fn agreement_bound(&self) -> u64 { if self.p.nmsg == 64 { 63 } else { u64::MAX } }
    fn sample<T: ark_sc::Transcript<El> + ?Sized>(&self, t: &mut T) -> Result<(F, R1Ev), ark_sc::Error> {
        if self.p.nmsg == 64 { let z = t.squeeze().0; return Ok((z, R1Ev::rs(self.dom, z))); }
        let pt = ag_code::sample_point(&mut || t.squeeze().0);
        let psi = ag_code::psi(&pt);
        let phi = ag_code::phi(&psi);
        Ok((pt.x, R1Ev { la: phi.to_vec(), lc: psi[..64].to_vec(), wmsg: psi[64..].to_vec(), wmask: psi[64..].to_vec() }))
    }
    fn check_row(&self, row: &mut [El]) -> Result<bool, ark_sc::Error> {
        if row.len() != self.p.nmsg { return Err(ark_sc::Error::Length); }
        Ok(false)
    }
    fn next_rows(&self, c: &(F, R1Ev), cc: &mut [El], rows: &mut [El]) -> Result<(), ark_sc::Error> {
        if cc.len() != 1 || rows.len() != self.p.nmsg || c.1.wmsg.len() != self.p.nmsg { return Err(ark_sc::Error::Length); }
        cc[0] = El(Z0);
        for (r, w) in rows.iter_mut().zip(&c.1.wmsg) { *r = El(*w); }
        Ok(())
    }
}
fn verify_front_with_dummy<Ch: Challenger>(p: &Par, dom: &Dom, lc: &LinkConst, ch: &mut Ch, m: &Msgs, tr: Transpose, pin: usize, dummy_b: bool) -> Result<Hlc, String> {
    let (l, l2, cb, nb, vh) = (p.l(), p.l2(), p.cb, p.nb, p.vh());
    if m.skip.len() != p.nmsg || m.zc.len() != l || m.lc.len() != l2 { return Err("shape".into()); }
    let mut r = p.pins.clone();
    r.extend(ch.sample_f128_vec(l - p.pins.len()));
    let skip: Vec<El> = m.skip.iter().map(|x| El(*x)).collect();
    let (run0, (z, ev)) = ark_sc::verify_step(&SkipRule { p, dom }, &mut crate::zc::sc::Ch(&mut *ch), El(Z0), &skip)
        .map_err(|e| format!("round one: {e}"))?;
    let mut run = run0.0;
    let mut rho = Vec::with_capacity(l);
    for msg in &m.zc {
        let (next, x) = ark_sc::verify_step(crate::zc::sc::zc_rule(), &mut crate::zc::sc::Ch(&mut *ch), El(run), &[El(msg[0]), El(msg[1]), El(msg[2])])
            .map_err(|e| format!("zero-check round: {e}"))?;
        run = next.0;
        rho.push(x.0);
    }
    let run_zc = run;
    let lam = ch.sample_f128();
    ch.observe_f128_slice(&[m.t, m.u]);
    let alpha = ch.sample_f128();
    let beta = ch.sample_f128();
    let mut run = beta;
    let mut rl = Vec::with_capacity(l2);
    for msg in &m.lc {
        let (next, x) = ark_sc::verify_step(crate::zc::sc::lc_rule(), &mut crate::zc::sc::Ch(&mut *ch), El(run), &[El(msg[0]), El(msg[1])])
            .map_err(|e| format!("lincheck round: {e}"))?;
        run = next.0;
        rl.push(x.0);
    }
    let run_lc = run;
    let eta = ch.sample_f128();
    ch.observe_bytes(&m.w2_root);
    let mu = ch.sample_f128();
    ch.observe_f128(m.zsq);
    let etap = ch.sample_f128();
    // the one computation about the circuit: comb = (alpha A_T + B_T)^T eqq + beta at the pin, folded with rL
    let comb = comb_table_with_dummy(p, &ev, &rho, alpha, beta, tr, pin, dummy_b);
    let erl = eqtab(&rl);
    let mut w_ab = vec![Z0; 128];
    for x in 0..3usize << cb { let row = &comb[x * 128..(x + 1) * 128]; for v in 0..128 { w_ab[v] += erl[x] * row[v]; } }
    let w_c = bit_weights_c(p, &ev, &r);
    let x_c: Vec<F> = r[vh..].to_vec();
    let mut x_ab: Vec<F> = rl[..cb].to_vec();
    x_ab.extend_from_slice(&rho[vh + cb..vh + cb + nb]);
    x_ab.extend_from_slice(&rl[cb..]);
    let (c_c, c_ab) = (sq(lam) * prod(&rho), eta * lam);
    let (sig1_coins, sig2_aux, mu_hlc) = coin_side(p, &ev, &Pub { r: &r, z, rho: &rho, lam, t: m.t, u: m.u, alpha, rl: &rl, eta, mu, zsq: m.zsq, etap, run_zc, run_lc });
    Ok(Hlc { x_c, x_ab, lam_c: lam_coefs(lc, c_c, &w_c, mu, etap), lam_ab: lam_coefs(lc, c_ab, &w_ab, mu, etap), sig1_coins, sig2_aux, mu: mu_hlc })
}
/// ZK_OFF >= 2 (revealed claims, DIAGNOSTIC, not zero knowledge): the verifier's front end. Same transcript skeleton as
/// `verify_front_with_dummy`; the hidden relations become direct checks on the disclosed values:
///   (R1) zero-check terminal      eq(r, rho) * a * b + (prod rho) * c           = final zero-check claim
///   (R2) lincheck terminal        vab                                           = final lincheck claim + (prod rL) * (alpha a + b)
///   (R3) link recombination       sum_k D_k^(2^k)                               = c + eta * vab
/// and the opening is then asked to prove, against the committed witness, <body, sigma1(mu)> = sum_k mu^k D_k for a fresh mu
/// (drawn after the D_k are absorbed), which authenticates all 128 values at once.
fn verify_front_plain<Ch: Challenger>(p: &Par, dom: &Dom, lc: &LinkConst, ch: &mut Ch, m: &Msgs, tr: Transpose, pin: usize, dummy_b: bool) -> Result<Hlc, String> {
    let (l, l2, cb, nb, vh) = (p.l(), p.l2(), p.cb, p.nb, p.vh());
    if m.skip.len() != p.nmsg || m.zc.len() != l || m.lc.len() != l2 || m.abc.len() != 3 || m.d.len() != 128 { return Err("shape".into()); }
    let mut r = p.pins.clone();
    r.extend(ch.sample_f128_vec(l - p.pins.len()));
    let skip: Vec<El> = m.skip.iter().map(|x| El(*x)).collect();
    let (run0, (_z, ev)) = ark_sc::verify_step(&SkipRule { p, dom }, &mut crate::zc::sc::Ch(&mut *ch), El(Z0), &skip)
        .map_err(|e| format!("round one: {e}"))?;
    let mut run = run0.0;
    let mut rho = Vec::with_capacity(l);
    for msg in &m.zc {
        let (next, x) = ark_sc::verify_step(crate::zc::sc::zc_rule(), &mut crate::zc::sc::Ch(&mut *ch), El(run), &[El(msg[0]), El(msg[1]), El(msg[2])])
            .map_err(|e| format!("zero-check round: {e}"))?;
        run = next.0;
        rho.push(x.0);
    }
    let run_zc = run;
    let (a, b, vc) = (m.abc[0], m.abc[1], m.abc[2]);
    ch.observe_f128_slice(&m.abc);
    if eqpt(&r, &rho) * a * b + prod(&rho) * vc != run_zc { return Err("revealed zero-check terminal: eq(r,rho) a b + P_rho c != claim".into()); }
    let alpha = ch.sample_f128();
    let beta = ch.sample_f128();
    let mut run = beta;
    let mut rl = Vec::with_capacity(l2);
    for msg in &m.lc {
        let (next, x) = ark_sc::verify_step(crate::zc::sc::lc_rule(), &mut crate::zc::sc::Ch(&mut *ch), El(run), &[El(msg[0]), El(msg[1])])
            .map_err(|e| format!("lincheck round: {e}"))?;
        run = next.0;
        rl.push(x.0);
    }
    let run_lc = run;
    ch.observe_f128(m.vab);
    if m.vab != run_lc + prod(&rl) * (alpha * a + b) { return Err("revealed lincheck terminal: vab != claim + P_L (alpha a + b)".into()); }
    let eta = ch.sample_f128();
    ch.observe_f128_slice(&m.d);
    // sum_k D_k^(2^k) by Horner in the Frobenius: acc <- acc^2 + D_k, k = 127 down to 0
    let mut acc = Z0;
    for k in (0..128).rev() { acc = sq(acc) + m.d[k]; }
    if acc != vc + eta * m.vab { return Err("revealed link recombination: sum_k D_k^(2^k) != c + eta vab".into()); }
    let mu = ch.sample_f128();
    // the one computation about the circuit: comb = (alpha A_T + B_T)^T eqq + beta at the pin, folded with rL
    let comb = comb_table_with_dummy(p, &ev, &rho, alpha, beta, tr, pin, dummy_b);
    let erl = eqtab(&rl);
    let mut w_ab = vec![Z0; 128];
    for x in 0..3usize << cb { let row = &comb[x * 128..(x + 1) * 128]; for v in 0..128 { w_ab[v] += erl[x] * row[v]; } }
    let w_c = bit_weights_c(p, &ev, &r);
    let x_c: Vec<F> = r[vh..].to_vec();
    let mut x_ab: Vec<F> = rl[..cb].to_vec();
    x_ab.extend_from_slice(&rho[vh + cb..vh + cb + nb]);
    x_ab.extend_from_slice(&rl[cb..]);
    let mut mu_hlc = Z0;
    for k in (0..128).rev() { mu_hlc = mu_hlc * mu + m.d[k]; }
    Ok(Hlc { x_c, x_ab, lam_c: lam_coefs(lc, ONE, &w_c, mu, ONE), lam_ab: lam_coefs(lc, eta, &w_ab, mu, ONE), sig1_coins: Vec::new(), sig2_aux: Vec::new(), mu: mu_hlc })
}

// ---------------------------------------------------------------------------------------------------------------------------------
// Toy mode: dense sub-instance kernels in Flock's message format, compared with the Python reference
// ---------------------------------------------------------------------------------------------------------------------------------

// ---------------------------------------------------------------------------------------------------------------------------------
// Real size: three Flock zero-checks at m = 30 in lockstep
// ---------------------------------------------------------------------------------------------------------------------------------
const LG: usize = 16;
const M: usize = 30;
const KB: usize = q4::K; // 2^14 slots per block
#[cfg(target_os = "macos")]
unsafe extern "C" {
    fn clock_gettime(clk: i32, ts: *mut [i64; 2]) -> i32;
    fn pthread_set_qos_class_self_np(qos_class: u32, relative_priority: i32) -> i32;
    fn getrusage(who: i32, ru: *mut [i64; 18]) -> i32;
}
#[cfg(target_os = "linux")]
unsafe extern "C" { fn clock_gettime(clk: i32, ts: *mut [i64; 2]) -> i32; fn getrusage(who: i32, ru: *mut [i64; 18]) -> i32; }
#[cfg(target_os = "linux")] const CPU_CLK: i32 = 2;
#[cfg(target_os = "macos")] const CPU_CLK: i32 = 12;
fn faults() -> (i64, f64) {
    let mut r = [0i64; 18];
    unsafe { getrusage(0, &mut r); }
    #[cfg(target_os = "linux")] let rss_mib = r[4] as f64 / 1024.0;
    #[cfg(not(target_os = "linux"))] let rss_mib = r[4] as f64 / 1048576.0;
    (r[8], rss_mib)
}
fn cpu_s() -> f64 { let mut t = [0i64; 2]; unsafe { clock_gettime(CPU_CLK, &mut t); } t[0] as f64 + t[1] as f64 * 1e-9 }
fn med(mut v: Vec<f64>) -> f64 { v.sort_by(f64::total_cmp); v[v.len() / 2] }
struct Rng(u64);
impl Rng {
    fn next_u32(&mut self) -> u32 { self.0 = self.0.wrapping_add(0x9E3779B97F4A7C15); let mut z = self.0; z = (z ^ (z >> 30)).wrapping_mul(0xBF58476D1CE4E5B9); z = (z ^ (z >> 27)).wrapping_mul(0x94D049BB133111EB); (z ^ (z >> 31)) as u32 }
    fn next_u64(&mut self) -> u64 { (self.next_u32() as u64) << 32 | self.next_u32() as u64 }
    fn f(&mut self) -> F { F128 { lo: self.next_u64(), hi: self.next_u64() } }
}
fn blocks(seed: u64, n: usize) -> Vec<Compression> {
    let mut r = Rng(seed);
    (0..n).map(|_| { let cv: [u32; 8] = std::array::from_fn(|_| r.next_u32()); let m: [u32; 16] = std::array::from_fn(|_| r.next_u32()); (cv, m, r.next_u32() as u64, 64u32, 11u32) }).collect()
}
/// The Reed-Solomon skip's seven fixed eq coordinates: three small ones, `phi_8` of the bytes F7, 53, B5, then the four
/// `gamma^(2^i) / (1 + gamma^(2^i))`, i = 0..3, with `gamma` the generator `x` (the first four of `ag_pins`).
fn rs_pins() -> Vec<F> {
    let mut pins: Vec<F> = [0xF7usize, 0x53, 0xB5].iter().map(|&b| PHI_8_TABLE[b]).collect();
    pins.extend_from_slice(&ag_pins()[..4]);
    pins
}
fn real_par() -> (Par, Dom) {
    let pins = rs_pins();
    if AG { return (Par { ks: 6, cb: 7, nb: LG, lb: 5, pins: ag_pins(), nmsg: ag_kernel::NS }, Dom::new(PHI_8_TABLE[..64].to_vec(), PHI_8_TABLE[64..128].to_vec())); }
    (Par { ks: 6, cb: 7, nb: LG, lb: 5, pins, nmsg: 64 }, Dom::new(PHI_8_TABLE[..64].to_vec(), PHI_8_TABLE[64..128].to_vec()))
}
/// Witness of the three sub-instances; buffers of sub-instance s come from scratch arena s + 1.
fn gen_wit(bl: &[Compression]) -> [q4::Sub; 3] {
    let n = bl.len() / 4;
    let mut subs: [q4::Sub; 3] = std::array::from_fn(|s| {
        let prev = crate::zc::set_thread_arena(s + 1);
        let sub = q4::Sub { z: flock_core::scratch::take_f128(n * q4::CELLS), a: flock_core::scratch::take_f128(n * q4::CELLS), b: flock_core::scratch::take_f128(n * q4::CELLS), stripe: crate::zc::take_u8(n / 8 * KB) };
        crate::zc::set_thread_arena(prev);
        sub
    });
    q4::generate_fast_into(bl, &mut subs);
    subs
}
fn u64s(v: &[F]) -> &[u64] { unsafe { std::slice::from_raw_parts(v.as_ptr() as *const u64, v.len() * 2) } }
fn u64s_mut(v: &mut [F]) -> &mut [u64] { unsafe { std::slice::from_raw_parts_mut(v.as_mut_ptr() as *mut u64, v.len() * 2) } }
fn bytes_of(v: &[F]) -> &[u8] { unsafe { std::slice::from_raw_parts(v.as_ptr() as *const u8, v.len() * 16) } }
fn pool1(i: usize) -> rayon::ThreadPool {
    rayon::ThreadPoolBuilder::new().num_threads(std::env::var("Q_FRONT_THREADS").ok().map(|s| s.parse::<usize>().expect("Q_FRONT_THREADS integer")).unwrap_or_else(rayon::current_num_threads)).start_handler(move |_| {  crate::zc::set_thread_arena(i + 1); }).build().unwrap()
}

// ---- lockstep hub: one instance runs at a time; when all three wait for a challenge the adapter turns their messages into the
#[allow(dead_code)] struct SubOut { proof: zerocheck::ZerocheckProof, claim: zerocheck::ZerocheckClaim, cap: zerocheck::CapturedSHatVC, zvec: Vec<F>, z: Option<Vec<F>>, t_ab: f64, t_zf: f64 }
#[allow(dead_code)] struct RealOut { out: FrontOut, subs: Vec<SubOut>, mism: usize, t_total: f64, t_ab: f64, t_zf: f64, t_lock: f64, t_tail: f64 }

// ---- slow path: an independent dense zero-check of the padded instance straight from the packed tables, with recorded challenges

// ---- prove_fast_core against recorded challenges: its zero-check messages must equal those of the direct call

#[derive(Clone, Copy, PartialEq)]
#[allow(dead_code)] enum Bad { None, Z, A, Zero }
fn corrupt(w: &mut [q4::Sub; 3], bad: Bad) {
    let (blk, sub) = (12345usize, 1usize);
    match bad {
        Bad::None => {}
        Bad::Z => {
            // flip one witness bit (a carry slot), in the packed witness and in the stripe; a and b are left as generated
            let s = 5000usize;
            u64s_mut(&mut w[sub].z)[blk * q4::W + s / 64] ^= 1 << (s % 64);
            w[sub].stripe[(blk / 8) * KB + s] ^= 1 << (blk % 8);
            println!("corruption: flipped z at sub-instance {sub}, block {blk}, slot {s}");
        }
        Bad::A => {
            let mut s = 5000usize;
            while (u64s(&w[sub].b)[blk * q4::W + s / 64] >> (s % 64)) & 1 == 0 { s += 1; }
            u64s_mut(&mut w[sub].a)[blk * q4::W + s / 64] ^= 1 << (s % 64);
            println!("corruption: flipped a at sub-instance {sub}, block {blk}, slot {s} (b = 1 there)");
        }
        Bad::Zero => {
            // the all-zero triple: every product row holds and a = A z, b = B z; only the pinned constant is wrong
            for k in 0..3 {
                for x in [&mut w[k].z, &mut w[k].a, &mut w[k].b] { u64s_mut(x)[blk * q4::W..(blk + 1) * q4::W].fill(0); }
                for i in 0..KB { w[k].stripe[(blk / 8) * KB + i] &= !(1 << (blk % 8)); }
            }
            println!("corruption: triple {blk} set to zero in z, a, b (only the pin is violated)");
        }
    }
}


