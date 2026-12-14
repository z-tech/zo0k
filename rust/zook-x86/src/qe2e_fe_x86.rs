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
use std::collections::HashMap;
use std::sync::{Condvar, Mutex};
use std::time::Instant;

#[path = "/work/zx9-nzmatched/src/q4_triple.rs"]
#[allow(dead_code, unused_imports, unused_variables)]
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
/// coefficients (c0, c1, c2, c3) of sum_t e(Y) a(Y) b(Y) over adjacent pairs
fn dense_cubic(et: &[F], at: &[F], bt: &[F]) -> [F; 4] {
    let mut c = [Z0; 4];
    for t in 0..et.len() / 2 {
        let (e0, a0, b0) = (et[2 * t], at[2 * t], bt[2 * t]);
        let (de, da, db) = (e0 + et[2 * t + 1], a0 + at[2 * t + 1], b0 + bt[2 * t + 1]);
        let ab0 = a0 * b0;
        let cross = da * b0 + a0 * db;
        let dd = da * db;
        c[0] += e0 * ab0; c[1] += de * ab0 + e0 * cross; c[2] += e0 * dd + de * cross; c[3] += de * dd;
    }
    c
}
fn fold1(v: &mut Vec<F>, r: F) { let n = v.len() / 2; for t in 0..n { v[t] = v[2 * t] + r * (v[2 * t] + v[2 * t + 1]); } v.truncate(n); }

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
struct Stats { s_ab: Vec<F>, s_c: Vec<F>, s_ab_sub: Vec<Vec<F>>, s_c_sub: Vec<Vec<F>>, img_ab: Vec<F>, img_c: Vec<F> }
struct Hidden { a: F, b: F, vc: F, vab: F, w_c: Vec<F>, w_ab: Vec<F>, d: Vec<F>, star_ok: bool, r1_ok: bool, r2_ok: bool, chain_ok: bool, stat_ok: bool, hlc_ok: bool }
struct FrontOut { msgs: Msgs, hlc: Hlc, stats: Stats, aux: Vec<F>, hid: Hidden, r: Vec<F>, z: F, rho: Vec<F>, unm: Vec<[F; 3]>, t_comb: f64, t_lc: f64, t_link: f64, t_stats: f64 }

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
    /// step 3: P^AB and P^C on Lambda of the three sub-instances -> masked skip message, challenge z
    fn skip(&mut self, ab: [&[F]; 3], c: [&[F]; 3]) -> F {
        let n = 1usize << self.p.ks;
        let mut comb = vec![Z0; n];
        for k in 0..3 { for i in 0..n { comb[i] += self.ek[k] * (ab[k][i] + c[k][i]); } }
        let g = self.co.g(self.p);
        self.skip = (0..n).map(|i| comb[i] + self.dom.vs_lam[i] * horner(g, self.dom.lam[i])).collect();
        self.ch.observe_f128_slice(&self.skip);
        let z = self.ch.sample_f128();
        self.z = z;
        let wall = self.dom.lag_comb(z);
        let wl = self.dom.lag_l(z);
        self.run = dot(&self.skip, &wall);
        self.vc = (0..3).fold(Z0, |acc, k| acc + self.ek[k] * dot(c[k], &wl));
        // P^AB(z) of the padded instance, by the verifier's reconstruction (Comb vanishes on S for a satisfying witness)
        self.cc = dot(&comb, &wall) + self.vc;
        self.vsg = self.dom.vs(z) * horner(g, z);
        self.ev = Some(R1Ev::rs(self.dom, z));
        z
    }
    fn emit(&mut self, p0: F, p2: F, p3: F) -> F {
        let l = self.p.l();
        let j = self.rho.len() + 1;
        let zcm = self.co.zcm(self.p);
        let nxt = if j < l { zs(zcm, j + 1, 1) + zs(zcm, j + 1, 2) + zs(zcm, j + 1, 3) } else { zcm[3 * l - 1] };
        let msg = [p0 + nxt, p2 + zs(zcm, j, 2), p3 + zs(zcm, j, 3)];
        self.unm.push([p0, p2, p3]);
        self.msgs.push(msg);
        self.ch.observe_f128_slice(&msg);
        let rho = self.ch.sample_f128();
        let c1 = self.run + msg[1] + msg[2];
        self.run = msg[0] + rho * (c1 + rho * (msg[1] + rho * msg[2]));
        self.rho.push(rho);
        rho
    }
    /// step 4, rounds 1..L-2: (G(1), G(inf)) of the three sub-instances -> masked cubic message, challenge rho_j
    fn round(&mut self, g1: [F; 3], ginf: [F; 3]) -> F {
        let j = self.rho.len() + 1;
        let rj = self.r[j - 1];
        let (mut s1, mut si) = (Z0, Z0);
        for k in 0..3 { s1 += self.ek[k] * g1[k]; si += self.ek[k] * ginf[k]; }
        let g0 = (self.cc + rj * s1) * (ONE + rj).inv();
        let lin = g0 + s1 + si; // G(Y) = g0 + lin Y + si Y^2
        let p0 = self.epre * (ONE + rj) * g0;
        let p2 = self.epre * ((ONE + rj) * si + lin);
        let p3 = self.epre * si;
        let rho = self.emit(p0, p2, p3);
        self.cc = g0 + rho * (lin + rho * si);
        self.epre *= ONE + rj + rho;
        rho
    }
    /// step 4, the two rounds over the sub-instance index, from the three final (a, b) pairs
    fn last_two(&mut self, a: [F; 3], b: [F; 3]) {
        let mut et: Vec<F> = self.ek.iter().map(|e| *e * self.epre).collect();
        let mut at = vec![a[0], a[1], a[2], Z0];
        let mut bt = vec![b[0], b[1], b[2], Z0];
        for _ in 0..2 {
            let c = dense_cubic(&et, &at, &bt);
            let rho = self.emit(c[0], c[2], c[3]);
            fold1(&mut et, rho); fold1(&mut at, rho); fold1(&mut bt, rho);
        }
        self.a = at[0]; self.b = bt[0]; self.e = et[0];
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
struct Pub<'a> { r: &'a [F], z: F, rho: &'a [F], lam: F, t: F, u: F, alpha: F, rl: &'a [F], eta: F, mu: F, zsq: F, etap: F, run_zc: F, run_lc: F }
fn coin_side(p: &Par, ev: &R1Ev, q: &Pub) -> (Vec<F>, Vec<F>, F) {
    let (l, l2, ks) = (p.l(), p.l2(), p.ks);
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
/// comb table: 4 * JB values, index (c + 2^CB k') * 128 + v; zero for k' = 3
fn comb_table(p: &Par, ev: &R1Ev, rho: &[F], alpha: F, beta: F, tr: Transpose, pin: usize) -> Vec<F> {
    comb_table_with_dummy(p, ev, rho, alpha, beta, tr, pin, false)
}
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
/// `zvec`: the three z-folds at rho_blk, concatenated (3 * JB values, index j + JB k').
/// `banks[k']`: 2^eb banks of 128, bank e = sum over cells with (c mod 2^eb) = e of eq(x^C on the remaining cell bits and the block) * bits.
fn tail<Ch: Challenger>(p: &Par, dom: &Dom, lc: &LinkConst, co: &Coins, zc: Zc<Ch>, zvec: &[F], banks: [&[F]; 3], eb: usize, tr: Transpose, pin: usize, commit_w2: &mut dyn FnMut(&[F]) -> [u8; 32]) -> FrontOut {
    tail_with_dummy(p, dom, lc, co, zc, zvec, banks, eb, tr, pin, false, None, commit_w2)
}
fn tail_with_dummy<Ch: Challenger>(p: &Par, dom: &Dom, lc: &LinkConst, co: &Coins, zc: Zc<Ch>, zvec: &[F], banks: [&[F]; 3], eb: usize, tr: Transpose, pin: usize, dummy_b: bool, pre: Option<TailPre>, commit_w2: &mut dyn FnMut(&[F]) -> [u8; 32]) -> FrontOut {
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
        ch.observe_f128_slice(&msg);
        let rj = ch.sample_f128();
        let c1 = run_lc + msg[1];
        run_lc = msg[0] + rj * (c1 + rj * msg[1]);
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
fn verify_front<Ch: Challenger>(p: &Par, dom: &Dom, lc: &LinkConst, ch: &mut Ch, m: &Msgs, tr: Transpose, pin: usize) -> Result<Hlc, String> {
    verify_front_with_dummy(p, dom, lc, ch, m, tr, pin, false)
}
/// Round one's challenge on the verifier side: z (univariate skip) or, with AG on, a curve point drawn by the fixed sampler.
/// AG skip: the seven fixed eq coordinates r_i = X^(2^i) / (1 + X^(2^i)), X = x (polynomial basis), i = 0..6, so that the eq
/// weight of word j of a 128-word group is X^j / D7 (D7 = all-ones element).
fn ag_pins() -> Vec<F> {
    let x = F { lo: 2, hi: 0 };
    let mut xp = x;
    (0..7).map(|_| { let r = xp * (ONE + xp).inv(); xp = xp * xp; r }).collect()
}
/// AG skip: round one's challenge is a uniform curve point drawn by the fixed sampler (ag_code.rs); A and B fold with the base
/// evaluator phi(P), the C bits with psi_0..63(P) (prefix embedding), the 158 message cells and mask coins with psi_64..221(P).
fn ag_r1_challenge<Ch: Challenger>(ch: &mut Ch) -> (F, R1Ev) {
    let pt = ag_code::sample_point(&mut || ch.sample_f128());
    let psi = ag_code::psi(&pt);
    let phi = ag_code::phi(&psi);
    (pt.x, R1Ev { la: phi.to_vec(), lc: psi[..64].to_vec(), wmsg: psi[64..].to_vec(), wmask: psi[64..].to_vec() })
}
fn r1_challenge<Ch: Challenger>(p: &Par, dom: &Dom, ch: &mut Ch) -> (F, R1Ev) {
    if p.nmsg == 64 { let z = ch.sample_f128(); (z, R1Ev::rs(dom, z)) } else { ag_r1_challenge(ch) }
}
fn verify_front_with_dummy<Ch: Challenger>(p: &Par, dom: &Dom, lc: &LinkConst, ch: &mut Ch, m: &Msgs, tr: Transpose, pin: usize, dummy_b: bool) -> Result<Hlc, String> {
    let (l, l2, cb, nb, vh) = (p.l(), p.l2(), p.cb, p.nb, p.vh());
    if m.skip.len() != p.nmsg || m.zc.len() != l || m.lc.len() != l2 { return Err("shape".into()); }
    let mut r = p.pins.clone();
    r.extend(ch.sample_f128_vec(l - p.pins.len()));
    ch.observe_f128_slice(&m.skip);
    let (z, ev) = r1_challenge(p, dom, ch);
    let mut run = dot(&m.skip, &ev.wmsg);
    let mut rho = Vec::with_capacity(l);
    for msg in &m.zc {
        ch.observe_f128_slice(msg);
        let x = ch.sample_f128();
        let c1 = run + msg[1] + msg[2];
        run = msg[0] + c1 * x + msg[1] * sq(x) + msg[2] * sq(x) * x;
        rho.push(x);
    }
    let run_zc = run;
    let lam = ch.sample_f128();
    ch.observe_f128_slice(&[m.t, m.u]);
    let alpha = ch.sample_f128();
    let beta = ch.sample_f128();
    let mut run = beta;
    let mut rl = Vec::with_capacity(l2);
    for msg in &m.lc {
        ch.observe_f128_slice(msg);
        let x = ch.sample_f128();
        let c1 = run + msg[1];
        run = msg[0] + c1 * x + msg[1] * sq(x);
        rl.push(x);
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
    ch.observe_f128_slice(&m.skip);
    let (_z, ev) = r1_challenge(p, dom, ch);
    let mut run = dot(&m.skip, &ev.wmsg);
    let mut rho = Vec::with_capacity(l);
    for msg in &m.zc {
        ch.observe_f128_slice(msg);
        let x = ch.sample_f128();
        let c1 = run + msg[1] + msg[2];
        run = msg[0] + c1 * x + msg[1] * sq(x) + msg[2] * sq(x) * x;
        rho.push(x);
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
        ch.observe_f128_slice(msg);
        let x = ch.sample_f128();
        let c1 = run + msg[1];
        run = msg[0] + c1 * x + msg[1] * sq(x);
        rl.push(x);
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
/// 16 byte tables of an F2-linear map given by its 128 images
struct LinMap { t: Vec<F> }
impl LinMap {
    fn new(img: &[F]) -> Self {
        let mut t = vec![Z0; 16 * 256];
        for byte in 0..16 { for val in 1..256usize { let low = val & val.wrapping_neg(); t[byte * 256 + val] = t[byte * 256 + (val ^ low)] + img[8 * byte + low.trailing_zeros() as usize]; } }
        LinMap { t }
    }
    #[inline]
    fn apply(&self, x: F) -> F {
        let (mut lo, mut hi) = (0u64, 0u64);
        for byte in 0..8 { let e = self.t[byte * 256 + ((x.lo >> (8 * byte)) & 255) as usize]; lo ^= e.lo; hi ^= e.hi; }
        for byte in 0..8 { let e = self.t[(8 + byte) * 256 + ((x.hi >> (8 * byte)) & 255) as usize]; lo ^= e.lo; hi ^= e.hi; }
        F128 { lo, hi }
    }
}
/// The hidden linear claim evaluated densely on the committed cells: <body, sigma1> + <coins, sigma1> + <aux, sigma2> - mu.
/// `cells[k'][c + 2^CB i]`. Returns the defect (zero iff the claim holds).
fn dense_hlc(p: &Par, lc: &LinkConst, h: &Hlc, cells: [&[F]; 3], coins: &[F], aux: &[F]) -> F {
    let (cb, nb) = (p.cb, p.nb);
    let (mc, mab) = (LinMap::new(&lc.images(&h.lam_c)), LinMap::new(&lc.images(&h.lam_ab)));
    let (ec_c, ec_i, ec_k) = (eqtab(&h.x_c[..cb]), eqtab(&h.x_c[cb..cb + nb]), eqtab(&h.x_c[cb + nb..]));
    let (ea_c, ea_i, ea_k) = (eqtab(&h.x_ab[..cb]), eqtab(&h.x_ab[cb..cb + nb]), eqtab(&h.x_ab[cb + nb..]));
    let mut acc = F256Unreduced::ZERO;
    for k in 0..3 {
        for i in 0..1usize << nb {
            let (fc, fa) = (ec_i[i] * ec_k[k], ea_i[i] * ea_k[k]);
            let blk = &cells[k][i << cb..(i + 1) << cb];
            for c in 0..1usize << cb {
                if blk[c] == Z0 { continue; }
                let kern = mc.apply(ec_c[c] * fc) + mab.apply(ea_c[c] * fa);
                acc ^= blk[c].mul_unreduced(kern);
            }
        }
    }
    acc.reduce() + dot(&h.sig1_coins, coins) + dot(&h.sig2_aux, aux) + h.mu
}

// ---------------------------------------------------------------------------------------------------------------------------------
// Toy mode: dense sub-instance kernels in Flock's message format, compared with the Python reference
// ---------------------------------------------------------------------------------------------------------------------------------
struct Fixed { v: Vec<F>, i: usize }
impl Challenger for Fixed {
    fn observe_f128(&mut self, _v: F) {}
    fn sample_f128(&mut self) -> F { let x = self.v[self.i]; self.i += 1; x }
}
struct ToySub { a: Vec<usize>, b: Vec<usize>, z: Vec<usize>, at: Vec<F>, bt: Vec<F> }
fn ext_tab(lag: &[F]) -> Vec<F> {
    let n = lag.len();
    let mut t = vec![Z0; 1 << n];
    for msk in 1..1usize << n { let low = msk & msk.wrapping_neg(); t[msk] = t[msk ^ low] + lag[low.trailing_zeros() as usize]; }
    t
}
fn parse_vec(s: &HashMap<String, Vec<u128>>, k: &str) -> Vec<F> { s.get(k).unwrap_or_else(|| panic!("missing {k}")).iter().map(|x| fx(*x)).collect() }
fn toy(path: &str) -> bool {
    let txt = std::fs::read_to_string(path).expect("vectors file");
    let mut it = txt.lines();
    let mut all_ok = true;
    let mut n_cases = 0;
    let lc = LinkConst::new();
    while let Some(head) = it.next() {
        if !head.starts_with("CASE") { continue; }
        let name = head[5..].to_string();
        let mut s: HashMap<String, Vec<u128>> = HashMap::new();
        loop {
            let line = it.next().expect("unterminated case");
            if line == "END" { break; }
            let key = line.split_whitespace().next().unwrap().to_string();
            let vals: Vec<u128> = it.next().unwrap().split_whitespace().map(|h| u128::from_str_radix(h, 16).unwrap()).collect();
            s.insert(key, vals);
        }
        let g = |k: &str| s[k][0] as usize;
        let p = { let ks = g("KS"); Par { ks, cb: g("CB"), nb: g("NB"), lb: g("LB"), pins: parse_vec(&s, "pins"), nmsg: 1 << ks } };
        let dom = Dom::new(parse_vec(&s, "s_nodes"), parse_vec(&s, "l_nodes"));
        let (l, ks, cb, nb, vh, jb) = (p.l(), p.ks, p.cb, p.nb, p.vh(), p.jb());
        let mc = parse_vec(&s, "mulcheck");
        let field_ok = mc[0] * mc[1] == mc[2] && mc[0].inv() == mc[3];
        // circuit
        let rows = |len: &str, idx: &str| -> Vec<Vec<usize>> { let mut o = 0; s[len].iter().map(|n| { let r = s[idx][o..o + *n as usize].iter().map(|x| *x as usize).collect(); o += *n as usize; r }).collect() };
        let (ra, rb) = (rows("A_len", "A_idx"), rows("B_len", "B_idx"));
        let pin = g("pin");
        let tr = |v: &[F]| -> (Vec<F>, Vec<F>) {
            let (mut ca, mut cbv) = (vec![Z0; 3 * jb], vec![Z0; 3 * jb]);
            for tid in 0..3 * jb { for c in &ra[tid] { ca[*c] += v[tid]; } for c in &rb[tid] { cbv[*c] += v[tid]; } }
            (ca, cbv)
        };
        // witness: cells[k][c + 2^CB i]; bits of a triple: tid = j + JB k
        let zc_all = parse_vec(&s, "zcells");
        let ncell = (1usize << nb) << cb;
        let cells: Vec<Vec<F>> = (0..3).map(|k| zc_all[k * ncell..(k + 1) * ncell].to_vec()).collect();
        let zbit = |i: usize, tid: usize| -> usize { let (j, k) = (tid % jb, tid / jb); ((xf(cells[k][(i << cb) + (j >> 7)]) >> (j & 127)) & 1) as usize };
        let nblk = 1usize << nb;
        let mut abit = vec![vec![0u8; 3 * jb]; nblk];
        let mut bbit = vec![vec![0u8; 3 * jb]; nblk];
        for i in 0..nblk { for tid in 0..3 * jb {
            abit[i][tid] = ra[tid].iter().fold(0, |x, c| x ^ zbit(i, *c)) as u8;
            bbit[i][tid] = rb[tid].iter().fold(0, |x, c| x ^ zbit(i, *c)) as u8;
        } }
        let per_blk = jb >> ks;
        let nyp = per_blk << nb;
        let chunk = |bits: &dyn Fn(usize, usize) -> usize, k: usize, yp: usize| -> usize { let (i, w) = (yp / per_blk, yp % per_blk); (0..1usize << ks).fold(0, |x, u| x | bits(i, k * jb + (w << ks) + u) << u) };
        let mut subs: Vec<ToySub> = (0..3).map(|k| ToySub {
            a: (0..nyp).map(|yp| chunk(&|i, t| abit[i][t] as usize, k, yp)).collect(),
            b: (0..nyp).map(|yp| chunk(&|i, t| bbit[i][t] as usize, k, yp)).collect(),
            z: (0..nyp).map(|yp| chunk(&zbit, k, yp)).collect(), at: vec![], bt: vec![],
        }).collect();
        let co = Coins { list: parse_vec(&s, "coins"), rho_sq: parse_vec(&s, "rho_sq")[0] };
        // carried-row layout round trip (INTERFACES section 2)
        let c0 = p.ncoins().div_ceil(1 << p.lb);
        let lay_ok = Coins::from_carried(&p, &co.to_carried(c0, 1 << p.lb), c0, 1 << p.lb, co.rho_sq).list == co.list;
        let chal = parse_vec(&s, "challenges");
        let mut ch = Fixed { v: chal.clone(), i: 0 };
        let mut zc = Zc::new(&p, &dom, &co, &mut ch);
        let r = zc.start();
        let rs = &r[..l - 2];
        let eqr = eqtab(rs);
        let (mut abv, mut cv) = (vec![], vec![]);
        for sub in &subs {
            let (mut ab, mut c) = (vec![], vec![]);
            for lam in &dom.lam {
                let t = ext_tab(&dom.lag_s(*lam));
                let (mut x, mut y) = (Z0, Z0);
                for yp in 0..nyp { x += eqr[yp] * t[sub.a[yp]] * t[sub.b[yp]]; y += eqr[yp] * t[sub.z[yp]]; }
                ab.push(x); c.push(y);
            }
            abv.push(ab); cv.push(c);
        }
        let z = zc.skip([&abv[0], &abv[1], &abv[2]], [&cv[0], &cv[1], &cv[2]]);
        let tz = ext_tab(&dom.lag_s(z));
        for sub in subs.iter_mut() { sub.at = sub.a.iter().map(|x| tz[*x]).collect(); sub.bt = sub.b.iter().map(|x| tz[*x]).collect(); }
        for j in 1..=l - 2 {
            let w = eqtab(&rs[j..]);
            let (mut g1, mut gi) = ([Z0; 3], [Z0; 3]);
            for (k, sub) in subs.iter().enumerate() { for t in 0..w.len() {
                g1[k] += w[t] * sub.at[2 * t + 1] * sub.bt[2 * t + 1];
                gi[k] += w[t] * (sub.at[2 * t] + sub.at[2 * t + 1]) * (sub.bt[2 * t] + sub.bt[2 * t + 1]);
            } }
            let rho = zc.round(g1, gi);
            for sub in subs.iter_mut() { fold1(&mut sub.at, rho); fold1(&mut sub.bt, rho); }
        }
        zc.last_two([subs[0].at[0], subs[1].at[0], subs[2].at[0]], [subs[0].bt[0], subs[1].bt[0], subs[2].bt[0]]);
        // kernels' captures: z-folds at rho_blk and the C banks (all CB cell bits retained)
        let eb_ = eqtab(&zc.rho[vh + cb..vh + cb + nb]);
        let ei = eqtab(&r[vh + cb..vh + cb + nb]);
        let mut zvec = vec![Z0; 3 * jb];
        let mut banks = vec![vec![Z0; 128 << cb]; 3];
        for k in 0..3 { for i in 0..nblk { for c in 0..1usize << cb { let cell = xf(cells[k][(i << cb) + c]); for v in 0..128 { if (cell >> v) & 1 == 1 {
            zvec[k * jb + c * 128 + v] += eb_[i];
            banks[k][c * 128 + v] += ei[i];
        } } } } }
        let w2_root = [0u8; 32];
        let out = tail(&p, &dom, &lc, &co, zc, &zvec, [&banks[0], &banks[1], &banks[2]], cb, &tr, pin, &mut |_| w2_root);
        // comparison with the reference
        let mut ok = field_ok && lay_ok;
        let mut cmp = |what: &str, got: &[F], want: &[F]| { let e = got == want; if !e { println!("  MISMATCH {what}: first difference at {:?} of {}", got.iter().zip(want).position(|(x, y)| x != y), want.len()); } ok &= e; e };
        cmp("skip message", &out.msgs.skip, &parse_vec(&s, "skip"));
        cmp("zero-check rounds", &out.msgs.zc.concat(), &parse_vec(&s, "zc"));
        cmp("T, U", &[out.msgs.t, out.msgs.u], &parse_vec(&s, "TU"));
        cmp("lincheck rounds", &out.msgs.lc.concat(), &parse_vec(&s, "lc"));
        cmp("z_sq", &[out.msgs.zsq], &parse_vec(&s, "zsq"));
        cmp("W2 aux cells (rho_sq, s_sq, q_1..q_127)", &out.aux, &parse_vec(&s, "aux"));
        cmp("sigma1 on the coins", &out.hlc.sig1_coins, &parse_vec(&s, "sig1_coins"));
        cmp("sigma2 on the aux cells", &out.hlc.sig2_aux, &parse_vec(&s, "sig2_aux"));
        cmp("mu", &[out.hlc.mu], &parse_vec(&s, "mu"));
        cmp("x^C", &out.hlc.x_c, &parse_vec(&s, "xC"));
        cmp("x^AB", &out.hlc.x_ab, &parse_vec(&s, "xAB"));
        cmp("lam^C", &out.hlc.lam_c, &parse_vec(&s, "lamC"));
        cmp("lam^AB", &out.hlc.lam_ab, &parse_vec(&s, "lamAB"));
        cmp("w^C", &out.hid.w_c, &parse_vec(&s, "wC"));
        cmp("w^AB", &out.hid.w_ab, &parse_vec(&s, "wAB"));
        cmp("S^AB lane banks", &out.stats.s_ab, &parse_vec(&s, "S_ab"));
        cmp("S^C lane banks", &out.stats.s_c, &parse_vec(&s, "S_c"));
        cmp("images of Lambda_C", &out.stats.img_c, &parse_vec(&s, "imgC"));
        cmp("images of Lambda_AB", &out.stats.img_ab, &parse_vec(&s, "imgAB"));
        let hd = &out.hid;
        let honest = g("honest") == 1;
        let self_ok = hd.star_ok && hd.r1_ok && hd.r2_ok && hd.chain_ok && hd.stat_ok && hd.hlc_ok;
        // verifier recomputation on the produced messages, and the claim evaluated densely on the cells
        let mut chv = Fixed { v: chal.clone(), i: 0 };
        let vh_ = verify_front(&p, &dom, &lc, &mut chv, &out.msgs, &tr, pin).unwrap();
        let v_ok = vh_ == out.hlc;
        let defect = dense_hlc(&p, &lc, &vh_, [&cells[0], &cells[1], &cells[2]], &co.list, &out.aux);
        ok &= v_ok && (self_ok == honest) && ((defect == Z0) == honest);
        println!("case {name}: KS={ks} CB={cb} NB={nb} LB={} L={l} coins={} honest={honest}: field {field_ok}, carried layout {lay_ok}, messages and claim data equal the reference: {ok}; verifier recomputation equals prover's claim data: {v_ok}; prover self-checks (*)={} R1={} R2={} chain={} stats={} claim={}; dense claim holds: {}", p.lb, p.ncoins(), hd.star_ok, hd.r1_ok, hd.r2_ok, hd.chain_ok, hd.stat_ok, hd.hlc_ok, defect == Z0);
        all_ok &= ok;
        n_cases += 1;
    }
    println!("toy: {n_cases} cases");
    all_ok && n_cases > 0
}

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
fn real_par() -> (Par, Dom) {
    let mut pins = flock_core::zerocheck::univariate_skip_optimized::small_challenges_ghash().to_vec();
    pins.extend(flock_core::zerocheck::univariate_skip_optimized::medium_challenges_ghash());
    if AG { return (Par { ks: 6, cb: 7, nb: LG, lb: 5, pins: ag_pins(), nmsg: ag_kernel::NS }, Dom::new(PHI_8_TABLE[..64].to_vec(), PHI_8_TABLE[64..128].to_vec())); }
    (Par { ks: 6, cb: 7, nb: LG, lb: 5, pins, nmsg: 64 }, Dom::new(PHI_8_TABLE[..64].to_vec(), PHI_8_TABLE[64..128].to_vec()))
}
/// Test coins (a seeded stream: a stand-in for real randomness), delivered as the carried rows of O_0 and read back from them.
fn test_coins(p: &Par, seed: u64) -> Coins {
    let mut r = Rng(seed);
    let mut list: Vec<F> = (0..p.ncoins()).map(|_| r.f()).collect();
    let o = p.nmsg + 3 * p.l();
    list[o + 2] = list[o] * list[o + 1]; // pi = rho1 * rho2 is a cell, not a coin
    let carried = Coins { list, rho_sq: r.f() }.to_carried(6, 32);
    Coins::from_carried(p, &carried, 6, 32, r.f())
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
fn give_sub_z(s: usize, z: Vec<F>) { let prev = crate::zc::set_thread_arena(s + 1); flock_core::scratch::give_f128(z); crate::zc::set_thread_arena(prev); }
fn u64s(v: &[F]) -> &[u64] { unsafe { std::slice::from_raw_parts(v.as_ptr() as *const u64, v.len() * 2) } }
fn u64s_mut(v: &mut [F]) -> &mut [u64] { unsafe { std::slice::from_raw_parts_mut(v.as_mut_ptr() as *mut u64, v.len() * 2) } }
fn bytes_of(v: &[F]) -> &[u8] { unsafe { std::slice::from_raw_parts(v.as_ptr() as *const u8, v.len() * 16) } }
fn pool1(i: usize) -> rayon::ThreadPool {
    rayon::ThreadPoolBuilder::new().num_threads(std::env::var("Q_FRONT_THREADS").ok().map(|s| s.parse::<usize>().expect("Q_FRONT_THREADS integer")).unwrap_or_else(rayon::current_num_threads)).start_handler(move |_| {  crate::zc::set_thread_arena(i + 1); }).build().unwrap()
}

// ---- lockstep hub: one instance runs at a time; when all three wait for a challenge the adapter turns their messages into the
//      protocol's message, absorbs it and draws the challenge once
struct HubSt<'a, Ch: Challenger> { turn: usize, pend: [Vec<F>; 3], want: [Option<usize>; 3], reply: [Option<Vec<F>>; 3], done: [bool; 3], drv: Zc<'a, Ch>, stage: usize, mism: usize }
struct Hub<'a, Ch: Challenger> { st: Mutex<HubSt<'a, Ch>>, cv: Condvar }
impl<'a, Ch: Challenger> Hub<'a, Ch> {
    fn enter(&self, id: usize) { let mut g = self.st.lock().unwrap(); while g.turn != id { g = self.cv.wait(g).unwrap(); } }
    fn advance(g: &mut HubSt<'a, Ch>) {
        let from = if g.turn < 3 { g.turn } else { 0 };
        for d in 1..=3 { let j = (from + d) % 3; if !g.done[j] && g.want[j].is_none() && g.reply[j].is_none() { g.turn = j; return; } }
        for j in 0..3 { if !g.done[j] && g.reply[j].is_some() { g.turn = j; return; } }
        let live: Vec<usize> = (0..3).filter(|&j| !g.done[j]).collect();
        if live.is_empty() { g.turn = usize::MAX; return; }
        let n = g.want[live[0]].unwrap();
        if live.len() != 3 || live.iter().any(|&j| g.want[j] != Some(n)) { g.mism += 1; }
        let pend = std::mem::take(&mut g.pend);
        let nl = 1usize << g.drv.p.ks;
        let ans: Vec<F> = match g.stage {
            // Flock's r_skip: six values its protocol never uses (PROTOCOL_Q step 2); not drawn from the transcript
            0 => { if n != g.drv.p.ks { g.mism += 1; } vec![Z0; n] }
            1 => { let r = g.drv.start(); let np = g.drv.p.pins.len(); if n != r.len() - 2 - np { g.mism += 1; } r[np..np + n].to_vec() }
            2 => {
                if pend.iter().any(|v| v.len() != 2 * nl) { g.mism += 1; }
                vec![g.drv.skip([&pend[0][..nl], &pend[1][..nl], &pend[2][..nl]], [&pend[0][nl..], &pend[1][nl..], &pend[2][nl..]])]
            }
            _ => { if pend.iter().any(|v| v.len() != 2) { g.mism += 1; } vec![g.drv.round([pend[0][0], pend[1][0], pend[2][0]], [pend[0][1], pend[1][1], pend[2][1]])] }
        };
        g.stage += 1;
        for &j in &live { g.reply[j] = Some(ans.clone()); g.want[j] = None; }
        g.turn = live[0];
    }
    fn observe(&self, id: usize, v: &[F]) { self.st.lock().unwrap().pend[id].extend_from_slice(v); }
    fn request(&self, id: usize, n: usize) -> Vec<F> {
        let mut g = self.st.lock().unwrap();
        g.want[id] = Some(n);
        Self::advance(&mut g);
        self.cv.notify_all();
        while !(g.turn == id && g.reply[id].is_some()) { g = self.cv.wait(g).unwrap(); }
        g.reply[id].take().unwrap()
    }
    fn finish(&self, id: usize) { let mut g = self.st.lock().unwrap(); g.done[id] = true; Self::advance(&mut g); self.cv.notify_all(); }
}
struct LockCh<'h, 'a, Ch: Challenger> { id: usize, hub: &'h Hub<'a, Ch> }
impl<'h, 'a, Ch: Challenger> Challenger for LockCh<'h, 'a, Ch> {
    fn observe_f128(&mut self, v: F) { self.hub.observe(self.id, &[v]) }
    fn observe_f128_slice(&mut self, v: &[F]) { self.hub.observe(self.id, v) }
    fn sample_f128(&mut self) -> F { self.hub.request(self.id, 1)[0] }
    fn sample_f128_vec(&mut self, n: usize) -> Vec<F> { self.hub.request(self.id, n) }
}
struct SubOut { proof: zerocheck::ZerocheckProof, claim: zerocheck::ZerocheckClaim, cap: zerocheck::CapturedSHatVC, zvec: Vec<F>, z: Option<Vec<F>>, t_ab: f64, t_zf: f64 }
struct RealOut { out: FrontOut, subs: Vec<SubOut>, mism: usize, t_total: f64, t_ab: f64, t_zf: f64, t_lock: f64, t_tail: f64 }
/// The whole front end at full size. Consumes the witness buffers; with `keep_z` the packed witnesses come back in `subs`.
fn front_real<Ch: Challenger>(p: &Par, dom: &Dom, lc: &LinkConst, co: &Coins, pools: &[rayon::ThreadPool], wit: [q4::Sub; 3], ch: &mut Ch, keep_z: bool) -> RealOut {
    let t_all = Instant::now();
    let padding = PaddingSpec { k_log: 14, useful_bits_per_block: q4::USEFUL };
    let hub = Hub { st: Mutex::new(HubSt { turn: 0, pend: Default::default(), want: [None; 3], reply: Default::default(), done: [false; 3], drv: Zc::new(p, dom, co, ch), stage: 0, mism: 0 }), cv: Condvar::new() };
    let mut subs: Vec<SubOut> = std::thread::scope(|sc| {
        let hs: Vec<_> = wit.into_iter().enumerate().map(|(i, w)| {
            let (hub, pool, padding) = (&hub, &pools[i], &padding);
            sc.spawn(move || pool.install(|| {
                hub.enter(i);
                let q4::Sub { z, a, b, stripe } = w;
                let t0 = Instant::now();
                let _ = ();
                // Flock's challenge-independent round-1 projection ("ab-precompute"), then its zero-check, nothing else
                let ab_inner = crate::zc::precompute_ab(bytes_of(&a), bytes_of(&b), M, zerocheck::K_SKIP, padding);
                let t_ab = t0.elapsed().as_secs_f64();
                let mut lch = LockCh { id: i, hub };
                let (proof, claim, cap) = crate::zc::prove_zc(bytes_of(&a), bytes_of(&b), bytes_of(&z), &stripe, M, padding, ab_inner, &mut lch);
                flock_core::scratch::give_f128(a);
                flock_core::scratch::give_f128(b);
                // z-fold at the shared block point: Flock's stripe fold kernel alone
                let t0 = Instant::now();
                let eq = flock_core::lincheck::build_eq_table(&claim.mlv_challenges[8..]);
                let zvec = crate::zc::fold_z(&stripe, M, 14, q4::USEFUL, &eq);
                let t_zf = t0.elapsed().as_secs_f64();
                crate::zc::give_u8(stripe);
                let z = if keep_z { Some(z) } else { flock_core::scratch::give_f128(z); None };
                hub.finish(i);
                SubOut { proof, claim, cap, zvec, z, t_ab, t_zf }
            }))
        }).collect();
        hs.into_iter().map(|h| h.join().unwrap()).collect()
    });
    let st = hub.st.into_inner().unwrap();
    let mism = st.mism + (st.stage != 3 + (M - 6)) as usize;
    let mut drv = st.drv;
    let t_lock = t_all.elapsed().as_secs_f64();
    let t0 = Instant::now();
    drv.last_two(std::array::from_fn(|k| subs[k].claim.a_eval), std::array::from_fn(|k| subs[k].claim.b_eval));
    let mut zvec = Vec::with_capacity(3 * KB);
    for s in subs.iter_mut() { zvec.extend_from_slice(&s.zvec); }
    let banks: [&[F]; 3] = std::array::from_fn(|k| subs[k].cap.fold8.as_deref().expect("64-bank C capture (FLOCK_WIDE_M=30, DirectFold8 on)"));
    let tr = |v: &[F]| q4::transpose_triple(v);
    // stand-in for the W2 commitment, which belongs to the opening (QOpenProver::new builds W2 from these cells and returns the root)
    let mut w2 = |aux: &[F]| -> [u8; 32] { *blake3::hash(bytes_of(aux)).as_bytes() };
    let out = tail(p, dom, lc, co, drv, &zvec, banks, 6, &tr, q4::C0, &mut w2);
    let t_tail = t0.elapsed().as_secs_f64();
    let (t_ab, t_zf) = (subs.iter().map(|s| s.t_ab).sum(), subs.iter().map(|s| s.t_zf).sum());
    RealOut { out, subs, mism, t_total: t_all.elapsed().as_secs_f64(), t_ab, t_zf, t_lock, t_tail }
}

// ---- slow path: an independent dense zero-check of the padded instance straight from the packed tables, with recorded challenges
fn word_tab(w: &[F]) -> Vec<F> {
    let mut t = vec![Z0; 8 * 256];
    for p in 0..8 { for val in 1..256usize { let low = val & val.wrapping_neg(); t[p * 256 + val] = t[p * 256 + (val ^ low)] + w[8 * p + low.trailing_zeros() as usize]; } }
    t
}
#[inline]
fn word_eval(t: &[F], w: u64) -> F {
    let (mut lo, mut hi) = (0u64, 0u64);
    for p in 0..8 { let e = t[p * 256 + ((w >> (8 * p)) & 255) as usize]; lo ^= e.lo; hi ^= e.hi; }
    F128 { lo, hi }
}
struct Slow { unm: Vec<[F; 3]>, a: F, b: F, vc: F, comb: Vec<F> }
/// `lam_idx`: indices of Lambda at which Comb is recomputed. Variables: y'_0 = bit 6 of the bit index, y'_1..7 = cell, y'_8..23 = block,
/// y'_24..25 = sub-instance; a 64-bit word w of block i is y' = w + 256 i, its bit u is skip index u.
fn slow_zc(dom: &Dom, wit: &[q4::Sub; 3], r: &[F], z: F, rho: &[F], lam_idx: &[usize]) -> Slow {
    let n = 1usize << LG;
    let tz = word_tab(&dom.lag_s(z));
    let tl: Vec<Vec<F>> = lam_idx.iter().map(|&i| word_tab(&dom.lag_s(dom.lam[i]))).collect();
    let (eq_lo, eq_hi, e_k) = (eqtab(&r[..8]), eqtab(&r[8..24]), eqtab(&r[24..26]));
    let wj: Vec<Vec<F>> = (0..=8).map(|j| if j == 0 { vec![] } else { eqtab(&r[j..8]) }).collect();
    let mut acc = [[Z0; 3]; 9];
    let mut vc = Z0;
    let mut comb = vec![Z0; lam_idx.len()];
    let (mut ablk, mut bblk) = (vec![Z0; 4 * n], vec![Z0; 4 * n]);
    let (mut ca, mut cb) = (vec![Z0; 256], vec![Z0; 256]);
    for k in 0..3 {
        let (zw, aw, bw) = (u64s(&wit[k].z), u64s(&wit[k].a), u64s(&wit[k].b));
        for i in 0..n {
            let wgt = eq_hi[i] * e_k[k];
            let (zb, ab, bb) = (&zw[i * 256..(i + 1) * 256], &aw[i * 256..(i + 1) * 256], &bw[i * 256..(i + 1) * 256]);
            let mut v = F256Unreduced::ZERO;
            for w in 0..256 { ca[w] = word_eval(&tz, ab[w]); cb[w] = word_eval(&tz, bb[w]); if zb[w] != 0 { v ^= eq_lo[w].mul_unreduced(word_eval(&tz, zb[w])); } }
            vc += wgt * v.reduce();
            for (li, t) in tl.iter().enumerate() {
                let mut v = F256Unreduced::ZERO;
                for w in 0..256 { if (ab[w] | zb[w]) != 0 { v ^= eq_lo[w].mul_unreduced(word_eval(t, ab[w]) * word_eval(t, bb[w]) + word_eval(t, zb[w])); } }
                comb[li] += wgt * v.reduce();
            }
            for j in 1..=8 {
                let half = 128 >> (j - 1);
                let (mut s0, mut s1, mut s2) = (F256Unreduced::ZERO, F256Unreduced::ZERO, F256Unreduced::ZERO);
                let rj = rho[j - 1];
                for t in 0..half {
                    let (a0, b0) = (ca[2 * t], cb[2 * t]);
                    let (da, db) = (a0 + ca[2 * t + 1], b0 + cb[2 * t + 1]);
                    let w = wj[j][t];
                    s0 ^= w.mul_unreduced(a0 * b0);
                    s1 ^= w.mul_unreduced(da * b0 + a0 * db);
                    s2 ^= w.mul_unreduced(da * db);
                    ca[t] = a0 + rj * da; cb[t] = b0 + rj * db;
                }
                acc[j][0] += wgt * s0.reduce(); acc[j][1] += wgt * s1.reduce(); acc[j][2] += wgt * s2.reduce();
            }
            ablk[k * n + i] = ca[0]; bblk[k * n + i] = cb[0];
        }
    }
    let mut unm = Vec::with_capacity(26);
    let mut epre = ONE;
    for j in 1..=8 {
        let rj = r[j - 1];
        unm.push([epre * (ONE + rj) * acc[j][0], epre * ((ONE + rj) * acc[j][2] + acc[j][1]), epre * acc[j][2]]);
        epre *= ONE + rj + rho[j - 1];
    }
    let mut et: Vec<F> = eqtab(&r[8..26]).into_iter().map(|e| e * epre).collect();
    for j in 9..=26 {
        let c = dense_cubic(&et, &ablk, &bblk);
        unm.push([c[0], c[2], c[3]]);
        fold1(&mut et, rho[j - 1]); fold1(&mut ablk, rho[j - 1]); fold1(&mut bblk, rho[j - 1]);
    }
    Slow { unm, a: ablk[0], b: bblk[0], vc, comb }
}

// ---- prove_fast_core against recorded challenges: its zero-check messages must equal those of the direct call
struct Replay { r_outer: Vec<F>, singles: Vec<F>, vecs: usize, pos: usize, junk: Rng }
impl Challenger for Replay {
    fn observe_f128(&mut self, _v: F) {}
    fn sample_f128(&mut self) -> F { let x = if self.pos < self.singles.len() { self.singles[self.pos] } else { self.junk.f() }; self.pos += 1; x }
    fn sample_f128_vec(&mut self, n: usize) -> Vec<F> { self.vecs += 1; match self.vecs { 1 => vec![Z0; n], 2 => { assert_eq!(n, self.r_outer.len()); self.r_outer.clone() } _ => (0..n).map(|_| self.junk.f()).collect() } }
}
fn retire(mut core: flock_prover::prover::ProveCore) { flock_core::scratch::give_f128(std::mem::take(&mut core.z_packed)); drop(core); }

#[derive(Clone, Copy, PartialEq)]
enum Bad { None, Z, A, Zero }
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

fn check(bad: Bad) -> bool {
    let (p, dom) = real_par();
    let lc = LinkConst::new();
    let n = 1usize << LG;
    let pools: Vec<rayon::ThreadPool> = (0..3).map(pool1).collect();
    let co = test_coins(&p, 0xC01);
    let bl = blocks(0xC0FFEE, 4 * n);
    let mk = || { let mut ch = FsChallenger::with_hash(b"qfe-front-v0", HashKind::Blake3); ch.observe_label(b"statement and O_0 roots are absorbed by the caller"); ch };
    let mut wit = gen_wit(&bl);
    corrupt(&mut wit, bad);
    let mut ch = mk();
    let t = Instant::now();
    let ro = front_real(&p, &dom, &lc, &co, &pools, wit, &mut ch, true);
    println!("front end ran in {:.3} s (first run of the process, untimed conditions); lockstep request mismatches {}", t.elapsed().as_secs_f64(), ro.mism);
    let o = &ro.out;
    let hd = &o.hid;
    let honest = bad == Bad::None;
    let mut ok = ro.mism == 0;
    println!("prover self-checks: zero-check end relation (*) {}, R1 {}, R2 {}, chain identity {}, statistics identities (V^C, s^AB) {}, claim by statistics {}", hd.star_ok, hd.r1_ok, hd.r2_ok, hd.chain_ok, hd.stat_ok, hd.hlc_ok);
    // 1. verifier recomputation on the transcript
    let mut chv = mk();
    let vh = verify_front(&p, &dom, &lc, &mut chv, &o.msgs, &|v| q4::transpose_triple(v), q4::C0).unwrap();
    let v_ok = vh == o.hlc && chv.sample_f128() == ch.sample_f128();
    println!("verifier recomputation (run_zc, run_lc, comb by transpose_triple, w^AB, w^C, points, lam, sigma1 on coins, sigma2, mu) equals the prover's claim data, transcripts in step: {v_ok}");
    ok &= v_ok;
    // 2. the hidden linear claim, densely, on the committed cells
    let t = Instant::now();
    let cells: [&[F]; 3] = std::array::from_fn(|k| ro.subs[k].z.as_deref().unwrap());
    let defect = dense_hlc(&p, &lc, &vh, cells, &co.list, &o.aux);
    println!("hidden linear claim <msg1, sigma1> + <msg2, sigma2> = mu evaluated on all 3 * 2^23 body cells, 163 coins, 129 aux cells with the VERIFIER's data: {} ({:.1} s)", if defect == Z0 { "HOLDS" } else { "FAILS" }, t.elapsed().as_secs_f64());
    ok &= (defect == Z0) == honest;
    if !honest {
        let caught = defect != Z0;
        println!("RESULT check (corrupted witness): {}", if caught && ok { "PASS: the claim fails" } else { "FAIL" });
        return caught && ok;
    }
    ok &= hd.star_ok && hd.r1_ok && hd.r2_ok && hd.chain_ok && hd.stat_ok && hd.hlc_ok;
    // 3. statistics in lane-bank form against the definition, on sampled lanes (all 128 bit positions), per sub-instance
    let t = Instant::now();
    let (ei_c, ei_ab) = (eqtab(&o.hlc.x_c[7..23]), eqtab(&o.hlc.x_ab[7..23]));
    let (eh_c, eh_ab) = (eqtab(&o.hlc.x_c[5..7]), eqtab(&o.hlc.x_ab[5..7]));
    let (ek_c, ek_ab) = (eqtab(&o.hlc.x_c[23..]), eqtab(&o.hlc.x_ab[23..]));
    let lanes_s = [0usize, 7, 16, 31];
    let mut stat_bad = 0;
    for &lane in &lanes_s {
        let (mut tot_c, mut tot_ab) = (vec![Z0; 128], vec![Z0; 128]);
        for k in 0..3 {
            let (mut sc, mut sa) = (vec![Z0; 128], vec![Z0; 128]);
            for i in 0..n { for h in 0..4 {
                let cell = xf(cells[k][128 * i + lane + 32 * h]);
                let (wc, wa) = (eh_c[h] * ei_c[i], eh_ab[h] * ei_ab[i]);
                let mut x = cell;
                while x != 0 { let v = x.trailing_zeros() as usize; sc[v] += wc; sa[v] += wa; x &= x - 1; }
            } }
            stat_bad += (sc != o.stats.s_c_sub[k][lane * 128..(lane + 1) * 128]) as usize + (sa != o.stats.s_ab_sub[k][lane * 128..(lane + 1) * 128]) as usize;
            for v in 0..128 { tot_c[v] += ek_c[k] * sc[v]; tot_ab[v] += ek_ab[k] * sa[v]; }
        }
        stat_bad += (tot_c != o.stats.s_c[lane * 128..(lane + 1) * 128]) as usize + (tot_ab != o.stats.s_ab[lane * 128..(lane + 1) * 128]) as usize;
    }
    // V^iota = sum_(lane, v) eq(x_lane, lane) w_v S[lane][v]
    let vi = |s: &[F], x: &[F], w: &[F]| { let el = eqtab(&x[..5]); (0..32).fold(Z0, |acc, lane| acc + el[lane] * dot(w, &s[lane * 128..(lane + 1) * 128])) };
    let id_ok = vi(&o.stats.s_c, &o.hlc.x_c, &hd.w_c) == hd.vc && vi(&o.stats.s_ab, &o.hlc.x_ab, &hd.w_ab) == hd.vab;
    // Flock's own 128-vector: s_hat_v_c of each sub-instance is the lane-bank statistic folded over the lanes
    let el = eqtab(&o.hlc.x_c[..5]);
    let shat_ok = (0..3).all(|k| (0..128).all(|v| (0..32).fold(Z0, |acc, lane| acc + el[lane] * o.stats.s_c_sub[k][lane * 128 + v]) == ro.subs[k].cap.s_hat_v_c[v]));
    println!("lane-bank statistics S^C, S^AB: lanes {lanes_s:?} x 128 bit positions x 3 sub-instances and combined, against the definition on the packed witness: {} mismatching rows of {}; identity V = sum eq(x_lane) w S for both claims: {id_ok}; folded over the lanes equals Flock's s_hat_v_c: {shat_ok} ({:.1} s)", stat_bad, lanes_s.len() * 8, t.elapsed().as_secs_f64());
    ok &= stat_bad == 0 && id_ok && shat_ok;
    // 4. slow path: every unmasked round polynomial, the final a, b, V^C, and Comb at three points of Lambda, from the tables
    let t = Instant::now();
    let wit = gen_wit(&bl);
    let lam_idx = [0usize, 17, 63];
    let sl = slow_zc(&dom, &wit, &o.r, o.z, &o.rho, &lam_idx);
    let zcm = co.zcm(&p);
    let mut round_bad = 0;
    for j in 1..=26 {
        let nxt = if j < 26 { zs(zcm, j + 1, 1) + zs(zcm, j + 1, 2) + zs(zcm, j + 1, 3) } else { zcm[77] };
        let m = o.msgs.zc[j - 1];
        let unmasked = [m[0] + nxt, m[1] + zs(zcm, j, 2), m[2] + zs(zcm, j, 3)];
        if unmasked != sl.unm[j - 1] || o.unm[j - 1] != sl.unm[j - 1] { round_bad += 1; println!("  round {j}: message minus mask differs from the slow path"); }
    }
    let g = co.g(&p);
    let skip_bad = lam_idx.iter().enumerate().filter(|(li, i)| o.msgs.skip[**i] + dom.vs_lam[**i] * horner(g, dom.lam[**i]) != sl.comb[*li]).count();
    let fin_ok = sl.a == hd.a && sl.b == hd.b && sl.vc == hd.vc;
    println!("slow path (dense, from the packed a, b, z; independent of Flock's kernels): {} of 26 round messages minus masks differ from the recomputed (p0, p2, p3); skip message minus V_S g at Lambda indices {lam_idx:?}: {skip_bad} differ; final a, b and V^C equal: {fin_ok} ({:.1} s)", round_bad, t.elapsed().as_secs_f64());
    ok &= round_bad == 0 && skip_bad == 0 && fin_ok;
    // z-folds on sampled slots
    let eb = eqtab(&o.rho[8..24]);
    let mut zf_bad = 0;
    let mut zf_n = 0;
    for k in 0..3 { let zw = u64s(&wit[k].z); for s in (0..q4::USEFUL).step_by(61) {
        let mut acc = Z0;
        for i in 0..n { if (zw[i * 256 + s / 64] >> (s % 64)) & 1 == 1 { acc += eb[i]; } }
        zf_bad += (acc != ro.subs[k].zvec[s]) as usize; zf_n += 1;
    } }
    println!("z-folds at rho_blk: {zf_bad} of {zf_n} sampled slots differ from the definition");
    ok &= zf_bad == 0;
    // 5. prove_fast_core with the same challenges: identical zero-check messages
    let mut setup = flock_prover::r1cs_hashes::blake3::Blake3Setup::with_profile(n, flock_prover::pcs::ligerito::LigeritoProfile::Secure);
    setup.pcs_params.merkle_hash = HashKind::Blake3;
    flock_core::scratch::clear();
    let mut same = 0;
    let mut singles = vec![o.z];
    singles.extend_from_slice(&o.rho[..24]);
    for (k, w) in wit.into_iter().enumerate() {
        let mut rp = Replay { r_outer: o.r[7..24].to_vec(), singles: singles.clone(), vecs: 0, pos: 0, junk: Rng(99) };
        let q4::Sub { z, a, b, stripe } = w;
        let core = pools[k].install(|| flock_prover::prover::prove_fast_core(&setup.r1cs, &setup.pcs_params, z, a, b, stripe, setup.lincheck_circuit(), &mut rp));
        let d = &ro.subs[k];
        let e = core.zc_proof == d.proof && core.s_hat_v_c.s_hat_v_c == d.cap.s_hat_v_c;
        same += e as usize;
        pools[k].install(|| retire(core));
    }
    println!("prove_fast_core replayed with the recorded challenges: zero-check proof objects and s_hat_v_c identical to the direct zero-check call for {same} of 3 sub-instances");
    ok &= same == 3;
    println!("RESULT check: {}", if ok { "PASS" } else { "FAIL" });
    ok
}

fn time(runs: usize) -> bool {
    let (p, dom) = real_par();
    let lc = LinkConst::new();
    let n = 1usize << LG;
    let mut setup = flock_prover::r1cs_hashes::blake3::Blake3Setup::with_profile(n, flock_prover::pcs::ligerito::LigeritoProfile::Secure);
    setup.pcs_params.merkle_hash = HashKind::Blake3;
    flock_core::scratch::clear(); // the setup's pre-warm set serves arena 0, which nothing here uses
    let pools: Vec<rayon::ThreadPool> = (0..3).map(pool1).collect();
    crate::zc::open_classes();
    let co = test_coins(&p, 0xC01);
    let sets: Vec<Vec<Compression>> = (0..2).map(|i| blocks(0xC0FFEE ^ i as u64, 4 * n)).collect();
    let warm: usize = std::env::var("Q_WARM").ok().and_then(|x| x.parse().ok()).unwrap_or(2);
    let (mut tf, mut tb, mut parts) = (vec![], vec![], vec![vec![]; 8]);
    let mut ok = true;
    println!("threads={} m={M} sub-instances=3 x 2^{LG} blocks (2^18 tight compressions)", rayon::current_num_threads());
    for run in 0..warm + runs {
        if run == warm { let b = crate::zc::touch_parked(); println!("warm-up done: {} MiB parked and touched", b >> 20); }
        // ---- the front end
        let wit = gen_wit(&sets[run % 2]);
        let mut ch = FsChallenger::with_hash(b"qfe-front-v0", HashKind::Blake3);
        let (c0, f0) = (cpu_s(), faults().0);
        let ro = front_real(&p, &dom, &lc, &co, &pools, wit, &mut ch, false);
        let (cf, ff) = (cpu_s() - c0, faults().0 - f0);
        let hd = &ro.out.hid;
        ok &= ro.mism == 0 && hd.star_ok && hd.r1_ok && hd.r2_ok && hd.chain_ok && hd.stat_ok && hd.hlc_ok;
        let o = &ro.out;
        // ---- baseline: three plain prove_fast_core runs (Flock's projection + zero-check + ITS lincheck) on the same witness
        let wit = gen_wit(&sets[run % 2]);
        let mut chb = FsChallenger::with_hash(b"qfe-front-v0", HashKind::Blake3);
        let (c0, f0) = (cpu_s(), faults().0);
        let t = Instant::now();
        for (k, w) in wit.into_iter().enumerate() {
            let q4::Sub { z, a, b, stripe } = w;
            pools[k].install(|| { let core = flock_prover::prover::prove_fast_core(&setup.r1cs, &setup.pcs_params, z, a, b, stripe, setup.lincheck_circuit(), &mut chb); std::hint::black_box(&core); retire(core); });
        }
        let base = t.elapsed().as_secs_f64();
        let (cb, fb) = (cpu_s() - c0, faults().0 - f0);
        if run >= warm {
            tf.push(ro.t_total); tb.push(base);
            let zc_only = ro.t_lock - ro.t_ab - ro.t_zf;
            for (i, v) in [ro.t_ab, zc_only, ro.t_zf, ro.t_tail, o.t_comb, o.t_lc, o.t_stats, o.t_link].into_iter().enumerate() { parts[i].push(v); }
            println!("run {}: front end {:.3} s (cpu {cf:.3}, minor faults {ff}) [projection x3 {:.3}, zero-check lockstep+adapter {:.3}, z-fold x3 {:.3}, tail {:.4}: comb {:.4} lincheck {:.4} lane-bank stats {:.4} link+claim+images {:.4}]   3 x prove_fast_core {base:.3} s (cpu {cb:.3}, minor faults {fb})   self-checks {}",
                run + 1 - warm, ro.t_total, ro.t_ab, zc_only, ro.t_zf, ro.t_tail, o.t_comb, o.t_lc, o.t_stats, o.t_link, ok);
        }
    }
    let mn = |v: &Vec<f64>| v.iter().cloned().fold(f64::MAX, f64::min);
    println!("MEDIAN front end {:.3} s (min {:.3})   3 x prove_fast_core {:.3} s (min {:.3})   peak rss {:.0} MiB", med(tf.clone()), mn(&tf), med(tb.clone()), mn(&tb), faults().1);
    let names = ["projection x3", "zero-check lockstep + adapter", "z-fold x3", "tail", "  comb (transpose_triple)", "  lincheck 9 rounds", "  lane-bank statistics", "  link + claim data + images"];
    for (i, nm) in names.iter().enumerate() { println!("  MEDIAN {nm}: {:.4} s", med(parts[i].clone())); }
    ok
}

fn fe_main() {
    let a: Vec<String> = std::env::args().collect();
    let mode = a.get(1).map(|s| s.as_str()).unwrap_or("toy");
    let ok = match mode {
        "toy" => toy(&a[2]),
        "check" | "time" => {
            assert!(std::env::var_os("Q_SKIP_L0_COMMIT").is_some() && crate::zc::ranked_m(M), "set FLOCK_WIDE_M=30 Q_SKIP_L0_COMMIT=1");
            let _ = flock_prover::init_perf_thread_pool();
            if mode == "check" {
                check(match a.get(2).map(|s| s.as_str()).unwrap_or("none") { "none" => Bad::None, "z" => Bad::Z, "a" => Bad::A, "zero" => Bad::Zero, _ => panic!("bad kind") })
            } else { time(a.get(2).and_then(|x| x.parse().ok()).unwrap_or(7)) }
        }
        _ => panic!("mode"),
    };
    println!("RESULT {mode}: {}", if ok { "PASS" } else { "FAIL" });
    if !ok { std::process::exit(1); }
}
