// AG skip, Step 1 (AG_DESIGN.md section 3): scalar reference of the complete new round one on a toy stacked instance,
// false witnesses, and a cross-check of the production suffix kernel against the direct definition on the real layout.
// EXPERIMENTAL; example program in the private copy ~/zx6-agv (tree/crates/flock-prover/examples/ag_step1.rs).
// Prints RESULT ag_step1: PASS/FAIL.
//
// Layout (real, AG_DESIGN.md 1.1 / 2.3(a)): u64 word index w = 2*cell + h, cell = k*2^(nb+7) + i*2^7 + c;
// zero-check variables x = bits of w in Zook r order: r[0] = h (lo/hi half), r[1..7] = cell bits 0..5 (the seven AG
// pins r_i = X^(2^i)/(1+X^(2^i))), r[7] = cell bit 6, r[8..8+nb] = block i, last two = quarter k (3 = dummy).
// Skip coordinate s = bit s of the word (G bits 0..5). Group g = w >> 7 (128 words). Toy: nb = 3, l = 13.
//
// Part A (toy, scalar, independent of the kernel):
//  A0 own naive B(Ra, Rb) == ag_code::ag_full_product on every word; eq(pins, j) == X^j / D7 for j < 128.
//  A1 S_t = sum_x eq(x, r) suffix_t(a(x) x b(x)) with eq as a 13-fold product; prefix_s = sum_x eq (a&b + c)_s == 0.
//  A2 grouped packing sum_g eq(r[7..], g) * V_g / D7 == S (V_g bit j = suffix bit of word j of group g).
//  A3 production kernel ag_kernel::ag_suffix (toy groups, toy eq weights) / D7 == S.
//  A4 P = ag_code::sample_point (real sampler), psi, phi:
//     sum_x eq(x,r)[a'(x) b'(x) + c''(x)] == <S, psi_64..221(P)>, a' = sum_s a(x,s) phi_s, c'' = sum_s c(x,s) psi_s;
//     AB claim cc = <S, psi_suf> + vc == sum_x eq a'b'; vc via the zfront formula (64-bank capture, e6 = eqtab(r[1..7]),
//     bit_weights_c = psi_(v&63) * eq(r[0], v>>6)) == direct vc; mask: run - vsg == <S, psi_suf>.
//  Repeated for TRIALS independent (r, P).
// Part B (false witnesses, live3 = false so the dummy quarter is included): flip one bit of c in a live quarter;
//  flip one bit of a in quarter 3 at a position with b = 1. Each: prefix != 0 and the A4 identity fails at P (S recomputed
//  honestly from the false witness), for every trial.
// Part C (real layout, full size, exact production hook code): rf = 6 zeros || 7 pins || 19 random; group weights
//  lo[g & 511] * hi[g >> 9] (lo = eqtab(rz[..9]), hi = eqtab(rz[9..])), ng = 3 << 17; random a, b on three slices of 1024
//  groups (start of quarter 0, middle of quarter 1, end of quarter 2), zero elsewhere; ag_suffix over the whole buffer and
//  per slice, times D7^-1, == direct sum over the slice words of eq(x, r) (26-fold product) * suffix bits.
#![allow(dead_code, clippy::all)]
#[path = "/work/zx6-agv/src/ag_code.rs"]
mod ag_code;
#[path = "/work/zx6-agv/src/ag_kernel.rs"]
mod ag_kernel;
use flock_core::field::F128;
type F = F128;
const Z0: F = F128::ZERO;
const ONE: F = F128::ONE;
const NS: usize = 158;

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E3779B97F4A7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58476D1CE4E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D049BB133111EB);
        z ^ (z >> 31)
    }
    fn f(&mut self) -> F { F128 { lo: self.next(), hi: self.next() } }
}
fn ad(a: F, b: F) -> F { F128 { lo: a.lo ^ b.lo, hi: a.hi ^ b.hi } }
fn dot(a: &[F], b: &[F]) -> F { a.iter().zip(b).fold(Z0, |s, (x, y)| ad(s, *x * *y)) }
// copied from qe2e_fe_x86.rs (eqtab: index bit j belongs to pt[j]; ag_pins)
fn eqtab(pt: &[F]) -> Vec<F> {
    let mut t = vec![ONE];
    for p in pt { let n = t.len(); let mut u = Vec::with_capacity(2 * n); for e in &t { u.push(*e * ad(ONE, *p)); } for e in &t { u.push(*e * *p); } t = u; }
    t
}
fn ag_pins() -> Vec<F> {
    let x = F { lo: 2, hi: 0 };
    let mut xp = x;
    (0..7).map(|_| { let r = xp * ad(ONE, xp).inv(); xp = xp * xp; r }).collect()
}
/// eq(x, r) as a product over the bits of x (definition; no table)
fn eq_direct(x: usize, r: &[F]) -> F {
    let mut e = ONE;
    for (t, rt) in r.iter().enumerate() { e = e * if (x >> t) & 1 == 1 { *rt } else { ad(ONE, *rt) }; }
    e
}
fn bit(v: &[u64], i: usize) -> u64 { (v[i / 64] >> (i % 64)) & 1 }
/// own naive B(Ra, Rb): 222 bits as [u64; 4]; u = R a by row parities, block convolution of paper (4.3)
fn naive_product(a: u64, b: u64) -> [u64; 4] {
    let ext = |x: u64| -> Vec<u64> { (0..222).map(|i| ((ag_code::AG_R[i] & x).count_ones() & 1) as u64).collect() };
    let (u, v) = (ext(a), ext(b));
    let blk = |k: usize, i: usize| 64 * k + i;
    let mut out = [0u64; 4];
    for i in 0..64 { out[0] |= (u[i] & v[i]) << i; }
    for (ob, n) in [(1usize, 64usize), (2, 64), (3, 30)] {
        for i in 0..n {
            let mut s = 0u64;
            for k in 0..=ob { if ob - k == 3 && i >= 30 || k == 3 && i >= 30 { continue; } s ^= u[blk(k, i)] & v[blk(ob - k, i)]; }
            out[ob] |= s << i;
        }
    }
    out
}

struct Toy { l: usize, nw: usize, a: Vec<u64>, b: Vec<u64>, c: Vec<u64> }
fn toy(rng: &mut Rng, nb: usize) -> Toy {
    let l = 1 + 7 + nb + 2;
    let nw = 1usize << l;
    let qw = nw / 4;
    let (mut a, mut b, mut c) = (vec![0u64; nw], vec![0u64; nw], vec![0u64; nw]);
    // public block-uniform B for the dummy quarter: one block's 2^8 words, repeated
    let bblk: Vec<u64> = (0..256).map(|_| rng.next()).collect();
    for w in 0..nw {
        if w >= 3 * qw { b[w] = bblk[w & 255]; } else { a[w] = rng.next(); b[w] = rng.next(); c[w] = a[w] & b[w]; }
    }
    Toy { l, nw, a, b, c }
}

struct R1 { s: Vec<F>, prefix_nz: usize, lhs: F, rhs: F, ab: F, vc: F, vc_fold: F, mask_ok: bool }
/// the whole new round one from the definitions, for a fixed r and point stream
fn round_one(t: &Toy, r: &[F], rng: &mut Rng, kernel_check: &mut Vec<String>) -> R1 {
    let d7inv = F { lo: !0, hi: !0 }.inv();
    // A1 direct S and prefix
    let mut s = vec![Z0; NS];
    let mut pre = vec![Z0; 64];
    let mut eqs = Vec::with_capacity(t.nw);
    for x in 0..t.nw {
        let e = eq_direct(x, r);
        eqs.push(e);
        let p = naive_product(t.a[x], t.b[x]);
        let pz = p[0] ^ t.c[x];
        for i in 0..64 { if (pz >> i) & 1 == 1 { pre[i] = ad(pre[i], e); } }
        for tt in 0..NS { if bit(&p[1..], tt) == 1 { s[tt] = ad(s[tt], e); } }
    }
    let prefix_nz = pre.iter().filter(|v| **v != Z0).count();
    // A2 grouped packing
    let ng = t.nw >> 7;
    let wg = eqtab(&r[7..]);
    assert_eq!(wg.len(), ng);
    let mut sg = vec![Z0; NS];
    for g in 0..ng {
        for tt in 0..NS {
            let mut v = Z0;
            for j in 0..128 { let p = ag_code::ag_product(t.a[128 * g + j], t.b[128 * g + j]); if bit(&p, tt) == 1 { if j < 64 { v.lo |= 1 << j } else { v.hi |= 1 << (j - 64) } } }
            sg[tt] = ad(sg[tt], wg[g] * v);
        }
    }
    let sg: Vec<F> = sg.into_iter().map(|v| v * d7inv).collect();
    if sg != s { kernel_check.push("A2 grouped X^j/D7 packing != direct S".into()); }
    // A3 production kernel on the toy groups
    let sk: Vec<F> = ag_kernel::ag_suffix(&t.a, &t.b, &wg).into_iter().map(|v| v * d7inv).collect();
    if sk != s { kernel_check.push("A3 ag_kernel::ag_suffix / D7 != direct S".into()); }
    // A4 curve point with the real sampler
    let pt = ag_code::sample_point(&mut || rng.f());
    let psi = ag_code::psi(&pt);
    let phi = ag_code::phi(&psi);
    let (mut lhs, mut ab, mut vc) = (Z0, Z0, Z0);
    for x in 0..t.nw {
        let ev = |w: u64, tab: &[F]| (0..64).fold(Z0, |acc, si| if (w >> si) & 1 == 1 { ad(acc, tab[si]) } else { acc });
        let a1 = ev(t.a[x], &phi[..]);
        let b1 = ev(t.b[x], &phi[..]);
        let c2 = ev(t.c[x], &psi[..64]);
        lhs = ad(lhs, eqs[x] * ad(a1 * b1, c2));
        ab = ad(ab, eqs[x] * (a1 * b1));
        vc = ad(vc, eqs[x] * c2);
    }
    let rhs = dot(&s, &psi[64..]);
    // vc the zfront way: 64-bank capture fold8[bank*128 + v], bank = G bits 7..12 (r[1..7]), v = G bits 0..6, folded over r[7..]
    let mut fold8 = vec![Z0; 64 * 128];
    for x in 0..t.nw {
        let (h, bank, rest) = (x & 1, (x >> 1) & 63, x >> 7);
        let e = eq_direct(rest, &r[7..]);
        for sb in 0..64 { if (t.c[x] >> sb) & 1 == 1 { let v = sb + 64 * h; fold8[bank * 128 + v] = ad(fold8[bank * 128 + v], e); } }
    }
    let e6 = eqtab(&r[1..7]);
    let mut shat = vec![Z0; 128];
    for bank in 0..64 { for v in 0..128 { shat[v] = ad(shat[v], e6[bank] * fold8[bank * 128 + v]); } }
    let evh = eqtab(&r[..1]);
    let w_c: Vec<F> = (0..128).map(|v| psi[v & 63] * evh[v >> 6]).collect();
    let vc_fold = dot(&w_c, &shat);
    // mask (zfront skip_ag): skip = S + M, run = <skip, psi_suf>, vsg = <M, psi_suf>
    let m: Vec<F> = (0..NS).map(|_| rng.f()).collect();
    let skip: Vec<F> = (0..NS).map(|i| ad(s[i], m[i])).collect();
    let mask_ok = ad(dot(&skip, &psi[64..]), dot(&m, &psi[64..])) == rhs;
    R1 { s, prefix_nz, lhs, rhs, ab, vc, vc_fold, mask_ok }
}

fn main() {
    let trials: usize = std::env::args().nth(1).map(|v| v.parse().unwrap()).unwrap_or(16);
    let mut fails: Vec<String> = Vec::new();
    let mut rng = Rng(0x5eed_a6_0001);
    let nb = 3;
    let t0 = std::time::Instant::now();
    println!("ag_step1: source commit {}", ag_code::AG_SRC_COMMIT);
    // ---- A0
    let pins = ag_pins();
    let d7 = F { lo: !0, hi: !0 };
    let e7 = eqtab(&pins);
    let mut xj = ONE;
    let mut ok = true;
    for j in 0..128 { if e7[j] * d7 != xj { ok = false; } xj = xj * F { lo: 2, hi: 0 }; }
    println!("  [{}] A0 eq(pins, j) == X^j / D7 for all j < 128", if ok { "ok" } else { "FAIL" });
    if !ok { fails.push("A0 pins".into()); }
    let honest = toy(&mut rng, nb);
    println!("  toy: nb = {nb}, l = {} variables, {} words per arm, {} groups; quarter 3 dummy (A = c = 0, block-uniform B)", honest.l, honest.nw, honest.nw >> 7);
    let mut bad = 0;
    for x in 0..honest.nw {
        let (p, q) = (naive_product(honest.a[x], honest.b[x]), ag_code::ag_full_product(honest.a[x], honest.b[x]));
        if p != q { bad += 1; }
    }
    for _ in 0..2000 { let (a, b) = (rng.next(), rng.next()); if naive_product(a, b) != ag_code::ag_full_product(a, b) { bad += 1; } }
    println!("  [{}] A0 naive B(Ra,Rb) == ag_full_product ({} toy words + 2000 random pairs; mismatches {bad})", if bad == 0 { "ok" } else { "FAIL" }, honest.nw);
    if bad != 0 { fails.push("A0 product".into()); }
    // ---- A: honest
    let mut a_ok = [0usize; 7];
    for tr in 0..trials {
        let mut r = pins.clone();
        r.extend((0..honest.l - 7).map(|_| rng.f()));
        let mut kc = Vec::new();
        let o = round_one(&honest, &r, &mut rng, &mut kc);
        let checks = [o.prefix_nz == 0, kc.is_empty(), o.lhs == o.rhs, ad(o.rhs, o.vc) == o.ab, o.vc_fold == o.vc, o.mask_ok, o.s.iter().any(|v| *v != Z0)];
        for (i, c) in checks.iter().enumerate() { if *c { a_ok[i] += 1; } }
        if !checks.iter().all(|c| *c) { fails.push(format!("A trial {tr}: {:?} {:?}", checks, kc)); }
        if tr == 0 { println!("  trial 0: S[0] = {:016x}{:016x}, <S,psi_suf> = {:016x}{:016x}", o.s[0].hi, o.s[0].lo, o.rhs.hi, o.rhs.lo); }
    }
    let names = ["A1 prefix == 0 (64 coords)", "A2/A3 grouped packing and ag_suffix kernel == direct S", "A4 sum eq [a'b' + c''] == <S, psi_64..221(P)>",
                 "A4 AB claim cc = <S,psi_suf> + vc == sum eq a'b'", "A4 vc via 64-bank capture (zfront formula) == direct vc", "A4 mask: run - vsg == <S, psi_suf>", "S nonzero (non-vacuous)"];
    for i in 0..7 { println!("  [{}] {} : {}/{} trials", if a_ok[i] == trials { "ok" } else { "FAIL" }, names[i], a_ok[i], trials); }
    // ---- B: false witnesses
    let qw = honest.nw / 4;
    let mut fc = Toy { l: honest.l, nw: honest.nw, a: honest.a.clone(), b: honest.b.clone(), c: honest.c.clone() };
    let (wc, sc) = ((rng.next() as usize) % (3 * qw), (rng.next() % 64) as usize);
    fc.c[wc] ^= 1 << sc;
    let mut fa = Toy { l: honest.l, nw: honest.nw, a: honest.a.clone(), b: honest.b.clone(), c: honest.c.clone() };
    let mut wa = 3 * qw + (rng.next() as usize) % qw;
    while fa.b[wa] == 0 { wa = 3 * qw + (wa + 1 - 3 * qw) % qw; }
    let sa = fa.b[wa].trailing_zeros() as usize;
    fa.a[wa] ^= 1 << sa;
    for (name, t, w, sb) in [("flip c (live quarter)", &fc, wc, sc), ("flip a (quarter 3, b = 1)", &fa, wa, sa)] {
        let (mut pre_nz, mut id_fail, mut kern_ok) = (0, 0, 0);
        for _ in 0..trials {
            let mut r = pins.clone();
            r.extend((0..t.l - 7).map(|_| rng.f()));
            let mut kc = Vec::new();
            let o = round_one(t, &r, &mut rng, &mut kc);
            if o.prefix_nz > 0 { pre_nz += 1; }
            if o.lhs != o.rhs { id_fail += 1; }
            if kc.is_empty() { kern_ok += 1; }
        }
        let pass = pre_nz == trials && id_fail == trials && kern_ok == trials;
        println!("  [{}] B {name} (word {w}, bit {sb}): prefix != 0 in {pre_nz}/{trials}, identity fails at P in {id_fail}/{trials}, S packing/kernel still == direct {kern_ok}/{trials}",
                 if pass { "ok" } else { "FAIL" });
        if !pass { fails.push(format!("B {name}")); }
    }
    println!("  parts A+B time {:.1} s", t0.elapsed().as_secs_f64());
    // ---- C: real layout, full size, production hook code (AG_STEP1_NO_C=1 skips it, for a local run without the x86 kernel)
    if std::env::var_os("AG_STEP1_NO_C").is_some() { println!("  part C skipped (AG_STEP1_NO_C)"); }
    else {
    let t1 = std::time::Instant::now();
    let mut rf = vec![Z0; 6];
    rf.extend(pins.iter().cloned());
    rf.extend((0..19).map(|_| rng.f()));
    let rz = &rf[13..32];
    let (lo, hi) = (eqtab(&rz[..9]), eqtab(&rz[9..]));
    let ng = 3usize << 17;
    let w: Vec<F> = (0..ng).map(|g| lo[g & 511] * hi[g >> 9]).collect();
    let d7inv = d7.inv();
    let nwt = ng * 128;
    let (mut a, mut b) = (vec![0u64; nwt], vec![0u64; nwt]);
    let slices = [(0usize, 1024usize), ((1 << 17) + 54321, 1024), (3 * (1 << 17) - 1024, 1024)];
    for &(g0, n) in &slices { for i in g0 * 128..(g0 + n) * 128 { a[i] = rng.next(); b[i] = rng.next(); } }
    let r: Vec<F> = rf[6..32].to_vec();
    let mut direct_all = vec![Z0; NS];
    let mut c_ok = 0;
    for &(g0, n) in &slices {
        let mut d = vec![Z0; NS];
        for x in g0 * 128..(g0 + n) * 128 {
            let e = eq_direct(x, &r);
            let p = naive_product(a[x], b[x]);
            for tt in 0..NS { if bit(&p[1..], tt) == 1 { d[tt] = ad(d[tt], e); } }
        }
        let k: Vec<F> = ag_kernel::ag_suffix(&a[g0 * 128..(g0 + n) * 128], &b[g0 * 128..(g0 + n) * 128], &w[g0..g0 + n]).into_iter().map(|v| v * d7inv).collect();
        let okk = k == d;
        if okk { c_ok += 1; } else { fails.push(format!("C slice {g0}")); }
        println!("  [{}] C slice groups [{g0}, {}) (quarter {}): ag_suffix(slice) / D7 == direct sum eq(x, r) suffix", if okk { "ok" } else { "FAIL" }, g0 + n, g0 >> 17);
        for i in 0..NS { direct_all[i] = ad(direct_all[i], d[i]); }
    }
    let tk = std::time::Instant::now();
    let full: Vec<F> = ag_kernel::ag_suffix(&a, &b, &w).into_iter().map(|v| v * d7inv).collect();
    let tkern = tk.elapsed().as_secs_f64();
    let okf = full == direct_all;
    if !okf { fails.push("C full".into()); }
    println!("  [{}] C full real layout (3 x 2^17 groups, hook weights lo[g&511]*hi[g>>9], zeros outside slices): ag_suffix / D7 == direct ({:.1} ms, unpinned threads; not a timing)",
             if okf { "ok" } else { "FAIL" }, tkern * 1e3);
    println!("  part C time {:.1} s", t1.elapsed().as_secs_f64());
    let _ = c_ok;
    }
    if fails.is_empty() { println!("RESULT ag_step1: PASS"); } else { for f in &fails { println!("  failure: {f}"); } println!("RESULT ag_step1: FAIL"); std::process::exit(1); }
}
