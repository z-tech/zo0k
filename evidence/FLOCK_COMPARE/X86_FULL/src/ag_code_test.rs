// AG Step 0 oracles for ag_code.rs (EXPERIMENTAL, ~/zx6-ag only). Example program; prints RESULT ag_code_test: PASS/FAIL.
// Usage: ag_code_test [path/to/paper_instance.json]   (default /work/zx6-ag/src/ag_cert/paper_instance.json)
// Oracles: (a) R vs paper_instance.json + identity rows + transcribed constants; (e) quartic roots vs the equation and
// the F2-kernel of L_x (independent linear algebra), AS solver and trace vs definitions; (b) 64 sampled points satisfy
// all four equations with d*eta != 0, and a reference sampler (linear-algebra roots, raw g_i) replays the transcript to
// the same point; (c) product rule C(u)C(v) == C*(B(Ru,Rv)) over F2 and F128 (plus a non-curve negative control);
// (d) psi vs a naive evaluator and phi = R^T psi vs the direct base evaluator (cross-multiplied); (f) timings.
#![allow(dead_code, clippy::all)]
#[path = "/work/zx6-ag/src/ag_code.rs"]
mod ag_code;
use ag_code::*;
use flock_core::field::F128;
use std::hint::black_box;
use std::time::Instant;

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E3779B97F4A7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58476D1CE4E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D049BB133111EB);
        z ^ (z >> 31)
    }
    fn f(&mut self) -> F128 { F128 { lo: self.next(), hi: self.next() } }
}

fn add(a: F128, b: F128) -> F128 { F128 { lo: a.lo ^ b.lo, hi: a.hi ^ b.hi } }
fn u(a: F128) -> u128 { ((a.hi as u128) << 64) | a.lo as u128 }
fn fu(v: u128) -> F128 { F128 { lo: v as u64, hi: (v >> 64) as u64 } }
fn pw(a: F128, mut e: u32) -> F128 {
    let (mut r, mut b) = (F128::ONE, a);
    while e > 0 { if e & 1 == 1 { r = r * b; } b = b * b; e >>= 1; }
    r
}
/// Naive GF(2)[x] polynomial evaluation by Horner over all bits.
fn hpoly(m: u64, x: F128) -> F128 {
    let mut acc = F128::ZERO;
    for k in (0..64).rev() { acc = acc * x; if (m >> k) & 1 == 1 { acc = add(acc, F128::ONE); } }
    acc
}
fn tr_def(a: F128) -> u64 {
    let (mut s, mut t) = (a, a);
    for _ in 0..127 { t = t * t; s = add(s, t); }
    assert!(s == F128::ZERO || s == F128::ONE, "trace not in F2");
    s.lo
}
/// All solutions y of the F2-linear system lin(y) = c, where lin(e_k) = cols[k]; returns (solutions, kernel dim).
fn lin_solve(cols: &[u128; 128], c: u128) -> (Vec<u128>, usize) {
    let mut basis: Vec<(u32, u128, u128)> = Vec::new(); // (pivot, vec, combo)
    let mut kern: Vec<u128> = Vec::new();
    for k in 0..128 {
        let (mut v, mut cb) = (cols[k], 1u128 << k);
        for &(p, bv, bc) in &basis { if (v >> p) & 1 == 1 { v ^= bv; cb ^= bc; } }
        if v == 0 { kern.push(cb); continue; }
        let p = 127 - v.leading_zeros();
        for e in basis.iter_mut() { if (e.1 >> p) & 1 == 1 { e.1 ^= v; e.2 ^= cb; } }
        basis.push((p, v, cb));
    }
    let (mut v, mut cb) = (c, 0u128);
    for &(p, bv, bc) in &basis { if (v >> p) & 1 == 1 { v ^= bv; cb ^= bc; } }
    if v != 0 { return (vec![], kern.len()); }
    let mut sols = vec![cb];
    for &kv in &kern { let ext: Vec<u128> = sols.iter().map(|s| s ^ kv).collect(); sols.extend(ext); }
    sols.sort();
    (sols, kern.len())
}
fn quartic_lin(x: F128) -> (Vec<u128>, usize) {
    let x1 = add(x, F128::ONE);
    let x3x = add(pw(x, 3), x);
    let mut cols = [0u128; 128];
    for k in 0..128 {
        let e = fu(1u128 << k);
        cols[k] = u(add(add(pw(e, 4), x1 * e * e), x3x * e));
    }
    lin_solve(&cols, u(add(pw(x, 7), pw(x, 3))))
}
fn as_lin(alpha: F128) -> Vec<u128> {
    let mut cols = [0u128; 128];
    for k in 0..128 { let e = fu(1u128 << k); cols[k] = u(add(e * e, e)); }
    lin_solve(&cols, u(alpha)).0
}
const ETA_EXPS: [u32; 12] = [49, 47, 45, 37, 35, 31, 23, 21, 9, 7, 5, 1]; // README / paper eq:eta
fn d_of(x: F128) -> F128 { add(x, F128::ONE) * add(add(pw(x, 10), pw(x, 4)), F128::ONE) }
fn eta_ref(x: F128) -> F128 { ETA_EXPS.iter().fold(F128::ZERO, |a, &e| add(a, pw(x, e))) }
/// g_i transcribed by hand from the comment block of check_F2_product_properties.sage (independent of the generator).
fn g_ref(i: usize, x: F128, y: F128) -> F128 {
    let p = |e: &[u32]| e.iter().fold(F128::ZERO, |a, &k| add(a, pw(x, k)));
    let h2 = p(&[10, 4, 0]);
    let ih2 = h2.inv();
    let (c, extra) = match i {
        0 => ([p(&[9, 6, 5, 4, 3, 2]), p(&[5, 4, 3, 2, 0]), p(&[4, 3, 2]), p(&[3, 0])], F128::ZERO),
        1 => ([p(&[8, 5, 4, 3, 2, 1]), p(&[6, 5, 2, 1]), p(&[3, 1]), F128::ZERO],
              p(&[4, 2, 1]) * p(&[11, 10, 5, 4, 1, 0]).inv() * pw(y, 3)),
        _ => ([p(&[6, 4, 3, 2]), p(&[5, 0]), p(&[3, 2, 1, 0]), p(&[3, 2])], F128::ZERO),
    };
    let mut s = F128::ZERO;
    for j in 0..4 { s = add(s, c[j] * pw(y, j as u32)); }
    add(s * ih2, extra)
}
/// g_i from the generated raw tables, separate inverses per term.
fn g_raw(i: usize, x: F128, y: F128) -> F128 {
    let mut s = F128::ZERO;
    for j in 0..4 { s = add(s, hpoly(AG_G_NUM_RAW[i][j], x) * hpoly(AG_G_DEN_RAW[i][j], x).inv() * pw(y, j as u32)); }
    s
}
fn monos(p: &Pt) -> [F128; 8] {
    [F128::ONE, p.z3, p.z2, p.z2 * p.z3, p.z1, p.z1 * p.z3, p.z1 * p.z2, p.z1 * p.z2 * p.z3]
}
/// Naive numerator evaluation of a [n][8][4] table (bitwise powers).
fn naive_num(tab: &[[u64; 4]; 8], p: &Pt, xp: &[F128]) -> F128 {
    let m = monos(p);
    let mut s = F128::ZERO;
    for a in 0..8 { for j in 0..4 {
        let w = tab[a][j];
        let mut v = F128::ZERO;
        for k in 0..64 { if (w >> k) & 1 == 1 { v = add(v, xp[k]); } }
        s = add(s, v * pw(p.y, j as u32) * m[a]);
    } }
    s
}
/// Reference sampler attempt: linear-algebra roots, raw/hand g_i, AS roots by elimination.
fn ref_attempt(x: F128, sel: F128) -> Option<Pt> {
    if (d_of(x) * eta_ref(x)).is_zero() { return None; }
    let (roots, _) = quartic_lin(x);
    let slot = (sel.lo & 3) as usize;
    if slot >= roots.len() { return None; }
    let y = fu(roots[slot]);
    let mut z = [F128::ZERO; 3];
    for i in 0..3 {
        let al = g_ref(i, x, y);
        let r = as_lin(al);
        if r.is_empty() { return None; }
        assert_eq!(r.len(), 2);
        z[i] = fu(r[((sel.lo >> (2 + i)) & 1) as usize]);
    }
    Some(Pt { x, y, z1: z[0], z2: z[1], z3: z[2] })
}
fn on_curve(p: &Pt) -> bool {
    let (x, y) = (p.x, p.y);
    let q = add(add(add(pw(y, 4), add(x, F128::ONE) * y * y), add(pw(x, 3), x) * y), add(pw(x, 7), pw(x, 3)));
    let zs = [p.z1, p.z2, p.z3];
    q.is_zero() && (0..3).all(|i| add(zs[i] * zs[i], zs[i]) == g_ref(i, x, y))
}
fn median(mut v: Vec<f64>) -> f64 { v.sort_by(|a, b| a.partial_cmp(b).unwrap()); v[v.len() / 2] }
/// Field-valued block convolution B on 222-vectors (row order: 64 values, 64 first, 64 second, 30 third jets).
fn block_conv(uu: &[F128; 222], vv: &[F128; 222]) -> [F128; 222] {
    let mut w = [F128::ZERO; 222];
    let idx = |o: usize, p: usize| 64 * o + p;
    for o in 0..4 {
        let np = if o == 3 { 30 } else { 64 };
        for p in 0..np {
            let mut s = F128::ZERO;
            for l in 0..=o { s = add(s, uu[idx(l, p)] * vv[idx(o - l, p)]); }
            w[idx(o, p)] = s;
        }
    }
    w
}
fn ext_field(m: &[F128; 64]) -> [F128; 222] {
    let mut o = [F128::ZERO; 222];
    for i in 0..222 { for j in 0..64 { if (AG_R[i] >> j) & 1 == 1 { o[i] = add(o[i], m[j]); } } }
    o
}

fn main() {
    let mut ok = true;
    let mut check = |name: &str, c: bool| { println!("  [{}] {}", if c { "ok" } else { "FAIL" }, name); ok &= c; };
    println!("ag_code_test: source commit {}", AG_SRC_COMMIT);
    for (f, h) in AG_SRC_SHA256.iter() { println!("  sha256 {} {}", h, f); }

    // (a) R and transcribed constants
    println!("(a) constants");
    let path = std::env::args().nth(1).unwrap_or("/work/zx6-ag/src/ag_cert/paper_instance.json".into());
    match std::fs::read_to_string(&path) {
        Ok(js) => {
            let start = js.find("\"R_rows_u64\"").expect("R_rows_u64");
            let end = start + js[start..].find(']').unwrap();
            let rows: Vec<u64> = js[start..end].split('"').filter(|s| s.starts_with("0x"))
                .map(|s| u64::from_str_radix(&s[2..], 16).unwrap()).collect();
            check(&format!("R == paper_instance.json R_rows_u64 ({} rows, {})", rows.len(), path), rows.len() == 222 && rows[..] == AG_R[..]);
            let es = js.find("\"eta_nonzero_powers\"").expect("eta");
            let ee = es + js[es..].find(']').unwrap();
            let eta_js: u64 = js[es + 21..ee].split(|c: char| !c.is_ascii_digit()).filter(|s| !s.is_empty())
                .fold(0, |a, s| a | 1u64 << s.parse::<u32>().unwrap());
            check("eta == paper_instance.json eta_nonzero_powers", eta_js == AG_ETA);
        }
        Err(e) => check(&format!("read {}: {}", path, e), false),
    }
    check("rows 0..63 identity", (0..64).all(|i| AG_R[i] == 1u64 << i));
    check("eta == README exponents", ETA_EXPS.iter().fold(0u64, |a, &e| a | 1 << e) == AG_ETA);
    check("d == (x+1)(x^10+x^4+1), h2", AG_D == 0xc33 && AG_H2 == 0x411);
    check("suffix rows of R even weight (R*1 = (1,0))", (64..222).all(|i| AG_R[i].count_ones() % 2 == 0));
    check("deg E[i][a][j] <= 49-2j", (0..222).all(|i| (0..8).all(|a| (0..4).all(|j| AG_E[i][a][j] >> (50 - 2 * j) == 0))));
    let mut rng = Rng(0xA6_5EED_0001);
    let mut g_ok = true;
    for _ in 0..64 {
        let (x, y) = (rng.f(), rng.f());
        let gd = d_of(x).inv();
        for i in 0..3 {
            let num = (0..4).fold(F128::ZERO, |a, j| add(a, hpoly(AG_G_NUM[i][j], x) * pw(y, j as u32)));
            g_ok &= g_ref(i, x, y) == g_raw(i, x, y) && g_ref(i, x, y) == num * gd;
        }
    }
    check("g_i: hand transcription == raw tables == common-denominator tables (64 random x,y)", g_ok);
    // ag_product vs the 222-bit field block convolution on F2 values
    let mut pr_ok = true;
    for _ in 0..200 {
        let (a, b) = (rng.next(), rng.next());
        let fa: [F128; 64] = std::array::from_fn(|j| if (a >> j) & 1 == 1 { F128::ONE } else { F128::ZERO });
        let fb: [F128; 64] = std::array::from_fn(|j| if (b >> j) & 1 == 1 { F128::ONE } else { F128::ZERO });
        let w = block_conv(&ext_field(&fa), &ext_field(&fb));
        let full = ag_full_product(a, b);
        for i in 0..222 { pr_ok &= w[i] == if (full[i / 64] >> (i % 64)) & 1 == 1 { F128::ONE } else { F128::ZERO }; }
        let ex = ag_extend(a);
        for i in 0..222 { pr_ok &= ((ex[i / 64] >> (i % 64)) & 1) == ((AG_R[i] & a).count_ones() & 1) as u64; }
    }
    check("ag_full_product == B(Ra,Rb) bitwise; prefix a&b (200 pairs)", pr_ok);

    // (e) trace, AS solver, quartic
    println!("(e) trace / Artin-Schreier / quartic");
    let mut t_ok = (0..128).all(|k| trace(fu(1u128 << k)) == tr_def(fu(1u128 << k)));
    let mut as_ok = true;
    for _ in 0..2000 {
        let al = rng.f();
        let t = tr_def(al);
        t_ok &= trace(al) == t;
        match as_solve(al) {
            None => as_ok &= t == 1,
            Some(z) => {
                let other = add(z, F128::ONE);
                as_ok &= t == 0 && add(z * z, z) == al && u(z) < u(other);
            }
        }
    }
    let mut lin_ok = true;
    for _ in 0..16 {
        let al = rng.f();
        let r = as_lin(al);
        lin_ok &= match as_solve(al) { None => r.is_empty(), Some(z) => r == vec![u(z), u(z) ^ 1] };
    }
    check("trace mask == sum of Frobenius powers (128 basis + 2000 random)", t_ok);
    check("as_solve: None iff Tr=1; root valid; lowest u128 (2000 random)", as_ok);
    check("as_solve == linear-algebra solution set (16 random)", lin_ok);
    let mut q_ok = true;
    let mut hist = [0usize; 5];
    let mut xs: Vec<F128> = vec![F128::ZERO, F128::ONE];
    for _ in 0..400 { xs.push(rng.f()); }
    for x in &xs {
        let r = quartic_roots(*x);
        let (lin, kdim) = quartic_lin(*x);
        let ru: Vec<u128> = r.iter().map(|v| u(*v)).collect();
        q_ok &= ru == lin; // same sorted root set
        q_ok &= lin.is_empty() || lin.len() == 1 << kdim;
        q_ok &= r.iter().all(|y| add(add(add(pw(*y, 4), add(*x, F128::ONE) * *y * *y), add(pw(*x, 3), *x) * *y), add(pw(*x, 7), pw(*x, 3))).is_zero());
        q_ok &= matches!(r.len(), 0 | 1 | 2 | 4);
        hist[r.len()] += 1;
    }
    check(&format!("quartic_roots == kernel/coset of L_x, count 0|1|2|4 == 2^dimker (402 x; histogram 0:{} 1:{} 2:{} 4:{})", hist[0], hist[1], hist[2], hist[4]), q_ok);

    // (b) sampler: curve equations, d*eta != 0, transcript replay against the reference sampler
    println!("(b) sampler");
    let mut pts: Vec<Pt> = Vec::new();
    let mut s_ok = true;
    let mut attempts_total = 0usize;
    let mut srng = Rng(0x5A3_01E5);
    for _ in 0..64 {
        let mut log: Vec<F128> = Vec::new();
        let p = sample_point(&mut || { let v = srng.f(); log.push(v); v });
        s_ok &= log.len() % 2 == 0;
        let na = log.len() / 2;
        attempts_total += na;
        for k in 0..na {
            let r = ref_attempt(log[2 * k], log[2 * k + 1]);
            if k + 1 < na { s_ok &= r.is_none(); } else { s_ok &= r == Some(p); }
            s_ok &= sample_attempt(log[2 * k], log[2 * k + 1]) == r;
        }
        s_ok &= on_curve(&p) && !(d_of(p.x) * eta_ref(p.x)).is_zero();
        pts.push(p);
    }
    check(&format!("64 points: quartic + 3 AS equations hold, d*eta != 0; replay == reference sampler (mean attempts {:.1})",
        attempts_total as f64 / 64.0), s_ok);

    // (c) product rule, (d) evaluators
    println!("(c) product rule / (d) evaluators");
    let mut c2_ok = true;
    let mut cf_ok = true;
    let mut ps_ok = true;
    let mut base_ok = true;
    for p in &pts {
        let ps = psi(p);
        let ph = phi(&ps);
        // naive psi
        let mut xp = vec![F128::ONE; 64];
        for k in 1..64 { xp[k] = xp[k - 1] * p.x; }
        let eta = eta_ref(p.x);
        let nums: Vec<F128> = (0..222).map(|i| naive_num(&AG_E[i], p, &xp)).collect();
        ps_ok &= (0..222).all(|i| ps[i] * eta == nums[i]);
        // phi via R^T on naive numerators, cross-multiplied with the direct base evaluator
        let bden = hpoly(AG_BASE_DEN, p.x);
        base_ok &= !bden.is_zero();
        for j in 0..64 {
            let mut rt = F128::ZERO;
            for i in 0..222 { if (AG_R[i] >> j) & 1 == 1 { rt = add(rt, nums[i]); } }
            let bn = naive_num(&AG_BASE_E[j], p, &xp);
            base_ok &= bn * eta == rt * bden;
            base_ok &= ph[j] * bden == bn;
        }
        // F2 messages
        for _ in 0..4 {
            let (a, b) = (rng.next(), rng.next());
            let ca = (0..64).filter(|j| (a >> j) & 1 == 1).fold(F128::ZERO, |s, j| add(s, ph[j]));
            let cb = (0..64).filter(|j| (b >> j) & 1 == 1).fold(F128::ZERO, |s, j| add(s, ph[j]));
            let w = ag_full_product(a, b);
            let cw = (0..222).filter(|i| (w[i / 64] >> (i % 64)) & 1 == 1).fold(F128::ZERO, |s, i| add(s, ps[i]));
            c2_ok &= ca * cb == cw;
        }
        // F128 messages
        let ua: [F128; 64] = std::array::from_fn(|_| rng.f());
        let vb: [F128; 64] = std::array::from_fn(|_| rng.f());
        let cu = (0..64).fold(F128::ZERO, |s, j| add(s, ua[j] * ph[j]));
        let cv = (0..64).fold(F128::ZERO, |s, j| add(s, vb[j] * ph[j]));
        let w = block_conv(&ext_field(&ua), &ext_field(&vb));
        let cw = (0..222).fold(F128::ZERO, |s, i| add(s, w[i] * ps[i]));
        cf_ok &= cu * cv == cw;
    }
    // negative control: a random non-curve "point" must break the product identity
    let bad = Pt { x: pts[0].x, y: rng.f(), z1: rng.f(), z2: rng.f(), z3: rng.f() };
    let (bps, bph) = { let s = psi(&bad); (s, phi(&s)) };
    let (a, b) = (rng.next(), rng.next());
    let ca = (0..64).filter(|j| (a >> j) & 1 == 1).fold(F128::ZERO, |s, j| add(s, bph[j]));
    let cb = (0..64).filter(|j| (b >> j) & 1 == 1).fold(F128::ZERO, |s, j| add(s, bph[j]));
    let w = ag_full_product(a, b);
    let cw = (0..222).filter(|i| (w[i / 64] >> (i % 64)) & 1 == 1).fold(F128::ZERO, |s, i| add(s, bps[i]));
    check("product rule C(u)C(v) == C*(B(Ru,Rv)), u,v in F2^64 (64 points x 4 pairs)", c2_ok);
    check("product rule, u,v in F128^64, field block convolution (64 points)", cf_ok);
    check("negative control: random non-curve point breaks the identity", ca * cb != cw);
    check("psi == naive evaluation E_i/eta (64 points x 222)", ps_ok);
    check("phi = R^T psi == direct base evaluator, cross-multiplied; base denominator != 0 (64 x 64)", base_ok);

    // (f) timing
    println!("(f) timing, median of 1000 (single thread)");
    let mut trng = Rng(0x7177_1000);
    let mut ts = Vec::new();
    let mut tp = Vec::new();
    let mut tf = Vec::new();
    let mut tt = Vec::new();
    let mut att = 0usize;
    let _ = sample_point(&mut || trng.f()); // init AS tables
    for _ in 0..1000 {
        let t0 = Instant::now();
        let p = black_box(sample_point(&mut || { att += 1; trng.f() }));
        let t1 = Instant::now();
        let s = black_box(psi(&p));
        let t2 = Instant::now();
        let f = black_box(phi(&s));
        let t3 = Instant::now();
        black_box(f);
        ts.push((t1 - t0).as_secs_f64() * 1e6);
        tp.push((t2 - t1).as_secs_f64() * 1e6);
        tf.push((t3 - t2).as_secs_f64() * 1e6);
        tt.push((t3 - t0).as_secs_f64() * 1e6);
    }
    println!("  sample_point {:.2} us (mean attempts {:.1}), psi {:.2} us, phi {:.2} us, total {:.2} us",
        median(ts), att as f64 / 2000.0, median(tp), median(tf), median(tt));

    println!("RESULT ag_code_test: {}", if ok { "PASS" } else { "FAIL" });
    if !ok { std::process::exit(1); }
}
