// qc_commit: standalone harness for the Design Q level-0 commitment (source of truth: DESIGN_Q/commit/; build.sh copies it to
// $SC/fa/crates/flock-prover/examples/qc_commit.rs).
//   OLD  = `commit_l0` of e2e/qe2e_main.rs, verbatim for rate 0.6 (first16 = 6); for rate 2/3 (first16 = 7) the same code with the
//          extra top layer and ranges of q_commit2.rs mode r23.
//   NEW  = qc_commit_l0.rs (fused pass).
//   REF  = full ambient transform (`forward_transform_interleaved`, optionally the scalar transform) then `merkle_tree_leafn`.
// Modes:
//   selftest                       kernels against the scalar definitions
//   check <first16> [scalar]       bit-exactness at full size: REF, OLD, NEW (every option set) on rows, every tree node, roots
//   time <runs> <first16> [opts]   OLD and NEW alternating in one process; per-run seconds, CPU/wall, faults; medians and minima
//   explore <runs> <first16> <opts> <opts> ...   several NEW option sets and OLD, round robin
// opts: comma separated, e.g. s10 (split layer), nofuse
// env: source env1t.sh (one thread)
#![allow(dead_code, unused_imports, unused_variables, unused_mut, clippy::all)]

#[path = "/Users/zitek/Documents/GitHub/bizook/evidence/FLOCK_COMPARE/DESIGN_Q/commit/qc_commit_l0.rs"]
mod qc_commit_l0;
use qc_commit_l0 as qc;

use flock_core::field::F128;
use flock_core::hash::HashKind;
use flock_core::merkle::{self, Hash};
use flock_core::ntt::AdditiveNttF128;
use std::time::Instant;

type F = F128;
const Z0: F = F128::ZERO;
const LANES: usize = 32;
const LOG_D: usize = 21;
const B0: usize = 3 << 18;
const KAPPA0: usize = 271;
const C0ROWS: usize = 6;
const K0: usize = B0 + KAPPA0 + C0ROWS;

unsafe extern "C" {
    fn clock_gettime(clk: i32, ts: *mut [i64; 2]) -> i32;
    fn getrusage(who: i32, ru: *mut [i64; 18]) -> i32;
    fn getloadavg(avg: *mut f64, n: i32) -> i32;
}
/// (minor faults, major faults, peak rss MiB)
fn faults() -> (i64, i64, f64) { let mut r = [0i64; 18]; unsafe { getrusage(0, &mut r); } (r[8], r[9], r[4] as f64 / 1048576.0) }
fn cpu_s() -> f64 { let mut t = [0i64; 2]; unsafe { clock_gettime(12, &mut t); } t[0] as f64 + t[1] as f64 * 1e-9 }
fn loadavg() -> f64 { let mut a = [0f64; 3]; unsafe { getloadavg(a.as_mut_ptr(), 3); } a[0] }
fn med(mut v: Vec<f64>) -> f64 { if v.is_empty() { return f64::NAN; } v.sort_by(f64::total_cmp); v[v.len() / 2] }
fn mn(v: &[f64]) -> f64 { v.iter().cloned().fold(f64::MAX, f64::min) }
fn mx(v: &[f64]) -> f64 { v.iter().cloned().fold(0.0, f64::max) }
fn bytes_of(v: &[F]) -> &[u8] { unsafe { std::slice::from_raw_parts(v.as_ptr() as *const u8, v.len() * 16) } }
fn bytes_mut(v: &mut [F]) -> &mut [u8] { unsafe { std::slice::from_raw_parts_mut(v.as_mut_ptr() as *mut u8, v.len() * 16) } }
fn hex(b: &[u8]) -> String { b.iter().map(|x| format!("{x:02x}")).collect() }

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 { self.0 = self.0.wrapping_add(0x9E3779B97F4A7C15); let mut z = self.0; z = (z ^ (z >> 30)).wrapping_mul(0xBF58476D1CE4E5B9); z = (z ^ (z >> 27)).wrapping_mul(0x94D049BB133111EB); z ^ (z >> 31) }
    fn fill(&mut self, b: &mut [u8]) { for c in b.chunks_mut(8) { let x = self.next().to_le_bytes(); c.copy_from_slice(&x[..c.len()]); } }
    fn vec(&mut self, n: usize) -> Vec<F> { let mut v = zeroed(n); self.fill(bytes_mut(&mut v)); v }
}
fn zeroed(n: usize) -> Vec<F> {
    use std::alloc::{Layout, alloc_zeroed, handle_alloc_error};
    let layout = Layout::array::<F>(n).unwrap();
    unsafe { let p = alloc_zeroed(layout) as *mut F; if p.is_null() { handle_alloc_error(layout) } Vec::from_raw_parts(p, n, n) }
}

// ---------------------------------------------------------------------------------------------------------------------------------
// OLD: commit_l0 of e2e/qe2e_main.rs (the statements are the same; `cx.ntt` -> `ntt`, the Oracle is not built). For first16 = 7
// the extra top layer, the deep range and the lower tree of q_commit2.rs mode r23.
// ---------------------------------------------------------------------------------------------------------------------------------
fn commit_old(ntt: &AdditiveNttF128, msg: &[F], mut data: Vec<F>, salts: &[u8], first16: usize) -> (Vec<F>, Vec<Vec<Hash>>, [f64; 3]) {
    let lanes = LANES;
    let n = 1usize << LOG_D;
    let (h, q3, q4) = (n / 2, n / 8, n / 16);
    assert_eq!(msg.len(), K0 * lanes);
    assert_eq!(data.len(), n * lanes);
    assert_eq!(salts.len(), (16 - first16) * (n / 16) * 16);
    let t = Instant::now();
    // upper half: layer 0 is a copy (coefficients beyond 2^20 are zero); rows above K0 are zero coefficients
    data[h * lanes..h * lanes + msg.len()].copy_from_slice(msg);
    data[h * lanes + msg.len()..].fill(Z0);
    // lower half: the coefficient array again, then the top layers on the blocks that lead to sixteenths 6, 7
    data[..msg.len()].copy_from_slice(msg);
    data[msg.len()..h * lanes].fill(Z0);
    ntt.forward_transform_interleaved_block_range(&mut data, lanes, 1, 2, 0, 1, 0);
    ntt.forward_transform_interleaved_block_range(&mut data, lanes, 2, 3, 1, 2, 0);
    if first16 == 7 { ntt.forward_transform_interleaved_block_range(&mut data, lanes, 3, 4, 3, 4, 0); }
    let fill = t.elapsed().as_secs_f64();
    let t = Instant::now();
    let split = 6usize;
    let mut deep = |data: &mut Vec<F>, start_layer: usize, b0: usize, b1: usize| {
        if start_layer < split { ntt.forward_transform_interleaved_block_range(data, lanes, start_layer, split, b0, b1, 0); }
        let s = split.max(start_layer);
        let sub = lanes << (LOG_D - s);
        let f = 1usize << (s - start_layer);
        for b in b0 * f..b1 * f { ntt.forward_transform_interleaved_deep_subtree_pairs(&mut data[b * sub..(b + 1) * sub], lanes, s, s, LOG_D, b); }
    };
    deep(&mut data, 1, 1, 2);
    if first16 == 6 { deep(&mut data, 3, 3, 4); } else { deep(&mut data, 4, 7, 8); }
    let nt = t.elapsed().as_secs_f64();
    let t = Instant::now();
    // two trees, in ascending ambient order: the lower sixteenths, then sixteenths 8-15
    let (ls, ll) = if first16 == 6 { (3 * q3, q3) } else { (7 * q4, q4) };
    let lo = merkle::merkle_tree_leafn(bytes_of(&data[ls * lanes..(ls + ll) * lanes]), ll, Some(&salts[..ll * 16]));
    let hi = merkle::merkle_tree_leafn(bytes_of(&data[h * lanes..]), h, Some(&salts[ll * 16..]));
    let mer = t.elapsed().as_secs_f64();
    (data, vec![lo, hi], [fill, nt, mer])
}

/// REF: full ambient transform of the zero-padded coefficient array, then `merkle_tree_leafn` on each range.
fn reference(ntt: &AdditiveNttF128, msg: &[F], salts: &[u8], first16: usize, scalar: bool) -> (Vec<F>, Vec<Vec<Hash>>) {
    let n = 1usize << LOG_D;
    let mut full = zeroed(n * LANES);
    full[..msg.len()].copy_from_slice(msg);
    if scalar { ntt.forward_transform_interleaved_scalar(&mut full, LANES); } else { ntt.forward_transform_interleaved(&mut full, LANES); }
    let mut trees = Vec::new();
    let mut off = 0usize;
    for (start, len) in qc::domain_trees(first16) {
        trees.push(merkle::merkle_tree_leafn(bytes_of(&full[start * LANES..(start + len) * LANES]), len, Some(&salts[off * 16..(off + len) * 16])));
        off += len;
    }
    (full, trees)
}

fn parse_opts(s: &str) -> qc::Opts {
    let mut o = qc::Opts::default();
    for p in s.split(',') {
        if p.is_empty() || p == "new" { continue; }
        if let Some(x) = p.strip_prefix('s') { o.split = x.parse().expect("s<layer>"); }
        else if p == "nofuse" { o.fuse = false; }
        else if p == "fuse" { o.fuse = true; }
        else { panic!("unknown option {p}"); }
    }
    o
}

fn inputs(first16: usize, seed: u64) -> (Vec<F>, Vec<u8>) {
    let mut r = Rng(seed);
    let msg = r.vec(K0 * LANES);
    let mut salts = vec![0u8; qc::domain_len(first16) * 16];
    r.fill(&mut salts);
    (msg, salts)
}

// ---------------------------------------------------------------------------------------------------------------------------------
fn selftest() -> bool {
    let mut r = Rng(7);
    let mut ok = true;
    // parents8 against hash_pair
    let n = 8 * 37;
    let mut ch = vec![0u8; n * 64];
    r.fill(&mut ch);
    let mut out = vec![0u8; n * 32];
    unsafe { qc::parents8(ch.as_ptr(), out.as_mut_ptr(), n / 8) };
    for i in 0..n {
        let l: Hash = ch[64 * i..64 * i + 32].try_into().unwrap();
        let rr: Hash = ch[64 * i + 32..64 * i + 64].try_into().unwrap();
        ok &= out[32 * i..32 * i + 32] == merkle::hash_pair(&l, &rr, HashKind::Blake3);
    }
    println!("parents8 == hash_pair on {n} random pairs: {ok}");
    // hash_sub + tree_top against merkle_tree_leafn and the scalar leaf
    for &(nl, cnt) in &[(256usize, 256usize), (1024, 128), (4096, 2048), (64, 32), (128, 16)] {
        let mut rows = vec![0u8; nl * 512];
        r.fill(&mut rows);
        let mut salts = vec![0u8; nl * 16];
        r.fill(&mut salts);
        let want = merkle::merkle_tree_leafn(&rows, nl, Some(&salts));
        let mut tree = qc::tree_alloc(nl);
        let local = cnt.trailing_zeros() as usize - 3;
        for s in (0..nl).step_by(cnt) {
            unsafe { qc::hash_sub(tree.as_mut_ptr(), nl, s, cnt, rows.as_ptr().add(s * 512), salts.as_ptr().add(s * 16), local) };
        }
        qc::tree_top(&mut tree, nl, local);
        let same = tree == want;
        let sa: [u8; 16] = salts[16 * 5..16 * 6].try_into().unwrap();
        let leaf = tree[5] == merkle::leafn_reference(&rows[5 * 512..6 * 512], Some(&sa));
        println!("tree over {nl} leaves built from sub-blocks of {cnt} == merkle_tree_leafn: {same}; leaf 5 == scalar reference: {leaf}");
        ok &= same && leaf;
    }
    ok
}

fn same_ranges(a: &[F], b: &[F], first16: usize) -> bool {
    qc::domain_trees(first16).iter().all(|&(s, l)| a[s * LANES..(s + l) * LANES] == b[s * LANES..(s + l) * LANES])
}
fn digest_ranges(a: &[F], first16: usize) -> String {
    let mut h = blake3::Hasher::new();
    for (s, l) in qc::domain_trees(first16) { h.update(bytes_of(&a[s * LANES..(s + l) * LANES])); }
    hex(&h.finalize().as_bytes()[..16])
}
fn poison(a: &mut [F]) { bytes_mut(a).fill(0xA5); }

fn check(first16: usize, scalar: bool, optsets: &[String]) -> bool {
    let ntt = AdditiveNttF128::standard(LOG_D);
    let (msg, salts) = inputs(first16, 0xC0FFEE ^ first16 as u64);
    let n = 1usize << LOG_D;
    let ranges = qc::domain_trees(first16);
    println!("check: first16 = {first16} (ranges {:?}), message {} rows x {LANES} lanes, salts {} bytes, reference = {} full ambient transform + merkle_tree_leafn", ranges, K0, salts.len(), if scalar { "SCALAR" } else { "tuned" });
    let t = Instant::now();
    let (full, rtrees) = reference(&ntt, &msg, &salts, first16, scalar);
    println!("reference done in {:.1} s; roots {} {}; digest of the domain rows {}", t.elapsed().as_secs_f64(), hex(rtrees[0].last().unwrap()), hex(rtrees[1].last().unwrap()), digest_ranges(&full, first16));
    // leaves of the reference trees against the scalar leaf definition (sample), parents against hash_pair (sample)
    let mut ok = true;
    let mut off = 0usize;
    let mut r = Rng(99);
    for (ti, &(start, len)) in ranges.iter().enumerate() {
        for _ in 0..200 {
            let i = (r.next() as usize) % len;
            let sa: [u8; 16] = salts[(off + i) * 16..(off + i + 1) * 16].try_into().unwrap();
            ok &= rtrees[ti][i] == merkle::leafn_reference(bytes_of(&full[(start + i) * LANES..(start + i + 1) * LANES]), Some(&sa));
            let j = (r.next() as usize) % (len - 1); // internal node j: children 2j, 2j+1 in flat numbering
            ok &= rtrees[ti][len + j] == merkle::hash_pair(&rtrees[ti][2 * j], &rtrees[ti][2 * j + 1], HashKind::Blake3);
        }
        off += len;
    }
    println!("reference trees: 200 sampled leaves per tree == scalar leaf (row || salt), 200 sampled parents per tree == hash_pair: {ok}");
    let mut data = zeroed(n * LANES);
    poison(&mut data);
    let (d, otrees, _) = commit_old(&ntt, &msg, data, &salts, first16);
    let rows_ok = same_ranges(&d, &full, first16);
    let trees_ok = otrees == rtrees;
    println!("OLD ({}): domain rows == reference: {rows_ok}; both trees (every node) == reference: {trees_ok}; roots {} {}; digest {}",
        if first16 == 6 { "commit_l0 of e2e/qe2e_main.rs" } else { "commit_l0 with the r23 logic of q_commit2.rs" }, hex(otrees[0].last().unwrap()), hex(otrees[1].last().unwrap()), digest_ranges(&d, first16));
    ok &= rows_ok && trees_ok;
    let old_digest = digest_ranges(&d, first16);
    let mut data = d;
    for os in optsets {
        let o = parse_opts(os);
        poison(&mut data);
        let l0 = qc::commit_fused(&ntt, &msg, data, &salts, first16, &o);
        let rows_ok = same_ranges(&l0.data, &full, first16);
        let trees_ok = l0.trees == rtrees;
        let old_ok = l0.trees == otrees && digest_ranges(&l0.data, first16) == old_digest;
        let roots_ok = l0.trees.iter().zip(&rtrees).all(|(a, b)| a.last() == b.last());
        println!("NEW [{os}] {:?}: domain rows == reference: {rows_ok}; both trees (every node, {} + {}) == reference: {trees_ok}; roots == reference: {roots_ok}; rows, trees and roots == OLD: {old_ok}",
            o, l0.trees[0].len(), l0.trees[1].len());
        ok &= rows_ok && trees_ok && old_ok && roots_ok && l0.ranges == ranges;
        data = l0.data;
    }
    ok
}

// ---------------------------------------------------------------------------------------------------------------------------------
struct Series { name: String, tot: Vec<f64>, ph: Vec<Vec<f64>>, dist: usize, all_tot: Vec<f64> }
impl Series {
    fn new(name: &str, nph: usize) -> Self { Series { name: name.into(), tot: vec![], ph: vec![vec![]; nph], dist: 0, all_tot: vec![] } }
}
/// one timed call; returns (wall, cpu/wall, minor faults, major faults, disturbed)
fn timed<R>(f: impl FnOnce() -> R) -> (R, f64, f64, i64, i64, bool) {
    let (c0, f0) = (cpu_s(), faults());
    let t = Instant::now();
    let r = f();
    let wall = t.elapsed().as_secs_f64();
    let (cpu, f1) = (cpu_s() - c0, faults());
    let ratio = cpu / wall;
    let (mi, ma) = (f1.0 - f0.0, f1.1 - f0.1);
    (r, wall, ratio, mi, ma, ratio < 0.97 || mi > 2000 || ma > 0)
}

fn time(runs: usize, first16: usize, optsets: &[String], with_old: bool) -> bool {
    let ntt = AdditiveNttF128::standard(LOG_D);
    let (msg, salts) = inputs(first16, 0xBEEF ^ first16 as u64);
    let n = 1usize << LOG_D;
    let mut data = zeroed(n * LANES);
    let warm = std::env::var("Q_WARM").ok().and_then(|x| x.parse().ok()).unwrap_or(2usize);
    println!("time: first16 = {first16}, threads {}, warm-up rounds {warm}, runs {runs}, load average at start {:.1}; a run is DISTURBED if cpu/wall < 0.97, more than 2000 minor faults or any major fault", rayon::current_num_threads(), loadavg());
    let mut ser: Vec<Series> = Vec::new();
    if with_old { ser.push(Series::new("OLD", 3)); }
    for os in optsets { ser.push(Series::new(&format!("NEW[{os}]"), 4)); }
    let opts: Vec<qc::Opts> = optsets.iter().map(|s| parse_opts(s)).collect();
    let mut roots: Option<Vec<Hash>> = None;
    let mut ok = true;
    for run in 0..warm + runs {
        for (si, s) in ser.iter_mut().enumerate() {
            let d = std::mem::take(&mut data);
            let la = loadavg();
            let is_old = with_old && si == 0;
            let ((d, trees, ph), wall, ratio, mi, ma, dist) = if is_old {
                timed(|| { let (d, t, p) = commit_old(&ntt, &msg, d, &salts, first16); (d, t, p.to_vec()) })
            } else {
                let o = opts[si - with_old as usize];
                timed(|| { let l = qc::commit_fused(&ntt, &msg, d, &salts, first16, &o); (l.data, l.trees, l.t.to_vec()) })
            };
            data = d;
            let rt: Vec<Hash> = trees.iter().map(|t| *t.last().unwrap()).collect();
            match &roots { None => roots = Some(rt), Some(r0) => ok &= *r0 == rt }
            drop(trees);
            if run >= warm {
                s.all_tot.push(wall);
                if dist { s.dist += 1; } else { s.tot.push(wall); for (i, x) in ph.iter().enumerate() { s.ph[i].push(*x); } }
                println!("run {:>2} {:<22} {wall:.4} s  cpu/wall {ratio:.3}  minor {mi}  major {ma}  load {la:.1}{}  phases {}", run + 1 - warm, s.name, if dist { "  DISTURBED" } else { "" }, ph.iter().map(|x| format!("{x:.4}")).collect::<Vec<_>>().join(" "));
            }
        }
    }
    println!("all runs gave the same two roots: {ok}; load average at end {:.1}; peak rss {:.0} MiB", loadavg(), faults().2);
    println!("SUMMARY (undisturbed runs only; phases OLD: fill+top | transform | leaves+trees; NEW: fill+top | transform | leaves+local subtrees | tree tops)");
    for s in &ser {
        println!("  {:<22} undisturbed {:>2} of {:>2}  median {:.4}  min {:.4}  max {:.4}  | phase medians {}  | all runs: median {:.4} min {:.4}", s.name, s.tot.len(), s.all_tot.len(), med(s.tot.clone()), mn(&s.tot), mx(&s.tot),
            s.ph.iter().map(|p| format!("{:.4}", med(p.clone()))).collect::<Vec<_>>().join(" "), med(s.all_tot.clone()), mn(&s.all_tot));
    }
    ok
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let mode = a.get(1).map(|s| s.as_str()).unwrap_or("selftest");
    let _ = flock_prover::init_perf_thread_pool();
    flock_prover::recycle_alloc::open_classes();
    let ok = match mode {
        "selftest" => selftest(),
        "check" => {
            let first16: usize = a[2].parse().unwrap();
            let scalar = a.get(3).map(|s| s == "scalar").unwrap_or(false);
            let sets: Vec<String> = a.iter().skip(if scalar { 4 } else { 3 }).cloned().collect();
            let sets = if sets.is_empty() { vec!["new".to_string()] } else { sets };
            check(first16, scalar, &sets)
        }
        "time" => {
            let sets: Vec<String> = a.iter().skip(4).cloned().collect();
            let sets = if sets.is_empty() { vec!["new".to_string()] } else { sets };
            time(a[2].parse().unwrap(), a[3].parse().unwrap(), &sets, true)
        }
        "explore" => time(a[2].parse().unwrap(), a[3].parse().unwrap(), &a.iter().skip(4).cloned().collect::<Vec<_>>(), true),
        _ => panic!("mode: selftest | check <first16> [scalar] [opts..] | time <runs> <first16> [opts] | explore <runs> <first16> <opts>.."),
    };
    println!("RESULT {mode}: {}", if ok { "PASS" } else { "FAIL" });
    if !ok { std::process::exit(1); }
}
