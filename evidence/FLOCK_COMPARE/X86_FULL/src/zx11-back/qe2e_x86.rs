// Design Q END TO END: one zero-knowledge prover and one verifier for 2^18 tight BLAKE3 compressions, assembled from the separately
// checked components. UNPROVED PROTOTYPE: packed Zook and Design Q have no proof; passing tests show completeness and that the
// listed corruptions are rejected, nothing more.
//
//   PROVER    compression inputs -> 4-in-3 witness (q4_triple.rs) -> level-0 message (body | 320 fresh pad rows | 6 carried rows with
//             the 163 coin cells) -> level-0 commitment (the logic of q_commit2.rs `commit`, mode r06, salted leaves, two trees)
//             -> front end on one transcript bound to the statement and both roots (qfe_front.rs: Zc, tail) with the REAL W2
//             commitment (QOpenProver::new) between eta and mu -> opening (qopen_prover.rs) -> proof bytes (qverify_proof wire format).
//   VERIFIER  statement + proof bytes only -> parse (implicit lengths, transcript replay for the query-dependent lengths) ->
//             verify_front (qfe_front.rs: derives sigma1 on the coins, sigma2 on the aux cells, mu, both points, both lam vectors)
//             -> qverify_factored::verify_factored (the real qverify verifier with the factored kernel).
//
// Build: this file is copied to $SC/fa/crates/flock-prover/examples/qe2e_main.rs (build.sh). It include!s qe2e_fe.rs (a mechanical
// copy of ../frontend/qfe_front.rs, see mk_fe.sh) and compiles copies of the opening crate's modules (pk/) against the scratch tree's
// flock-core. Modes:
//   test            full size: honest proof, verify (factored), dense-engine cross-check, tampering suite, other statements
//   false           full size: four false witnesses, each proved by the unchanged prover and given to the verifier
//   time <runs>     timing harness (single thread): inputs -> proof bytes, phases, CPU/wall, minor faults; each proof verified
// env: source env1t.sh; FLOCK_WIDE_M=30 Q_SKIP_L0_COMMIT=1
#![allow(dead_code, unused_imports, unused_variables, unused_mut, clippy::all)]

#[path = "/work/zx10-pruned/src/ag_code.rs"] #[allow(dead_code)] mod ag_code;
#[path = "/work/zx10-pruned/src/ag_kernel.rs"] #[allow(dead_code)] mod ag_kernel;
include!("/work/zx10-pruned/src/qe2e_fe_x86.rs");
include!("/work/zx10-pruned/src/zfront.rs");
#[path = "/work/zx10-pruned/src/zc.rs"] mod zc_mod; pub use zc_mod::zc;

// copies of the opening crate's modules (rust/zook-pk/src), compiled against the scratch tree's flock-core
#[path = "/work/zx10-pruned/src/pk/open_stat.rs"] #[allow(dead_code, unused_imports, unused_variables, unused_mut)] mod open_stat;
#[path = "/work/zx10-pruned/src/pk/open_sigma.rs"] #[allow(dead_code, unused_imports, unused_variables, unused_mut)] mod open_sigma;
#[path = "/work/zx10-pruned/src/pk/qopen_code.rs"] #[allow(dead_code, unused_imports, unused_variables, unused_mut)] mod qopen_code;
#[path = "/work/zx10-pruned/src/pk/qopen_fold.rs"] #[allow(dead_code, unused_imports, unused_variables, unused_mut)] mod qopen_fold;
#[path = "/work/zx10-pruned/src/pk/qopen_leaf.rs"] #[allow(dead_code, unused_imports, unused_variables, unused_mut)] mod qopen_leaf;
#[path = "/work/zx10-pruned/src/pk/qopen_merkle.rs"] #[allow(dead_code, unused_imports, unused_variables, unused_mut)] mod qopen_merkle;
#[path = "/work/zx10-pruned/src/pk/qopen_params.rs"] #[allow(dead_code, unused_imports, unused_variables, unused_mut)] mod qopen_params;
#[path = "/work/zx10-pruned/src/pk/qopen_prover.rs"] #[allow(dead_code, unused_imports, unused_variables, unused_mut)] mod qopen_prover;
#[path = "/work/zx10-pruned/src/pk/qopen_bridge.rs"] #[allow(dead_code, unused_imports, unused_variables, unused_mut)] mod qopen_bridge;
#[path = "/work/zx10-pruned/src/pk/qopen_front_adapter.rs"] #[allow(dead_code, unused_imports, unused_variables, unused_mut)] mod qopen_front_adapter;
#[path = "/work/zx10-pruned/src/pk/qverify_code.rs"] #[allow(dead_code, unused_imports, unused_variables, unused_mut)] mod qverify_code;
#[path = "/work/zx10-pruned/src/pk/qverify_params.rs"] #[allow(dead_code, unused_imports, unused_variables, unused_mut)] mod qverify_params;
#[path = "/work/zx10-pruned/src/pk/qverify_merkle.rs"] #[allow(dead_code, unused_imports, unused_variables, unused_mut)] mod qverify_merkle;
#[path = "/work/zx10-pruned/src/pk/qverify_transcript.rs"] #[allow(dead_code, unused_imports, unused_variables, unused_mut)] mod qverify_transcript;
#[path = "/work/zx10-pruned/src/pk/qverify_proof.rs"] #[allow(dead_code, unused_imports, unused_variables, unused_mut)] mod qverify_proof;
#[path = "/work/zx10-pruned/src/pk/qverify_fold.rs"] #[allow(dead_code, unused_imports, unused_variables, unused_mut)] mod qverify_fold;
#[path = "/work/zx10-pruned/src/pk/qverify_factored.rs"] #[allow(dead_code, unused_imports, unused_variables, unused_mut)] mod qverify_factored;

use flock_core::merkle::Hash;
use qopen_code::{Encoded, QRand};
use qopen_fold::{L0Kernel, claim_from_point};
use qopen_merkle::Oracle;
use qopen_params::OpenShape;
use qopen_prover::{L0Input, QOpenProver};
use qverify_params::Params;
use qverify_proof::{Opening as VOpening, Proof};

unsafe extern "C" { fn getloadavg(avg: *mut f64, n: i32) -> i32; }
fn loadavg() -> [f64; 3] { let mut a = [0f64; 3]; unsafe { getloadavg(a.as_mut_ptr(), 3); } a }

const LANES: usize = 32;
const B0: usize = 3 << 18;
const KAPPA0: usize = 320;
const FIRST16: usize = 7;
/// AG skip experiment (this copy only): round one uses the AG code instead of the univariate skip.
const AG: bool = true;
const C0ROWS: usize = if AG { 9 } else { 6 };
const K0: usize = B0 + KAPPA0 + C0ROWS;
const NCOIN: usize = if AG { 257 } else { 163 };
const LOG_D: usize = 21;
const DOMAIN_LABEL: &[u8] = b"zook-design-q-e2e-v0";

// ---------------------------------------------------------------------------------------------------------------------------------
// DIAGNOSTIC SWITCH ZK_OFF (zc.rs `zk_off`; X86_FULL/ZK_OFF.md). Mode 0 is the zero-knowledge protocol, unchanged. Modes 1..3 are
// NOT zero knowledge: they measure what hiding costs and are not candidates to ship.
// ---------------------------------------------------------------------------------------------------------------------------------
/// Revealed claims (ZK_OFF >= 2): no pad rows and no carried rows, so the level-0 message is the body alone.
fn kappa0() -> usize { if crate::zc::hidden() { KAPPA0 } else { 0 } }
fn c0rows() -> usize { if crate::zc::hidden() { C0ROWS } else { 0 } }
fn k0() -> usize { B0 + kappa0() + c0rows() }
/// Front cells on the wire with revealed claims: skip | zero-check rounds | a, b, c | lincheck rounds | vab | D_0..D_127.
fn front_plain_cells(p: &Par) -> usize { p.nmsg + 3 * p.l() + 3 + 2 * p.l2() + 1 + 128 }
fn env_list<T: std::str::FromStr + Copy, const N: usize>(name: &str, default: [T; N]) -> [T; N] {
    match std::env::var(name) {
        Ok(s) => { let v: Vec<T> = s.split(',').map(|x| x.trim().parse().ok().unwrap_or_else(|| panic!("{name}: bad entry {x}"))).collect(); assert_eq!(v.len(), N, "{name}: {N} entries"); std::array::from_fn(|i| v[i]) }
        Err(_) => default,
    }
}
/// The opening shape of the revealed variant. Mode 2: design_q's queries, grinding and domains. Mode 3: the retuned profile
/// (X86_FULL/ZK_OFF.md section 5), overridable by ZK_T (queries per level), ZK_POW (grinding bits), ZK_D (log2 domain of levels 1..3).
fn revealed_shape() -> OpenShape {
    let (t, pow, d) = if crate::zc::zk_off() == 3 { (env_list("ZK_T", RETUNED_T), env_list("ZK_POW", RETUNED_POW), env_list("ZK_D", RETUNED_D)) }
        else { ([320, 156, 114, 111], [19u32; 4], [17, 14, 11]) };
    OpenShape::revealed(t, pow, d)
}
const RETUNED_T: [usize; 4] = [320, 156, 114, 111];
const RETUNED_POW: [u32; 4] = [19; 4];
const RETUNED_D: [usize; 3] = [17, 14, 11];

// ---------------------------------------------------------------------------------------------------------------------------------
// Statement
// ---------------------------------------------------------------------------------------------------------------------------------
/// The circuit as the verifier uses it: the transposes of A_T, B_T (as a function) and the pinned slot.
struct Circuit<'a> { tr: Transpose<'a>, pin: usize, dummy_b: bool }

/// Digest of the full matrices A_T, B_T (3 * 2^14 square, F2) and the pin. `transpose_triple` is XOR-linear on the 128 bit positions
/// of its input cells, so 384 calls with unit vectors in the bit positions give every column of both transposed matrices.
fn circuit_digest(c: &Circuit) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(b"zook-design-q circuit v0: A_T^T and B_T^T by row batches of 128, then the pin");
    for b in 0..3 * KB / 128 {
        let mut v = vec![Z0; 3 * KB];
        for i in 0..128 { v[128 * b + i] = fx(1u128 << i); }
        let (a, bb) = (c.tr)(&v);
        h.update(bytes_of(&a)); h.update(bytes_of(&bb));
    }
    h.update(&(c.pin as u64).to_le_bytes());
    if c.dummy_b {
        // The original matrix digest covers only the three live output blocks.
        // Bind the additional fourth-quarter B rows explicitly, including their pinned source.
        h.update(b"zook canonical dummy quarter v1: A=Z=0; B[j,i]=mask[j]*z_pin[i]");
        for word in 0..q4::W { h.update(&q4::dummy_b_mask_word(word).to_le_bytes()); }
    }
    *h.finalize().as_bytes()
}

/// Everything that is public. Bound into the transcript before the level-0 roots (INTERFACES 4 row 0).
#[derive(Clone, Debug, PartialEq)]
struct Stmt { circuit_id: [u8; 32], log_triples: u32, n_compressions: u64, pin: u32, profile_id: [u8; 32] }
impl Stmt {
    fn bytes(&self) -> Vec<u8> {
        let mut o = Vec::new();
        o.extend_from_slice(&self.circuit_id); o.extend_from_slice(&self.log_triples.to_le_bytes()); o.extend_from_slice(&self.n_compressions.to_le_bytes());
        o.extend_from_slice(&self.pin.to_le_bytes()); o.extend_from_slice(&self.profile_id);
        o
    }
}
/// Digest of the protocol parameters: front-end shape, skip domain, pinned constants, the opening profile.
fn profile_digest(p: &Par, dom: &Dom, pp: &Params) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(format!("PROTOCOL_Q v0.3 / INTERFACES 0.4; KS={} CB={} NB={} LB={}; coins={NCOIN}; K0={K0}; AG={AG}; ", p.ks, p.cb, p.nb, p.lb).as_bytes());
    if AG { h.update(b"AG code: ePrint 2026/2494 App. A, certificate commit 84f045a0; sampler rule ag_code.rs; C prefix embedding; additive 158-coin mask"); }
    if crate::zc::SALT_IV { h.update(format!("HASH_GEOM merkle: {} | node bytes {} | leaf = T28(keyed chunk CV(row) under key K xor (salt||0^16)), parent = T28(keyed parent CV(l||0^4||r||0^4)), FS absorbs root28||0^4", crate::zc::NODE_CONTEXT, crate::zc::NODE_BYTES).as_bytes()); }
    else { h.update(format!("HASH_GEOM merkle: {} | node bytes {} | leaf = T28(keyed chunk CV(row||salt)), parent = T28(keyed parent CV(l||0^4||r||0^4)), FS absorbs root28||0^4", crate::zc::NODE_CONTEXT, crate::zc::NODE_BYTES).as_bytes()); }
    h.update(bytes_of(&p.pins)); h.update(bytes_of(&dom.s)); h.update(bytes_of(&dom.lam));
    // ZK_OFF != 0: another protocol, another profile id (mode 0 hashes exactly what the baseline build hashes)
    match crate::zc::zk_off() {
        0 => {}
        1 => { h.update(b"ZK_OFF=1 DIAGNOSTIC, NOT ZERO KNOWLEDGE: unsalted leaves, leaf = T28(keyed chunk CV(row)); everything else as above"); }
        m => { h.update(format!("ZK_OFF={m} DIAGNOSTIC, NOT ZERO KNOWLEDGE: unsalted leaves; revealed claims (a, b, c after the zero-check, vab after the lincheck, D_0..D_127 after eta, then mu); no coins, masks, pads, carried rows, W2; plain terminal").as_bytes()); }
    }
    h.update(format!("{:?}|{:?}|{:?}|{}", pp.levels, pp.w2, pp.pow_bits, pp.front_cells).as_bytes());
    *h.finalize().as_bytes()
}
fn transcript(st: &Stmt) -> FsChallenger {
    let mut ch = FsChallenger::with_hash(DOMAIN_LABEL, HashKind::Blake3);
    ch.observe_label(b"statement");
    ch.observe_bytes(&st.bytes());
    ch
}

// ---------------------------------------------------------------------------------------------------------------------------------
// Shared context (public, statement-independent precomputation)
// ---------------------------------------------------------------------------------------------------------------------------------
struct Ctx { p: Par, dom: Dom, lc: LinkConst, shape: OpenShape, params: Params, ntt: flock_core::ntt::AdditiveNttF128 }
impl Ctx {
    fn new() -> Self {
        let (p, dom) = real_par();
        let hidden = crate::zc::hidden();
        let shape = if hidden { OpenShape::design_q() } else { revealed_shape() };
        shape.validate().unwrap();
        let params = qopen_bridge::shape_to_params(&shape, if hidden { NCOIN } else { front_plain_cells(&p) });
        params.validate().unwrap();
        assert_eq!(p.ncoins(), NCOIN);
        assert_eq!(shape.levels[0].k(), k0());
        if hidden { assert_eq!(format!("{:?}", params.levels), format!("{:?}", Params::design_q().levels)); }
        Ctx { p, dom, lc: LinkConst::new(), shape, params, ntt: flock_core::ntt::AdditiveNttF128::standard(LOG_D) }
    }
}

// ---------------------------------------------------------------------------------------------------------------------------------
// Level-0 commitment: the logic of q_commit2.rs `commit` (32 lanes, mode r06), keeping the trees and the salts for the opening
// ---------------------------------------------------------------------------------------------------------------------------------
struct Work { tail: Vec<F>, data: Vec<F>, zs: Vec<F>, az: Vec<F>, bz: Vec<F>, dummy_uniform: bool }
impl Work { fn new() -> Self { Work { dummy_uniform: false, tail: qopen_code::zeroed_f128((KAPPA0 + C0ROWS) * LANES), data: qopen_code::zeroed_f128((1usize << LOG_D) * LANES),
    // stacked zero-check buffers: sub-instances 0, 1, 2 in the first three quarters; the fourth quarter is zero and never written
    zs: qopen_code::zeroed_f128(1 << 25), az: qopen_code::zeroed_f128(1 << 25), bz: qopen_code::zeroed_f128(1 << 25) } } }

/// `data`: ambient buffer of 2^21 rows (reused between proofs; every row that is read is written here first).
/// Returns the oracle (domain positions: sixteenth 7 then 8-15) and (fill, ntt, merkle) seconds.
/// Slot bits of pass 1 (ZC_P1_SB, default 6: groups of 64 blocks per quarter, layers 1..=8 in pass 1).
fn p1_sb() -> usize {
    static SB: std::sync::LazyLock<usize> = std::sync::LazyLock::new(|| std::env::var("ZC_P1_SB").ok().and_then(|s| s.parse().ok()).unwrap_or(6));
    *SB
}
/// Skip the uniform fourth quarter in the big zero-check passes (ZC_LIVE3=0: process it like the others).
fn live3_enabled() -> bool {
    static ON: std::sync::LazyLock<bool> = std::sync::LazyLock::new(|| std::env::var("ZC_LIVE3").map(|v| v != "0").unwrap_or(true));
    *ON
}
fn p1_fused() -> bool {
    static ON: std::sync::LazyLock<bool> = std::sync::LazyLock::new(|| std::env::var("ZC_P1_FUSED").map(|v| v != "0").unwrap_or(true));
    *ON
}
/// T9c: build L0 lower subtrees in the transform's leaf callbacks (ZC_SUBTREE=0: level by level after the transform).
fn subtree_enabled() -> bool {
    static ON: std::sync::LazyLock<bool> = std::sync::LazyLock::new(|| std::env::var("ZC_SUBTREE").map(|v| v != "0").unwrap_or(true));
    *ON
}
fn commit_two_pass() -> bool {
    static ON: std::sync::LazyLock<bool> = std::sync::LazyLock::new(|| std::env::var("ZC_COMMIT").map(|v| v != "old").unwrap_or(true));
    *ON
}
/// Two-pass level-0 commitment (see zc.rs). `p1_done`: pass 1 already ran (fused into the witness generator); otherwise it runs
/// here from the stacked witness. Same codeword, salts and trees as `commit_l0_old`.
fn commit_l0(cx: &Ctx, msg: crate::zc::Src, mut data: Vec<F>, salts: Vec<u8>, p1_done: bool) -> (Oracle, [f64; 3]) {
    if !commit_two_pass() && crate::zc::zk_off() != 3 { assert!(!p1_done); return commit_l0_old(cx, msg, data, salts); }
    let lanes = LANES;
    let n = 1usize << LOG_D;
    let (lo_start, lo_rows) = cx.shape.levels[0].domain.trees[0];
    let h = n / 2;
    assert_eq!(msg.a.len(), B0 * lanes);
    assert_eq!(msg.a.len() + msg.b.len(), k0() * lanes);
    assert_eq!(data.len(), n * lanes);
    // ZK_OFF >= 1: unsalted leaves (no salt bytes at all)
    assert_eq!(salts.len(), if crate::zc::salted() { (16 - FIRST16) * (n / 16) * 16 } else { 0 });
    assert_eq!(FIRST16, 7);
    let ntt = &cx.ntt;
    let p1 = crate::zc::P1::new(ntt, p1_sb(), lanes, LOG_D);
    let t = Instant::now();
    if !p1_done { crate::zc::p1_from_memory(ntt, &p1, msg.a, msg.b, &mut data); }
    let fill = t.elapsed().as_secs_f64();
    let t = Instant::now();
    let mut lo = crate::zc::tree_buf(lo_rows);
    let mut hi = crate::zc::tree_buf(h);
    // T9c: lower subtrees (levels 1..=12) built inside the transform's leaf callbacks while the leaf hashes are hot
    let hot = subtree_enabled() && !matches!(crate::zc::p2_mode(), 1 | 3 | 5);
    let (hot_lo, hot_hi) = if hot { (Some(crate::zc::HotTree::new(&mut lo, lo_rows)), Some(crate::zc::HotTree::new(&mut hi, h))) } else { (None, None) };
    {
        let (hot_lo, hot_hi) = (&hot_lo, &hot_hi);
        let row = lanes * 16;
        let (lop, hip) = (crate::zc::SendPtr(lo.as_mut_ptr()), crate::zc::SendPtr(hi.as_mut_ptr()));
        let (lop, hip) = (&lop, &hip);
        let (s_lo, s_hi) = if salts.is_empty() { (&salts[..], &salts[..]) } else { (&salts[..lo_rows * 16], &salts[lo_rows * 16..]) };
        // T11 timing stub (ZC_P2_MODE=1, 3, 5: no hashing; the trees are then garbage and the proof is invalid)
        let hash_on = !matches!(crate::zc::p2_mode(), 1 | 3 | 5);
        let post_hi = |off: usize, blk: &[F]| {
            if !hash_on { return; }
            let (r0, nr) = (off / lanes, blk.len() / lanes);
            // SAFETY: the blocks are disjoint row ranges of the upper half; leaves [r0, r0 + nr) of the tree belong to this block
            let out = unsafe { std::slice::from_raw_parts_mut(hip.0.add(r0), nr) };
            let t0 = crate::zc::prof::t0();
            crate::zc::leaves_serial(bytes_of(blk), row, crate::zc::salt_rows(s_hi, r0, nr), out);
            crate::zc::prof::add(3, t0);
            let t0 = crate::zc::prof::t0();
            if let Some(t) = hot_hi { t.leaves_done(r0, nr); }
            crate::zc::prof::add(4, t0);
        };
        let post_lo = |off: usize, blk: &[F]| {
            if !hash_on { return; }
            let (r0, nr) = (off / lanes, blk.len() / lanes);
            let out = unsafe { std::slice::from_raw_parts_mut(lop.0.add(r0), nr) };
            let t0 = crate::zc::prof::t0();
            crate::zc::leaves_serial(bytes_of(blk), row, crate::zc::salt_rows(s_lo, r0, nr), out);
            crate::zc::prof::add(3, t0);
            let t0 = crate::zc::prof::t0();
            if let Some(t) = hot_lo { t.leaves_done(r0, nr); }
            crate::zc::prof::add(4, t0);
        };
        static PAR: std::sync::LazyLock<usize> = std::sync::LazyLock::new(|| std::env::var("ZC_P2_PAR").ok().and_then(|s| s.parse().ok()).unwrap_or(131072));
        let par = *PAR / 16;
        let l0 = p1.next_layer();
        let (below, upper) = data.split_at_mut(h * lanes);
        let low7 = &mut below[lo_start * lanes..h * lanes];
        if crate::zc::prof::on() { let _ = crate::zc::prof::take_all(); }
        crate::zc::perfctl::window("p2", true);
        let (tp, c0) = (Instant::now(), crate::zc::prof::tsc());
        // T11: sibling-paired schedule (zc::p2_split) when enabled and applicable; otherwise the rayon schedule
        let regions = [
            crate::zc::P2Region { ptr: crate::zc::SendPtr(upper.as_mut_ptr()), cells: upper.len(), abs_first: 1usize << (l0 - 1), post: &post_hi },
            crate::zc::P2Region { ptr: crate::zc::SendPtr(low7.as_mut_ptr()), cells: low7.len(), abs_first: lo_start >> (LOG_D - l0), post: &post_lo },
        ];
        let paired = if crate::zc::p2_split_enabled() { crate::zc::p2_split(ntt, &regions, lanes, LOG_D, l0) } else { crate::zc::p2_sched_set(2); false };
        if !paired {
            rayon::join(
                || crate::zc::p2(ntt, upper, lanes, LOG_D, l0, 1usize << (l0 - 1), par, &post_hi),
                || crate::zc::p2(ntt, low7, lanes, LOG_D, l0, lo_start >> (LOG_D - l0), par, &post_lo));
        }
        let (wall, ticks) = (tp.elapsed().as_secs_f64() * 1e3, crate::zc::prof::tsc().wrapping_sub(c0));
        crate::zc::perfctl::window("p2", false);
        if crate::zc::prof::on() {
            // one line per proof: thread-milliseconds per sub-step (sum over the 16 pinned workers), then per-worker busy time
            let acc = crate::zc::prof::take_all();
            let ms = |x: u64| x as f64 * wall / ticks as f64;
            let mut line = format!("P2PROF wall {wall:.3} ms threads {}", acc.len());
            for c in 0..6 { line += &format!(" {} {:.2}", crate::zc::prof::NAMES[c], acc.iter().map(|a| ms(a[c])).sum::<f64>()); }
            line += &format!(" salt16 {:.2}", acc.iter().map(|a| ms(a[6])).sum::<f64>());
            line += &format!(" busy {:.2} |", acc.iter().map(|a| a[..5].iter().map(|&x| ms(x)).sum::<f64>()).sum::<f64>());
            for a in &acc { line += &format!(" {:.1}", a[..5].iter().map(|&x| ms(x)).sum::<f64>()); }
            line += " | step1/thread";
            for a in &acc { line += &format!(" {:.1}", ms(a[0])); }
            line += " | hash/thread";
            for a in &acc { line += &format!(" {:.1}", ms(a[3] + a[4])); }
            println!("{line}");
        }
    }
    let nt = t.elapsed().as_secs_f64();
    crate::zc::um("commit pass 2: transform + leaves + hot subtrees (join of 2 regions)");
    let t = Instant::now();
    match (hot_lo, hot_hi) {
        (Some(a), Some(b)) => {
            a.finish(&mut lo);
            b.finish(&mut hi);
            // once per process: the hot-subtree trees equal the level-by-level construction from the same leaves
            static CHECKED: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
            if !CHECKED.swap(true, std::sync::atomic::Ordering::Relaxed) {
                for (t, n) in [(&lo, lo_rows), (&hi, h)] {
                    let mut r = crate::zc::tree_buf(n);
                    r[..n].copy_from_slice(&t[..n]);
                    crate::zc::tree_fill_parents(&mut r, n);
                    assert!(r[..] == t[..], "T9c hot-subtree tree differs from the level-by-level tree");
                }
                println!("T9c self-check: hot-subtree L0 trees equal the level-by-level trees (2^17 and 2^20 leaves)");
            }
        }
        _ if matches!(crate::zc::p2_mode(), 1 | 3 | 5) => {} // T11 timing stub without hashing: the trees stay unspecified
        _ => {
            crate::zc::tree_fill_parents(&mut lo, lo_rows);
            crate::zc::tree_fill_parents(&mut hi, h);
        }
    }
    let mer = t.elapsed().as_secs_f64();
    let domain = cx.shape.levels[0].domain.clone();
    assert_eq!(domain.trees, vec![(lo_start, lo_rows), (h, h)]);
    (Oracle { lanes, domain, enc: Encoded { data, lanes }, salts, trees: vec![lo, hi] }, [fill, nt, mer])
}

fn commit_l0_old(cx: &Ctx, msg: crate::zc::Src, mut data: Vec<F>, salts: Vec<u8>) -> (Oracle, [f64; 3]) {
    let lanes = LANES;
    let n = 1usize << LOG_D;
    let (h, q3, lo_rows) = (n / 2, n / 8, n / 16);
    assert_eq!(msg.a.len() + msg.b.len(), k0() * lanes);
    assert_eq!(data.len(), n * lanes);
    assert_eq!(salts.len(), if crate::zc::salted() { (16 - FIRST16) * (n / 16) * 16 } else { 0 });
    let ntt = &cx.ntt;
    let t = Instant::now();
    // lower half: only layer-3 block 3 (sixteenths 6-7) is ever read; compute it straight from the coefficients (layers 1, 2 fused)
    crate::zc::l0_lower_block3(ntt, &mut data, msg, lanes, LOG_D);
    let fill = t.elapsed().as_secs_f64();
    let t = Instant::now();
    // upper half: layer 0 is a copy (coefficients beyond 2^20 are zero; rows above K0 are zero); load fused into the first pass
    // two trees, in ascending ambient order (INTERFACES section 0 row 4): sixteenth 7 (2^17 leaves), sixteenths 8-15 (2^20 leaves).
    // x86 port: the leaves of every cache-resident block are hashed right after its last transform layer (still in cache).
    let mut lo = crate::zc::tree_buf(lo_rows);
    let mut hi = crate::zc::tree_buf(h);
    {
        let row = lanes * 16;
        let (lop, hip) = (crate::zc::SendPtr(lo.as_mut_ptr()), crate::zc::SendPtr(hi.as_mut_ptr()));
        let (lop, hip) = (&lop, &hip);
        let (s_lo, s_hi) = if salts.is_empty() { (&salts[..], &salts[..]) } else { (&salts[..lo_rows * 16], &salts[lo_rows * 16..]) };
        let post_hi = |off: usize, blk: &[F]| {
            let (r0, nr) = (off / lanes, blk.len() / lanes);
            // SAFETY: the blocks are disjoint row ranges of the upper half; leaves [r0, r0 + nr) of the tree belong to this block
            let out = unsafe { std::slice::from_raw_parts_mut(hip.0.add(r0), nr) };
            crate::zc::leaves_serial(bytes_of(blk), row, crate::zc::salt_rows(s_hi, r0, nr), out);
        };
        let post_lo = |off: usize, blk: &[F]| {
            let (r0, nr) = (off / lanes, blk.len() / lanes);
            let out = unsafe { std::slice::from_raw_parts_mut(lop.0.add(r0), nr) };
            crate::zc::leaves_serial(bytes_of(blk), row, crate::zc::salt_rows(s_lo, r0, nr), out);
        };
        crate::zc::ntt_fused_post(ntt, &mut data[h * lanes..], lanes, LOG_D, 1, LOG_D, 1, Some(msg), Some(&post_hi));
        // Only the high child (sixteenth 7) of layer-3 block 3 is committed.
        // Compute layer 3 before descending from absolute layer-4 block 7.
        {
            use rayon::prelude::*;
            let block = &mut data[3 * q3 * lanes..4 * q3 * lanes];
            let (low, high) = block.split_at_mut(lo_rows * lanes);
            let tw = ntt.twiddle(3, 3);
            low.par_chunks_mut(16384).zip(high.par_chunks_mut(16384)).for_each(|(a, b)| {
                flock_core::ntt::AdditiveNttF128::zook_butterfly(a, b, tw);
            });
        }
        crate::zc::ntt_fused_post(ntt, &mut data[7 * lo_rows * lanes..8 * lo_rows * lanes], lanes, LOG_D, 4, LOG_D, 7, None, Some(&post_lo));
    }
    let nt = t.elapsed().as_secs_f64();
    let t = Instant::now();
    crate::zc::tree_fill_parents(&mut lo, lo_rows);
    crate::zc::tree_fill_parents(&mut hi, h);
    let mer = t.elapsed().as_secs_f64();
    let domain = cx.shape.levels[0].domain.clone();
    assert_eq!(domain.trees, vec![(7 * lo_rows, lo_rows), (h, h)]);
    (Oracle { lanes, domain, enc: Encoded { data, lanes }, salts, trees: vec![lo, hi] }, [fill, nt, mer])
}

// ---------------------------------------------------------------------------------------------------------------------------------
// Front end at full size with the W2 commitment and the circuit supplied by the caller (front_real of qfe_front.rs has a hash
// stand-in for W2 hard-wired; everything else below is that function)
// ---------------------------------------------------------------------------------------------------------------------------------
fn front_real2<Ch: Challenger>(p: &Par, dom: &Dom, lc: &LinkConst, co: &Coins, pools: &[rayon::ThreadPool], wit: [q4::Sub; 3], ch: &mut Ch, circ: &Circuit, commit_w2: &mut dyn FnMut(&[F]) -> [u8; 32]) -> RealOut {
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
                let ab_inner = crate::zc::precompute_ab(bytes_of(&a), bytes_of(&b), M, zerocheck::K_SKIP, padding);
                let t_ab = t0.elapsed().as_secs_f64();
                let mut lch = LockCh { id: i, hub };
                let (proof, claim, cap) = crate::zc::prove_zc(bytes_of(&a), bytes_of(&b), bytes_of(&z), &stripe, M, padding, ab_inner, &mut lch);
                flock_core::scratch::give_f128(a);
                flock_core::scratch::give_f128(b);
                let t0 = Instant::now();
                let eq = flock_core::lincheck::build_eq_table(&claim.mlv_challenges[8..]);
                let zvec = crate::zc::fold_z(&stripe, M, 14, q4::USEFUL, &eq);
                let t_zf = t0.elapsed().as_secs_f64();
                crate::zc::give_u8(stripe);
                flock_core::scratch::give_f128(z);
                hub.finish(i);
                SubOut { proof, claim, cap, zvec, z: None, t_ab, t_zf }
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
    let out = tail(p, dom, lc, co, drv, &zvec, banks, 6, circ.tr, circ.pin, commit_w2);
    let t_tail = t0.elapsed().as_secs_f64();
    let (t_ab, t_zf) = (subs.iter().map(|s| s.t_ab).sum(), subs.iter().map(|s| s.t_zf).sum());
    RealOut { out, subs, mism, t_total: t_all.elapsed().as_secs_f64(), t_ab, t_zf, t_lock, t_tail }
}

// ---------------------------------------------------------------------------------------------------------------------------------
// PROVER
// ---------------------------------------------------------------------------------------------------------------------------------
#[derive(Clone, Copy, PartialEq, Debug)]
enum Bad2 { None, ZInput, ZCarry, A, ZeroTriple }
fn corrupt2(w: &mut [q4::Sub; 3], bad: Bad2) {
    match bad {
        Bad2::None => {}
        Bad2::ZInput => {
            // one bit of z flipped at an INPUT slot (a chaining-value bit), in the packed witness and the stripe; a, b as generated
            let (blk, sub, s) = (12345usize, 1usize, 100usize);
            u64s_mut(&mut w[sub].z)[blk * q4::W + s / 64] ^= 1 << (s % 64);
            w[sub].stripe[(blk / 8) * KB + s] ^= 1 << (blk % 8);
            println!("corruption: flipped z at sub-instance {sub}, block {blk}, slot {s} (input slot)");
        }
        Bad2::ZCarry => corrupt(w, Bad::Z), // slot 5000: a carry slot
        Bad2::A => corrupt(w, Bad::A),
        Bad2::ZeroTriple => corrupt(w, Bad::Zero),
    }
}
#[derive(Clone, Default)]
struct Times { wit: f64, rand: f64, msg: f64, commit: f64, c_fill: f64, c_ntt: f64, c_mer: f64, front: f64, f_ab: f64, f_zc: f64, f_zf: f64, f_tail: f64, f_link: f64, w2: f64, open: f64, o_kernel: f64, ser: f64, total: f64, open_detail: Vec<(String, f64)> }
struct Proved { bytes: Vec<u8>, tm: Times, selfchecks: [bool; 6], mism: usize }

/// From 2^18 compression inputs to proof bytes. `seed`: the prover's randomness (32 bytes; fresh from the OS unless a test fixes it).
/// `selfcheck`: the opening prover replays the verifier's claim chain and panics on a mismatch (off when timing and for false witnesses).
fn prove(cx: &Ctx, st: &Stmt, circ: &Circuit, pools: &[rayon::ThreadPool], ws: &mut Work, bl: &[Compression], seed: [u8; 32], bad: Bad2, selfcheck: bool) -> Proved {
    prove_source(cx, st, circ, pools, ws, flock_prover::seed_pipe::BlockSource::Slice(bl), seed, bad, selfcheck)
}

// ---- T12 (utilization): the whole prover on one pool worker, with the pool kept awake across its serial steps -------------------
struct AssertSend<T>(T);
unsafe impl<T> Send for AssertSend<T> {}
fn envflag(name: &str, default: bool) -> bool { std::env::var(name).map(|v| v != "0").unwrap_or(default) }
/// Flock's keep-awake guard (`flock_core::hot_pool`): the other workers spin (running any pending rayon work) instead of sleeping,
/// so a parallel step after a serial one starts without futex wake-ups. Schedule only. `ZC_HOT=1` enables it (measured: no gain over running on a worker, so off by default).
static HOT: Mutex<Option<flock_core::hot_pool::HotPool>> = Mutex::new(None);
fn hot_on() { if envflag("ZC_HOT", false) { let mut g = HOT.lock().unwrap(); if g.is_none() { *g = flock_core::hot_pool::HotPool::start(); } } }
fn hot_off() { drop(HOT.lock().unwrap().take()); }
/// Replace the guard (spinner chains end when their respawned job is stolen; `ZC_HOT_REARM=0` keeps the first guard).
fn hot_rearm() { if envflag("ZC_HOT_REARM", true) { hot_off(); hot_on(); } }
/// The prover runs on a pool worker (`ZC_ON_WORKER=0`: on the calling thread, as before): its parallel steps become nested
/// joins of that worker instead of top-level regions entered from a thread outside the pool, and its serial steps run on a pinned
/// CPU. Same computation, same transcript order.
fn prove_source(cx: &Ctx, st: &Stmt, circ: &Circuit, pools: &[rayon::ThreadPool], ws: &mut Work, bl: flock_prover::seed_pipe::BlockSource<'_>, seed: [u8; 32], bad: Bad2, selfcheck: bool) -> Proved {
    if !envflag("ZC_ON_WORKER", true) || rayon::current_thread_index().is_some() { return prove_source_inner(cx, st, circ, pools, ws, bl, seed, bad, selfcheck); }
    // SAFETY: the closure runs to completion on one worker while this thread blocks in `in_pool`; nothing it borrows is used by
    // any other thread meanwhile (the same argument as the `SendPtr` of the zero-check adapter in zfront.rs).
    // zx9 (T10 finding 2): that worker runs the whole prove at the top of its stack, with no enclosing parallel region, so it
    // is the pool owner in Flock's sense (`flock_core::set_pool_owner`, as in Flock's ranked seed-pipe body) for the duration
    // of the prove: the whole-pool broadcast of the sibling-paired pass 2 (`zc::p2_split`) may start from it. In this tree the
    // flag is read by `zc::p2_split` only (and by Flock's `gaptime` diagnostics); `ZC_P2_OWNER=0` leaves it unset.
    let job = AssertSend(move || { let _owner = PoolOwner::enter(); hot_on(); let r = prove_source_inner(cx, st, circ, pools, ws, bl, seed, bad, selfcheck); hot_off(); r });
    flock_core::in_pool(move || { let job = job; let mut f = job.0; AssertSend(f()) }).0
}
/// Marks the calling pool worker as the owner of the global pool until dropped (restores the previous state, also on unwind).
struct PoolOwner(bool);
impl PoolOwner {
    fn enter() -> Self {
        let was = flock_core::is_pool_owner();
        if envflag("ZC_P2_OWNER", true) && rayon::current_thread_index().is_some() { flock_core::set_pool_owner(true); }
        PoolOwner(was)
    }
}
impl Drop for PoolOwner { fn drop(&mut self) { flock_core::set_pool_owner(self.0); } }

/// zx9 diagnostic: which pass-2 schedule the last level-0 commitment ran, and from which thread the prover drove it.
fn p2_sched_line() -> String {
    let who = match rayon::current_thread_index() { Some(i) => format!("pool worker {i}, pool owner {}", flock_core::is_pool_owner()), None => "a thread outside the pool".to_string() };
    format!("{}; prover on {who}; pinned pool {}", crate::zc::p2_sched(), flock_core::ranked_pool_built())
}

fn prove_source_inner(cx: &Ctx, st: &Stmt, circ: &Circuit, pools: &[rayon::ThreadPool], ws: &mut Work, bl: flock_prover::seed_pipe::BlockSource<'_>, seed: [u8; 32], bad: Bad2, selfcheck: bool) -> Proved {
    let mut tm = Times::default();
    crate::zc::perfctl::window("prove", true);
    let t_all = Instant::now();
    let stage_cpu = std::env::var_os("ZC_STAGE_CPU").is_some();
    let mut marks: Vec<(&'static str, f64, f64)> = vec![("start", 0.0, cpu_s())];
    let mut mark = |name: &'static str, marks: &mut Vec<(&'static str, f64, f64)>| { if stage_cpu { marks.push((name, t_all.elapsed().as_secs_f64(), cpu_s())); } };
    // 1. randomness: one keyed BLAKE3 XOF stream; coins, pads, salts, and the seed of the opening's stream. Drawn before the
    //    witness (it does not depend on it) so that the commitment's first pass can run inside the witness generator.
    crate::zc::uctx(""); crate::zc::um("BEGIN");
    let t = Instant::now();
    // ZK_OFF (DIAGNOSTIC): mode >= 1 draws no salts; mode >= 2 draws no coins either (all coins are zero, so every masked message
    // below is the unmasked one) and the level-0 message has no pad rows and no carried rows. Mode 0 draws exactly the baseline stream.
    let (hidden, salted) = (crate::zc::hidden(), crate::zc::salted());
    let mut rng = QRand::from_seed(seed);
    let mut list = if hidden { rng.vec(NCOIN) } else { vec![Z0; NCOIN] };
    let o = cx.p.nmsg + 3 * cx.p.l();
    list[o + 2] = list[o] * list[o + 1]; // pi = rho1 * rho2 is a cell, not a coin
    let rho_sq = if hidden { rng.f128() } else { Z0 };
    let mut salts = if salted { crate::zc::take_u8((16 - FIRST16) * (1usize << (LOG_D - 4)) * 16) } else { Vec::new() }; // every byte is written by the fill
    if salted { rng.fill(&mut salts); }
    let mut seed_open = [0u8; 32];
    rng.fill(&mut seed_open);
    tm.rand = t.elapsed().as_secs_f64();
    crate::zc::um("rand: coins + 21 MB salts (XOF)");
    // level-0 message tail: pad rows | carried rows (coins column-major); the body is the stacked witness, read in place
    let t = Instant::now();
    let cells1 = 1usize << 23;
    assert_eq!(3 * cells1, B0 * LANES);
    let co = if hidden {
        {
            let pads = &mut ws.tail[..KAPPA0 * LANES];
            rng.fill(unsafe { std::slice::from_raw_parts_mut(pads.as_mut_ptr() as *mut u8, pads.len() * 16) });
        }
        let car = KAPPA0 * LANES;
        ws.tail[car..].copy_from_slice(&Coins { list, rho_sq }.to_carried(C0ROWS, LANES));
        // the front end reads its coins back from the committed carried rows
        Coins::from_carried(&cx.p, &ws.tail[car..], C0ROWS, LANES, rho_sq)
    } else { Coins { list, rho_sq } };
    // revealed claims: the level-0 message is the body alone (empty tail)
    let tail_len = if hidden { ws.tail.len() } else { 0 };
    tm.msg = t.elapsed().as_secs_f64();
    crate::zc::um("msg tail: 320 pad rows + carried rows + coins");
    mark("rand", &mut marks);
    // 2. witness (+ round-one AB projection, + pass 1 of the level-0 commitment)
    crate::zc::perfctl::window("wit", true);
    let t = Instant::now();
    let mut ab_pre = None;
    let mut p1_done = false;
    // honest fast generator: zero A and z and a block-uniform B in the fourth quarter
    let uniform_dummy = bad == Bad2::None && std::env::var_os("ZC_PLAIN_WIT").is_none();
    if bad == Bad2::None {
        if std::env::var_os("ZC_PLAIN_WIT").is_some() { q4::generate_stacked(&bl.to_vec(), &mut ws.zs, &mut ws.az, &mut ws.bz); }
        else {
            // fast generator fused with the round-one AB projection (Flock's streaming seam), dense layout, m = 32
            let mut ab = if q4::compact_ab_enabled() {
                flock_core::zerocheck::univariate_skip_optimized::Round1AbInner::take_ranked_compact_uninit(1usize << 29)
            } else { flock_core::zerocheck::univariate_skip_optimized::Round1AbInner::take_uninit(1usize << 29) };
            if commit_two_pass() && p1_fused() {
                let p1 = crate::zc::P1::new(&cx.ntt, p1_sb(), LANES, LOG_D);
                q4::generate_stacked_fast_source(bl, &mut ws.zs, &mut ws.az, &mut ws.bz, if AG { None } else { Some(ab.as_bytes_mut()) },
                    Some(q4::P1Ctx { ntt: &cx.ntt, p1: &p1, tail: &ws.tail[..tail_len], data: &mut ws.data }), live3_enabled());
                p1_done = true;
            } else {
                q4::generate_stacked_fast_source(bl, &mut ws.zs, &mut ws.az, &mut ws.bz, if AG { None } else { Some(ab.as_bytes_mut()) }, None, live3_enabled());
            }
            // q4 emits the residual AB projection only when this brand is enabled.
            // The full generic projection, including the false-witness fallback, must never receive it.
            if q4::canonical_brand_enabled() { ab.set_ranked_one_rows_elided(); }
            ab_pre = Some(ab);
        }
    }
    else {
        // false-witness tests: the reference generator and its corruptions, then copied into the stacked buffers
        let mut wit = gen_wit(&bl.to_vec());
        corrupt2(&mut wit, bad);
        for k in 0..3 { ws.zs[k * cells1..(k + 1) * cells1].copy_from_slice(&wit[k].z); ws.az[k * cells1..(k + 1) * cells1].copy_from_slice(&wit[k].a); ws.bz[k * cells1..(k + 1) * cells1].copy_from_slice(&wit[k].b); }
        q4::release(wit);
    }
    // The fourth quarter. An honestly generated witness has every pinned slot at one, so its dummy B is the public mask in every
    // block: written once and kept between proofs, and the zero-check skips the quarter (`live3`). The false-witness path derives
    // it from the actual pinned slots and takes the full zero-check.
    let live3 = uniform_dummy && live3_enabled();
    if circ.dummy_b {
        if uniform_dummy {
            if !ws.dummy_uniform { q4::fill_uniform_dummy_b(&mut ws.bz, cells1); ws.dummy_uniform = true; }
        } else {
            q4::fill_canonical_dummy_b(&ws.zs, &mut ws.bz, cells1);
            ws.dummy_uniform = false;
        }
    }
    tm.wit = t.elapsed().as_secs_f64();
    crate::zc::um("witness generator + commitment pass 1 (one region)");
    crate::zc::perfctl::window("wit", false);
    mark("witness+AB", &mut marks);
    // 4. level-0 commitment
    crate::zc::perfctl::window("commit", true);
    let t = Instant::now();
    let (oracle, ct) = commit_l0(cx, crate::zc::Src { a: &ws.zs[..B0 * LANES], b: &ws.tail[..tail_len] }, std::mem::take(&mut ws.data), salts, p1_done);
    tm.commit = t.elapsed().as_secs_f64();
    crate::zc::um("commit: tree tops (levels 13+), oracle");
    crate::zc::perfctl::window("commit", false);
    mark("commit", &mut marks);
    (tm.c_fill, tm.c_ntt, tm.c_mer) = (ct[0], ct[1], ct[2]);
    let roots = oracle.roots();
    // 5. front end on the transcript bound to the statement and both roots; W2 is committed inside (between eta and mu)
    let t = Instant::now();
    let mut ch = transcript(st);
    for r in &roots { ch.observe_bytes(r); }
    let mut opener: Option<QOpenProver> = None;
    let mut t_w2 = 0.0;
    let shape = &cx.shape;
    let ro = {
        let mut w2 = |aux: &[F]| -> [u8; 32] {
            let t = Instant::now();
            let pr = QOpenProver::new(shape.clone(), QRand::from_seed(seed_open), aux);
            let r = pr.w2_root();
            opener = Some(pr);
            t_w2 = t.elapsed().as_secs_f64();
            r
        };
        front_stacked(&cx.p, &cx.dom, &cx.lc, &co, &ws.zs, &ws.az, &ws.bz, ab_pre, &mut ch, circ, live3, &mut w2)
    };
    crate::zc::um("front: return");
    tm.w2 = t_w2;
    tm.front = t.elapsed().as_secs_f64() - t_w2;
    mark("front", &mut marks);
    (tm.f_ab, tm.f_zf, tm.f_tail) = (ro.t_ab, ro.t_zf, ro.t_tail - t_w2);
    tm.f_zc = ro.t_lock - ro.t_ab - ro.t_zf;
    tm.f_link = ro.out.t_link - t_w2; // T9: link step without the W2 commitment it contains
    let fo = &ro.out;
    let hd = &fo.hid;
    // 6. opening
    let t = Instant::now();
    let mut pr = if hidden { opener.expect("W2 committed") } else { QOpenProver::new_plain(shape.clone(), QRand::from_seed(seed_open)) };
    // the opening owner's adapter (qopen_front_adapter.rs): images Lambda(beta_b) and combined lane-bank statistics -> L0Kernel
    let h = &fo.hlc;
    let oi = qopen_front_adapter::adapt(shape,
        &qopen_front_adapter::FrontHlc { x_c: h.x_c.clone(), x_ab: h.x_ab.clone(), lam_c: h.lam_c.clone(), lam_ab: h.lam_ab.clone(), sig1_coins: h.sig1_coins.clone(), sig2_aux: h.sig2_aux.clone(), mu: h.mu },
        &qopen_front_adapter::FrontStats { s_ab: fo.stats.s_ab.clone(), s_c: fo.stats.s_c.clone(), img_ab: fo.stats.img_ab.clone(), img_c: fo.stats.img_c.clone() }, &fo.aux);
    if hidden { assert!(oi.aux_f2 == pr.f2[shape.w2.kappa..shape.w2.kappa + shape.w2.n_aux], "aux cells committed in W2 are the adapter's"); }
    let kernel = oi.kernel;
    tm.o_kernel = t.elapsed().as_secs_f64();
    let pf = pr.prove(&mut ch, &L0Input { msg: &ws.zs[..B0 * LANES], msg_tail: &ws.tail[..tail_len], oracle: &oracle, kernel: &kernel, aux_sigma2: &oi.aux_sigma2 }, selfcheck.then_some(oi.mu));
    tm.open = t.elapsed().as_secs_f64();
    crate::zc::uctx(""); crate::zc::um("open: return");
    mark("opening", &mut marks);
    if stage_cpu { println!("pass-2 schedule: {}", p2_sched_line()); }
    if stage_cpu { let mut line = String::from("stage cpu/wall:"); for w in marks.windows(2) { let (dw, dc) = (w[1].1 - w[0].1, w[1].2 - w[0].2); line += &format!("  {} {:.1}ms x{:.1}", w[1].0, dw * 1e3, dc / dw.max(1e-9)); } println!("{line}"); }
    tm.open_detail = pr.timings.clone();
    // 7. serialisation (INTERFACES section 4: transcript order)
    let t = Instant::now();
    let m = &fo.msgs;
    let mut front: Vec<F> = Vec::with_capacity(cx.params.front_cells);
    front.extend_from_slice(&m.skip);
    for x in &m.zc { front.extend_from_slice(x); }
    if hidden { front.push(m.t); front.push(m.u); } else { front.extend_from_slice(&m.abc); }
    for x in &m.lc { front.extend_from_slice(x); }
    if hidden { front.push(m.zsq); } else { front.push(m.vab); front.extend_from_slice(&m.d); }
    assert_eq!(front.len(), cx.params.front_cells);
    if hidden { assert_eq!(pf.w2_root, m.w2_root); }
    let bytes = qopen_bridge::to_qverify_proof(&pf, &roots, &front).to_bytes();
    tm.ser = t.elapsed().as_secs_f64();
    crate::zc::um("serialisation");
    tm.total = t_all.elapsed().as_secs_f64();
    crate::zc::perfctl::window("prove", false);
    // hand the ambient buffer back for the next proof (outside the timed total)
    let selfchecks = [hd.star_ok, hd.r1_ok, hd.r2_ok, hd.chain_ok, hd.stat_ok, hd.hlc_ok];
    let mism = ro.mism;
    drop(ro);
    ws.data = oracle.enc.data;
    Proved { bytes, tm, selfchecks, mism }
}

// ---------------------------------------------------------------------------------------------------------------------------------
// Proof parser: wire format of qverify_proof.rs (no framing). The fixed-length front part is read first; the lengths of the openings
// depend on the Fiat-Shamir queries, so the rest is read while replaying the transcript on a COPY of the challenger. The replay
// decides lengths only; every check is made afterwards by the verifier on its own transcript.
// ---------------------------------------------------------------------------------------------------------------------------------
struct Rd<'a> { b: &'a [u8], p: usize }
impl<'a> Rd<'a> {
    fn take(&mut self, n: usize) -> Result<&'a [u8], String> {
        if self.b.len() - self.p < n { return Err(format!("parse: proof too short at byte {}", self.p)); }
        let s = &self.b[self.p..self.p + n]; self.p += n; Ok(s)
    }
    fn cells(&mut self, n: usize) -> Result<Vec<F>, String> { Ok(self.take(16 * n)?.chunks_exact(16).map(qopen_code::f_from_bytes).collect()) }
    fn hashes(&mut self, n: usize) -> Result<Vec<Hash>, String> { let nb = crate::zc::NODE_BYTES; Ok(self.take(nb * n)?.chunks_exact(nb).map(|c| { let mut h = [0u8; 32]; h[..nb].copy_from_slice(c); h }).collect()) }
    fn salts(&mut self, n: usize) -> Result<Vec<[u8; 16]>, String> { Ok(self.take(16 * n)?.chunks_exact(16).map(|c| c.try_into().unwrap()).collect()) }
    fn nonce(&mut self) -> Result<u64, String> { Ok(u64::from_le_bytes(self.take(8)?.try_into().unwrap())) }
    fn opening(&mut self, dom: &qverify_code::Domain, pos: &[usize], cpr: usize) -> Result<VOpening, String> {
        Ok(VOpening { cells: self.cells(pos.len() * cpr)?, salts: self.salts(if crate::zc::salted() { pos.len() } else { 0 })?, siblings: self.hashes(qverify_merkle::forest_proof_len(dom, pos))? })
    }
}
struct FrontPart { w1_roots: Vec<Hash>, msgs: Msgs, cells: Vec<F> }
fn parse_front(cx: &Ctx, rd: &mut Rd) -> Result<FrontPart, String> {
    let (l, l2, ns) = (cx.p.l(), cx.p.l2(), cx.p.nmsg);
    let w1_roots = rd.hashes(2)?;
    if !crate::zc::hidden() {
        // revealed claims: skip | zero-check rounds | a, b, c | lincheck rounds | vab | D_0..D_127; no W2 root
        let cells = rd.cells(cx.params.front_cells)?;
        let skip = cells[..ns].to_vec();
        let mut o = ns;
        let zc: Vec<[F; 3]> = (0..l).map(|j| [cells[o + 3 * j], cells[o + 3 * j + 1], cells[o + 3 * j + 2]]).collect();
        o += 3 * l;
        let abc = cells[o..o + 3].to_vec();
        o += 3;
        let lc: Vec<[F; 2]> = (0..l2).map(|j| [cells[o + 2 * j], cells[o + 2 * j + 1]]).collect();
        o += 2 * l2;
        let vab = cells[o];
        let d = cells[o + 1..o + 129].to_vec();
        assert_eq!(o + 129, cx.params.front_cells);
        return Ok(FrontPart { w1_roots, msgs: Msgs { skip, zc, lc, abc, vab, d, ..Default::default() }, cells });
    }
    let mut cells = rd.cells(NCOIN - 1)?;
    let w2_root = rd.hashes(1)?[0];
    cells.extend(rd.cells(1)?);
    let mut o = ns;
    let skip = cells[..ns].to_vec();
    let zc: Vec<[F; 3]> = (0..l).map(|j| [cells[o + 3 * j], cells[o + 3 * j + 1], cells[o + 3 * j + 2]]).collect();
    o += 3 * l;
    let (t, u) = (cells[o], cells[o + 1]);
    o += 2;
    let lc: Vec<[F; 2]> = (0..l2).map(|j| [cells[o + 2 * j], cells[o + 2 * j + 1]]).collect();
    o += 2 * l2;
    let zsq = cells[o];
    assert_eq!(o + 1, NCOIN);
    Ok(FrontPart { w1_roots, msgs: Msgs { skip, zc, t, u, lc, w2_root, zsq, ..Default::default() }, cells })
}
/// `ch`: a copy of the transcript just after eta'.
fn parse_rest(pp: &Params, rd: &mut Rd, fp: &FrontPart, mut ch: FsChallenger) -> Result<Proof, String> {
    use qverify_transcript::{check_pow, draw_queries, draw_zetas};
    let s_n = pp.s();
    let plain = !crate::zc::hidden();
    let mut pr = Proof { w1_roots: fp.w1_roots.clone(), w2_roots: if plain { Vec::new() } else { vec![fp.msgs.w2_root] }, front_cells: fp.cells.clone(), ..Default::default() };
    pr.nonces = vec![0; s_n];
    for s in 0..s_n {
        let lv = &pp.levels[s];
        let mut f = Vec::with_capacity(lv.mu);
        for _ in 0..lv.mu {
            let c = rd.cells(2)?;
            ch.observe_f128_slice(&c);
            let _ = ch.sample_f128();
            f.push([c[0], c[1]]);
        }
        pr.folds.push(f);
        if s + 1 < s_n {
            let roots = rd.hashes(pp.levels[s + 1].domain.trees.len())?;
            for r in &roots { ch.observe_bytes(r); }
            pr.next_roots.push(roots);
            pr.nonces[s] = rd.nonce()?;
            let _ = check_pow(&mut ch, pr.nonces[s], pp.pow_bits[s]);
            let (_, distinct) = draw_queries(&mut ch, lv.domain.n(), lv.t);
            let _ = draw_zetas(&mut ch, lv.t);
            pr.open.push(rd.opening(&lv.domain, &distinct, lv.m())?);
        } else if plain {
            // revealed claims: plain terminal. The folded vector (N_S cells), the nonce, then O_{S-1} at m lanes.
            pr.u_a = rd.cells(pp.n_s())?;
            ch.observe_f128_slice(&pr.u_a);
            pr.nonces[s] = rd.nonce()?;
            let _ = check_pow(&mut ch, pr.nonces[s], pp.pow_bits[s]);
            let (_, q) = draw_queries(&mut ch, lv.domain.n(), lv.t);
            pr.open.push(rd.opening(&lv.domain, &q, lv.m())?);
        } else {
            // merged blinders (change (A)): no separate G_a/G2 roots; only mu' is absorbed. O_{S-1} opens at m+1 lanes (data | G_a),
            // W2 at 2 lanes (W2 | G2).
            pr.mu_prime = rd.cells(1)?[0];
            ch.observe_f128(pr.mu_prime);
            let _ = ch.sample_f128();
            pr.u_a = rd.cells(pp.n_s())?;
            pr.u2 = rd.cells(pp.k2())?;
            ch.observe_f128_slice(&pr.u_a);
            ch.observe_f128_slice(&pr.u2);
            pr.nonces[s] = rd.nonce()?;
            let _ = check_pow(&mut ch, pr.nonces[s], pp.pow_bits[s]);
            let (_, q) = draw_queries(&mut ch, lv.domain.n(), lv.t);
            let (_, s2) = draw_queries(&mut ch, pp.w2.domain.n(), pp.w2.t);
            pr.open.push(rd.opening(&lv.domain, &q, lv.m() + 1)?);
            pr.w2_open = rd.opening(&pp.w2.domain, &s2, 2)?;
        }
    }
    if rd.p != rd.b.len() { return Err(format!("parse: {} trailing bytes", rd.b.len() - rd.p)); }
    Ok(pr)
}

// ---------------------------------------------------------------------------------------------------------------------------------
// VERIFIER: statement and proof bytes only
// ---------------------------------------------------------------------------------------------------------------------------------
#[derive(Clone, Copy, PartialEq)]
enum Engine { Factored, Dense }
struct VOut { res: Result<(), String>, t_parse: f64, t_front: f64, t_open: f64, proof: Option<Proof> }
fn verify(cx: &Ctx, st: &Stmt, circ: &Circuit, bytes: &[u8], engine: Engine) -> VOut { verify_inner(cx, st, circ, bytes, engine, None) }
/// TEST ONLY: the verifier's checks on a proof OBJECT, skipping the length check of the parser (an adversary who re-fits the lengths of
/// a tampered proof to the new query sets gets past the parser; this shows which protocol check then rejects).
fn verify_struct(cx: &Ctx, st: &Stmt, circ: &Circuit, pr: &Proof) -> Result<(), String> {
    let bytes = pr.to_bytes();
    match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| verify_inner(cx, st, circ, &bytes, Engine::Factored, Some(pr)).res)) { Ok(r) => r, Err(_) => Err("PANIC in the verifier (counts as a defect)".into()) }
}
fn verify_inner(cx: &Ctx, st: &Stmt, circ: &Circuit, bytes: &[u8], engine: Engine, given: Option<&Proof>) -> VOut {
    let mut out = VOut { res: Ok(()), t_parse: 0.0, t_front: 0.0, t_open: 0.0, proof: None };
    let t = Instant::now();
    let mut rd = Rd { b: bytes, p: 0 };
    let fp = match parse_front(cx, &mut rd) { Ok(x) => x, Err(e) => { out.res = Err(e); return out; } };
    out.t_parse = t.elapsed().as_secs_f64();
    // front end: replay rows 0 to 14 on the transcript bound to the statement and the level-0 roots; derive the claim data
    let t = Instant::now();
    let mut ch = transcript(st);
    for r in &fp.w1_roots { ch.observe_bytes(r); }
    let plain = !crate::zc::hidden();
    let front = if plain { verify_front_plain(&cx.p, &cx.dom, &cx.lc, &mut ch, &fp.msgs, circ.tr, circ.pin, circ.dummy_b) }
        else { verify_front_with_dummy(&cx.p, &cx.dom, &cx.lc, &mut ch, &fp.msgs, circ.tr, circ.pin, circ.dummy_b) };
    let hlc = match front { Ok(h) => h, Err(e) => { out.res = Err(format!("front end: {e}")); return out; } };
    out.t_front = t.elapsed().as_secs_f64();
    let t = Instant::now();
    let proof = match given { Some(p) => p.clone(), None => match parse_rest(&cx.params, &mut rd, &fp, ch.clone()) { Ok(x) => x, Err(e) => { out.res = Err(e); return out; } } };
    out.t_parse += t.elapsed().as_secs_f64();
    // opening: the real qverify verifier; sigma1 on the coins, sigma2 on the aux cells and mu come from verify_front
    let t = Instant::now();
    let sigma2 = if plain { Vec::new() } else { qverify_factored::sigma2_from_aux(&cx.params, &hlc.sig2_aux) };
    let r = match engine {
        Engine::Factored => {
            let spec = qverify_factored::link_spec_from_front(&cx.params, &hlc.x_c, &hlc.x_ab, &hlc.lam_c, &hlc.lam_ab, &hlc.sig1_coins);
            qverify_factored::verify_factored(&cx.params, hlc.mu, &sigma2, &spec, &proof, &mut ch)
        }
        Engine::Dense => {
            // dense reference engine: the kernel by its naive definition per body cell, from the images of the two link maps
            let g = &cx.shape.geom;
            let kernel = L0Kernel {
                claims: vec![claim_from_point(g, LANES, &hlc.x_ab, cx.lc.images(&hlc.lam_ab), vec![]), claim_from_point(g, LANES, &hlc.x_c, cx.lc.images(&hlc.lam_c), vec![])],
                carried: if plain { Vec::new() } else { Coins { list: hlc.sig1_coins.clone(), rho_sq: Z0 }.to_carried(C0ROWS, LANES) },
            };
            let stmt = qverify_fold::Statement { mu: hlc.mu, kernel0: std::sync::Arc::new(qopen_bridge::QopenKernel::new(cx.shape.clone(), kernel)), sigma2 };
            qverify_fold::verify_with_challenger(&cx.params, &stmt, &proof, &mut ch)
        }
    };
    out.t_open = t.elapsed().as_secs_f64();
    out.res = r.map_err(|e| format!("{e:?}"));
    out.proof = Some(proof);
    out
}
/// verify, turning a panic inside the verifier into a rejection that is reported as such
fn verify_caught(cx: &Ctx, st: &Stmt, circ: &Circuit, bytes: &[u8]) -> Result<(), String> {
    match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| verify(cx, st, circ, bytes, Engine::Factored).res)) { Ok(r) => r, Err(_) => Err("PANIC in the verifier (counts as a defect)".into()) }
}

fn os_seed() -> [u8; 32] { let mut s = [0u8; 32]; use std::io::Read; std::fs::File::open("/dev/urandom").and_then(|mut f| f.read_exact(&mut s)).expect("OS randomness"); s }
fn hex(b: &[u8]) -> String { b.iter().map(|x| format!("{x:02x}")).collect() }

struct Env { cx: Ctx, pools: Vec<rayon::ThreadPool>, ws: Work, st: Stmt }
fn setup() -> Env {
    let t = Instant::now();
    let cx = Ctx::new();
    let tr = |v: &[F]| q4::transpose_triple(v);
    let circ = Circuit { tr: &tr, pin: q4::C0, dummy_b: q4::canonical_enabled() };
    let st = Stmt { circuit_id: circuit_digest(&circ), log_triples: LG as u32, n_compressions: 4u64 << LG, pin: q4::C0 as u32, profile_id: profile_digest(&cx.p, &cx.dom, &cx.params) };
    if circ.dummy_b {
        assert!(check_canonical_dummy_transpose(&cx.p, &cx.dom), "canonical dummy transpose differs from explicit matrix oracle");
        println!("canonical dummy circuit enabled; residual AB brand {}; sparse matrix transpose oracle PASS", q4::canonical_brand_enabled());
    }
    let pools: Vec<rayon::ThreadPool> = (0..3).map(pool1).collect();
    crate::zc::open_classes();
    println!("setup {:.2} s (public precomputation: link constants, circuit digest over the full A_T, B_T, NTT tables; in no timed figure)", t.elapsed().as_secs_f64());
    println!("statement: circuit_id {} log_triples {} compressions {} pin slot {} profile_id {}", hex(&st.circuit_id), st.log_triples, st.n_compressions, st.pin, hex(&st.profile_id));
    Env { cx, pools, ws: Work::new(), st }
}

/// This mode's leaf rule (salted: chunk CV of row || salt; ZK_OFF >= 1: chunk CV of the row alone): the prover's 16-way path and the
/// verifier's batched path against the `leaf28` specification, for 512-, 256- and 64-byte rows (two full groups and a scalar tail).
fn leaf_selfcheck() -> bool {
    let mut rng = QRand::from_seed([0x4C; 32]);
    let mut ok = true;
    for &lanes in &[32usize, 16, 4] {
        let n = 37;
        let rows = rng.vec(n * lanes);
        let salts: Vec<u8> = if crate::zc::salted() { let mut s = vec![0u8; n * 16]; rng.fill(&mut s); s } else { Vec::new() };
        let mut got = vec![[0u8; 32]; n];
        crate::zc::leaves_serial(bytes_of(&rows), lanes * 16, &salts, &mut got);
        let refs: Vec<&[F]> = (0..n).map(|i| &rows[i * lanes..(i + 1) * lanes]).collect();
        let vs: Vec<[u8; 16]> = salts.chunks_exact(16).map(|c| c.try_into().unwrap()).collect();
        let ver = qverify_merkle::leaf_hashes_batched(&refs, &vs);
        for i in 0..n {
            let mut buf = bytes_of(&rows[i * lanes..(i + 1) * lanes]).to_vec();
            buf.extend_from_slice(crate::zc::salt_rows(&salts, i, 1));
            let want = crate::zc::leaf28(&buf);
            ok &= got[i] == want && ver[i] == want;
        }
    }
    println!("leaf rule self-check ({}): prover 16-way path and verifier batched path equal leaf28 on 3 row sizes x 37 rows: {ok}", if crate::zc::salted() { "salted: row || 16-byte salt" } else { "UNSALTED: row only" });
    ok
}

// ---------------------------------------------------------------------------------------------------------------------------------
// test: honest proof, cross-check, tampering, other statements
// ---------------------------------------------------------------------------------------------------------------------------------
fn test() -> bool {
    let mut e = setup();
    let tr = |v: &[F]| q4::transpose_triple(v);
    let circ = Circuit { tr: &tr, pin: q4::C0, dummy_b: q4::canonical_enabled() };
    let n = 1usize << LG;
    let bl = blocks(0xC0FFEE, 4 * n);
    let seed = os_seed();
    let mut ok = true;
    println!("ZK_OFF mode {} ({}); shape {}: t {:?} pow {:?} K {:?} n {:?} front cells {}", crate::zc::zk_off(),
        match crate::zc::zk_off() { 0 => "zero knowledge, baseline protocol", 1 => "DIAGNOSTIC, not ZK: unsalted leaves", 2 => "DIAGNOSTIC, not ZK: unsalted leaves + revealed claims", _ => "DIAGNOSTIC, not ZK: revealed claims, retuned profile" },
        e.cx.shape.name, e.cx.shape.levels.iter().map(|l| l.t).collect::<Vec<_>>(), e.cx.shape.pow_bits, e.cx.shape.levels.iter().map(|l| l.k()).collect::<Vec<_>>(), e.cx.shape.levels.iter().map(|l| l.n()).collect::<Vec<_>>(), e.cx.params.front_cells);
    ok &= leaf_selfcheck();
    let pv = prove(&e.cx, &e.st, &circ, &e.pools, &mut e.ws, &bl, seed, Bad2::None, true);
    println!("honest proof: {} compressions, {} bytes; prover self-checks (*, R1, R2, chain, statistics, claim) {:?}; lockstep mismatches {}; opening self-check (claim chain replay inside qopen_prover) passed", bl.len(), pv.bytes.len(), pv.selfchecks, pv.mism);
    ok &= pv.selfchecks.iter().all(|x| *x) && pv.mism == 0;
    let size_ok = pv.bytes.len() < 500_000;
    println!("proof length {} bytes: {} 500,000", pv.bytes.len(), if size_ok { "below" } else { "NOT below" });
    ok &= size_ok;
    let v = verify(&e.cx, &e.st, &circ, &pv.bytes, Engine::Factored);
    println!("VERIFIER (factored kernel) on the honest full-size proof: {:?}  [parse {:.4} s, front end {:.4} s, opening {:.4} s]", v.res, v.t_parse, v.t_front, v.t_open);
    ok &= v.res.is_ok();
    let honest = v.proof.clone().expect("parsed");
    let rt = honest.to_bytes() == pv.bytes;
    println!("parse then re-serialise gives the same bytes: {rt}");
    ok &= rt;
    for (nm, b) in honest.breakdown() { println!("   {:<32} {}", nm, b); }
    // per level: opened rows (distinct positions), cell / salt / sibling bytes (input of the sizing model, X86_FULL/ZK_OFF.md)
    for (s, o) in honest.open.iter().enumerate() {
        let lanes = e.cx.params.levels[s].m() + usize::from(s + 1 == honest.open.len() && crate::zc::hidden());
        println!("   level {s}: {} distinct rows of {} drawn, {} lanes: cells {} B, salts {} B, siblings {} B ({} nodes)", o.cells.len() / lanes, e.cx.params.levels[s].t, lanes, o.cells.len() * 16, o.salts.len() * 16, o.siblings.len() * crate::zc::NODE_BYTES, o.siblings.len());
    }
    println!("   W2: {} distinct rows: cells {} B, salts {} B, siblings {} B; u_a {} cells, u2 {} cells, front cells {}", honest.w2_open.cells.len() / 2, honest.w2_open.cells.len() * 16, honest.w2_open.salts.len() * 16, honest.w2_open.siblings.len() * crate::zc::NODE_BYTES, honest.u_a.len(), honest.u2.len(), honest.front_cells.len());
    let vd = verify(&e.cx, &e.st, &circ, &pv.bytes, Engine::Dense);
    println!("VERIFIER (dense reference engine, cross-check) on the same proof: {:?}  [front end {:.4} s, opening {:.2} s]", vd.res, vd.t_front, vd.t_open);
    ok &= vd.res.is_ok();
    // a second proof of the same statement and inputs with other randomness is different and verifies
    let pv2 = prove(&e.cx, &e.st, &circ, &e.pools, &mut e.ws, &bl, os_seed(), Bad2::None, true);
    let r2 = verify_caught(&e.cx, &e.st, &circ, &pv2.bytes);
    println!("second proof, same inputs, fresh randomness: {} bytes, differs from the first: {}, verifies: {:?}", pv2.bytes.len(), pv2.bytes != pv.bytes, r2);
    // revealed claims (ZK_OFF >= 2): the prover uses no randomness at all, so the proof is a deterministic function of the inputs
    ok &= r2.is_ok() && (pv2.bytes != pv.bytes) == crate::zc::hidden();

    // ---- tampering: one item changed in the parsed proof, re-serialised, verified from bytes
    type Mut = Box<dyn Fn(&mut Proof)>;
    let one = F128::ONE;
    let hidden_mode = crate::zc::hidden();
    // revealed claims (ZK_OFF >= 2): front cells are skip 158 | zero-check 78 | a, b, c | lincheck 18 | vab | D_0..D_127
    let (o_abc, o_lc, o_vab, o_d) = (158 + 78, 158 + 78 + 3, 158 + 78 + 3 + 18, 158 + 78 + 3 + 18 + 1);
    let dl = fx(0x00c0_ffee_0000_0000_0000_0000_dead_beef);
    let dl8 = sq(sq(sq(dl)));
    let plain_cases: Vec<(&str, &str, Mut)> = if hidden_mode { Vec::new() } else { vec![
        ("front-end message", "skip message cell 5", Box::new(move |x| x.front_cells[5] += one)),
        ("front-end message", "zero-check round 4, c2", Box::new(move |x| x.front_cells[158 + 3 * 3 + 1] += one)),
        ("front-end message", "zero-check round 26, c3", Box::new(move |x| x.front_cells[158 + 3 * 25 + 2] += one)),
        ("REVEALED CLAIM", "zero-check evaluation a", Box::new(move |x| x.front_cells[o_abc] += one)),
        ("REVEALED CLAIM", "zero-check evaluation b", Box::new(move |x| x.front_cells[o_abc + 1] += one)),
        ("REVEALED CLAIM", "zero-check evaluation c", Box::new(move |x| x.front_cells[o_abc + 2] += one)),
        ("front-end message", "lincheck round 9, c0", Box::new(move |x| x.front_cells[o_lc + 16] += one)),
        ("REVEALED CLAIM", "terminal lincheck claim vab", Box::new(move |x| x.front_cells[o_vab] += one)),
        ("REVEALED CLAIM", "link value D_0", Box::new(move |x| x.front_cells[o_d] += one)),
        ("REVEALED CLAIM", "link value D_5", Box::new(move |x| x.front_cells[o_d + 5] += one)),
        ("REVEALED CLAIM", "link value D_127", Box::new(move |x| x.front_cells[o_d + 127] += one)),
        ("REVEALED CLAIM", "D_3 += d and D_0 += d^8 in the bytes (recombination kept)", Box::new(move |x| { x.front_cells[o_d + 3] += dl; x.front_cells[o_d] += dl8; })),
        ("root", "level-0 root of sixteenth 7", Box::new(|x| x.w1_roots[0][0] ^= 1)),
        ("root", "level-0 root of sixteenths 8-15", Box::new(|x| x.w1_roots[1][0] ^= 1)),
        ("root", "root of O_1", Box::new(|x| x.next_roots[0][0][0] ^= 1)),
        ("root", "root of O_3", Box::new(|x| x.next_roots[2][0][3] ^= 1)),
        ("cell opening", "level-0 opened row 0, lane 0", Box::new(move |x| x.open[0].cells[0] += one)),
        ("cell opening", "level-0 opened row 3, lane 27", Box::new(move |x| x.open[0].cells[3 * 32 + 27] += one)),
        ("cell opening", "level-1 opened cell", Box::new(move |x| x.open[1].cells[7] += one)),
        ("cell opening", "level-2 opened cell", Box::new(move |x| x.open[2].cells[5] += one)),
        ("cell opening", "level-3 opened cell, lane 2", Box::new(move |x| x.open[3].cells[2] += one)),
        ("cell opening", "level-3 opened cell, lane 15 of row 0", Box::new(move |x| x.open[3].cells[15] += one)),
        ("Merkle path", "level-0 sibling hash 10", Box::new(|x| x.open[0].siblings[10][5] ^= 1)),
        ("Merkle path", "level-0 last sibling hash, last wire byte (27)", Box::new(|x| { let n = x.open[0].siblings.len(); x.open[0].siblings[n - 1][27] ^= 0x80 })),
        ("28-byte node", "level-1 sibling 0, byte 27 (last byte of a 28-byte node)", Box::new(|x| x.open[1].siblings[0][27] ^= 1)),
        ("28-byte node", "level-1 last sibling, byte 24", Box::new(|x| { let n = x.open[1].siblings.len(); x.open[1].siblings[n - 1][24] ^= 0x10 })),
        ("28-byte node", "level-3 sibling 2, byte 27", Box::new(|x| x.open[3].siblings[2][27] ^= 0x40)),
        ("28-byte node", "level-0 root (upper tree), byte 27", Box::new(|x| x.w1_roots[1][27] ^= 1)),
        ("28-byte node", "root of O_1 (2^17 domain), byte 27", Box::new(|x| x.next_roots[0][0][27] ^= 0x80)),
        ("Merkle path", "level-2 sibling hash", Box::new(|x| x.open[2].siblings[4][0] ^= 1)),
        ("proof-of-work nonce", "nonce 0 (+1)", Box::new(|x| x.nonces[0] = x.nonces[0].wrapping_add(1))),
        ("proof-of-work nonce", "nonce 1 (+1)", Box::new(|x| x.nonces[1] = x.nonces[1].wrapping_add(1))),
        ("proof-of-work nonce", "nonce 2 (+1)", Box::new(|x| x.nonces[2] = x.nonces[2].wrapping_add(1))),
        ("proof-of-work nonce", "nonce 3 (+1)", Box::new(|x| x.nonces[3] = x.nonces[3].wrapping_add(1))),
        ("fold message", "level 0 round 3, c2", Box::new(move |x| x.folds[0][2][1] += one)),
        ("fold message", "level 0 round 5, c0", Box::new(move |x| x.folds[0][4][0] += one)),
        ("fold message", "level 2 round 1, c0", Box::new(move |x| x.folds[2][0][0] += one)),
        ("fold message", "level 3 round 4, c2", Box::new(move |x| x.folds[3][3][1] += one)),
        ("terminal value", "v[17] (folded last-level vector, in the clear)", Box::new(move |x| x.u_a[17] += one)),
        ("terminal value", "v[191]", Box::new(move |x| x.u_a[191] += one)),
    ] };
    let mut cases: Vec<(&str, &str, Mut)> = if !hidden_mode { plain_cases } else { vec![
        ("front-end message", "skip message cell 5", Box::new(move |x| x.front_cells[5] += one)),
        ("front-end message", "zero-check round 4, c2", Box::new(move |x| x.front_cells[64 + 3 * 3 + 1] += one)),
        ("front-end message", "zero-check round 26, c3", Box::new(move |x| x.front_cells[64 + 3 * 25 + 2] += one)),
        ("front-end message", "gadget value T", Box::new(move |x| x.front_cells[142] += one)),
        ("front-end message", "gadget value U", Box::new(move |x| x.front_cells[143] += one)),
        ("front-end message", "lincheck round 9, c0", Box::new(move |x| x.front_cells[144 + 16] += one)),
        ("front-end message", "z_sq", Box::new(move |x| x.front_cells[162] += one)),
        ("root", "level-0 root of sixteenths 6-7", Box::new(|x| x.w1_roots[0][0] ^= 1)),
        ("root", "level-0 root of sixteenths 8-15", Box::new(|x| x.w1_roots[1][0] ^= 1)),
        ("root", "W2 root", Box::new(|x| x.w2_roots[0][7] ^= 1)),
        ("root", "root of O_1", Box::new(|x| x.next_roots[0][0][0] ^= 1)),
        ("root", "root of O_3 (binds the merged G_a lane)", Box::new(|x| x.next_roots[2][0][3] ^= 1)),
        ("coin cell opening", "level-0 opened row 0, lane 0 (lanes 0..27 carry the coin cells)", Box::new(move |x| x.open[0].cells[0] += one)),
        ("coin cell opening", "level-0 opened row 3, lane 27 (lane of coin 162)", Box::new(move |x| x.open[0].cells[3 * 32 + 27] += one)),
        ("coin cell opening", "W2 opened row 1, lane 0 (W2 holds rho_sq and the fold-mask coins)", Box::new(move |x| x.w2_open.cells[2] += one)),
        ("cell opening", "level-1 opened cell", Box::new(move |x| x.open[1].cells[7] += one)),
        ("cell opening", "level-3 opened cell (a data lane)", Box::new(move |x| x.open[3].cells[2] += one)),
        ("cell opening", "merged G_a lane (lane 16) of last-level opened row 0", Box::new(move |x| x.open[3].cells[16] += one)),
        ("cell opening", "merged G2 lane (lane 1) of W2 opened row 0", Box::new(move |x| x.w2_open.cells[1] += one)),
        ("Merkle path", "level-0 sibling hash 10", Box::new(|x| x.open[0].siblings[10][5] ^= 1)),
        ("Merkle path", "level-0 last sibling hash, last wire byte (27)", Box::new(|x| { let n = x.open[0].siblings.len(); x.open[0].siblings[n - 1][27] ^= 0x80 })),
        ("28-byte node", "level-1 sibling 0, byte 27 (last byte of a 28-byte node)", Box::new(|x| x.open[1].siblings[0][27] ^= 1)),
        ("28-byte node", "level-1 last sibling, byte 24", Box::new(|x| { let n = x.open[1].siblings.len(); x.open[1].siblings[n - 1][24] ^= 0x10 })),
        ("28-byte node", "level-3 sibling 2, byte 27", Box::new(|x| x.open[3].siblings[2][27] ^= 0x40)),
        ("28-byte node", "W2 last sibling, byte 27", Box::new(|x| { let n = x.w2_open.siblings.len(); x.w2_open.siblings[n - 1][27] ^= 1 })),
        ("28-byte node", "level-0 root (upper tree), byte 27", Box::new(|x| x.w1_roots[1][27] ^= 1)),
        ("28-byte node", "root of O_1 (2^17 domain), byte 27", Box::new(|x| x.next_roots[0][0][27] ^= 0x80)),
        ("28-byte node", "W2 root, byte 27", Box::new(|x| x.w2_roots[0][27] ^= 2)),
        ("Merkle path", "level-2 sibling hash", Box::new(|x| x.open[2].siblings[4][0] ^= 1)),
        ("Merkle path", "W2 sibling hash", Box::new(|x| x.w2_open.siblings[0][1] ^= 1)),
        ("proof-of-work nonce", "nonce 0 (+1)", Box::new(|x| x.nonces[0] = x.nonces[0].wrapping_add(1))),
        ("proof-of-work nonce", "nonce 1 (+1)", Box::new(|x| x.nonces[1] = x.nonces[1].wrapping_add(1))),
        ("proof-of-work nonce", "nonce 2 (+1)", Box::new(|x| x.nonces[2] = x.nonces[2].wrapping_add(1))),
        ("proof-of-work nonce", "nonce 3 (+1)", Box::new(|x| x.nonces[3] = x.nonces[3].wrapping_add(1))),
        ("fold message", "level 0 round 3, c2", Box::new(move |x| x.folds[0][2][1] += one)),
        ("fold message", "level 0 round 5, c0", Box::new(move |x| x.folds[0][4][0] += one)),
        ("fold message", "level 2 round 1, c0", Box::new(move |x| x.folds[2][0][0] += one)),
        ("fold message", "level 3 round 4, c2", Box::new(move |x| x.folds[3][3][1] += one)),
        ("terminal value", "mu'", Box::new(move |x| x.mu_prime += one)),
        ("terminal value", "u_a[17]", Box::new(move |x| x.u_a[17] += one)),
        ("terminal value", "u2[200]", Box::new(move |x| x.u2[200] += one)),
        ("terminal value", "u2[102] (coefficient of rho_sq)", Box::new(move |x| x.u2[102] += one)),
    ] };
    if crate::zc::salted() {
        cases.push(("salt", "level-0 salt", Box::new(|x| x.open[0].salts[3][0] ^= 1)));
        cases.push(("salt", "W2 salt", Box::new(|x| x.w2_open.salts[2][5] ^= 1)));
    } else {
        // ZK_OFF >= 1: the proof carries no salt at all (checked here); the leaf rule is exercised by every cell-opening case above
        let none = honest.open.iter().all(|o| o.salts.is_empty()) && honest.w2_open.salts.is_empty();
        println!("unsalted profile: no salt bytes in the proof object: {none}");
        ok &= none;
    }
    let mut all = true;
    for (kind, name, f) in &cases {
        let mut bad = honest.clone();
        f(&mut bad);
        let b = bad.to_bytes();
        assert!(b != pv.bytes && b.len() == pv.bytes.len());
        let r = verify_caught(&e.cx, &e.st, &circ, &b);
        let r2 = verify_struct(&e.cx, &e.st, &circ, &bad);
        println!("tamper [{:<20}] {:<62} -> from bytes: {} | object, parser's length check skipped: {}", kind, name, match &r { Ok(()) => "ACCEPTED (FAILURE)".to_string(), Err(x) => format!("rejected: {x}") }, match &r2 { Ok(()) => "ACCEPTED (FAILURE)".to_string(), Err(x) => format!("rejected: {x}") });
        all &= matches!(&r, Err(x) if !x.starts_with("PANIC")) && matches!(&r2, Err(x) if !x.starts_with("PANIC"));
    }
    // byte level: truncation, extension, single-bit flips at pseudo-random offsets
    let mut bytes_cases: Vec<(String, Vec<u8>)> = vec![
        ("last byte removed".into(), pv.bytes[..pv.bytes.len() - 1].to_vec()),
        ("one zero byte appended".into(), { let mut b = pv.bytes.clone(); b.push(0); b }),
        ("empty proof".into(), vec![]),
        ("first 5,000 bytes only".into(), pv.bytes[..5000].to_vec()),
    ];
    let mut r = Rng(0xB17F11);
    for _ in 0..40 { let off = (r.next_u64() as usize) % pv.bytes.len(); let bit = (r.next_u32() % 8) as u8; let mut b = pv.bytes.clone(); b[off] ^= 1 << bit; bytes_cases.push((format!("bit {bit} of byte {off} flipped"), b)); }
    let mut flips_rejected = 0;
    for (name, b) in &bytes_cases {
        let r = verify_caught(&e.cx, &e.st, &circ, b);
        let rej = matches!(&r, Err(x) if !x.starts_with("PANIC"));
        if name.starts_with("bit ") { flips_rejected += rej as usize; if !rej { println!("tamper [bytes] {name} -> {r:?} (FAILURE)"); } }
        else { println!("tamper [bytes               ] {:<62} -> {}", name, match &r { Ok(()) => "ACCEPTED (FAILURE)".to_string(), Err(x) => format!("rejected: {x}") }); }
        all &= rej;
    }
    println!("tamper [bytes               ] 40 single-bit flips at pseudo-random offsets: {flips_rejected} of 40 rejected");
    // 28-byte nodes: the 4 padding bytes are not on the wire. Setting one in the object leaves the bytes unchanged (so it is not a
    // tamper of the proof), and the object-level verifier, which hashes the padded node, rejects it.
    {
        let mut padded = honest.clone();
        padded.open[1].siblings[0][31] ^= 1;
        let same = padded.to_bytes() == pv.bytes;
        let r = verify_struct(&e.cx, &e.st, &circ, &padded);
        println!("tamper [28-byte node padding] level-1 sibling 0 byte 31 set: wire bytes unchanged: {same}; object verifier: {}", match &r { Ok(()) => "ACCEPTED".to_string(), Err(x) => format!("rejected: {x}") });
        all &= same;
    }
    println!("node bytes {} ({}), wire length {} = sum of breakdown {}", crate::zc::NODE_BYTES, crate::zc::NODE_CONTEXT, pv.bytes.len(), honest.size());
    all &= pv.bytes.len() == honest.size();
    if !hidden_mode {
        // FIRST TEST of X86_FULL/ZK_OFF.md. A cheating prover with the ORIGINAL witness commitment (same inputs, same witness; the
        // level-0 roots equal the honest proof's) discloses changed values and then runs the rest of the protocol on its own
        // transcript, so proof-of-work, Merkle paths and fold messages are all self-consistent. In both forgeries every relation
        // the verifier checks directly on the disclosed values still holds; only the authentication of the D_k against the
        // committed witness (the opening's terminal identity) can reject.
        for (mode, name) in [(1u8, "c += d, a += d P_rho / (E b), vab and D_0 shifted to match (R1, R2, R3 all hold)"), (2u8, "D_3 += d, D_0 += d^8 (R3 holds)")] {
            ZK_CHEAT.store(mode, std::sync::atomic::Ordering::Relaxed);
            let pc = prove(&e.cx, &e.st, &circ, &e.pools, &mut e.ws, &bl, seed, Bad2::None, false);
            ZK_CHEAT.store(0, std::sync::atomic::Ordering::Relaxed);
            let nb = crate::zc::NODE_BYTES;
            let same_roots = pc.bytes[..2 * nb] == pv.bytes[..2 * nb];
            let fc: Vec<F> = pc.bytes[2 * nb..2 * nb + 16 * e.cx.params.front_cells].chunks_exact(16).map(qopen_code::f_from_bytes).collect();
            let diff: Vec<usize> = (0..fc.len()).filter(|&i| fc[i] != honest.front_cells[i]).collect();
            let r = verify_caught(&e.cx, &e.st, &circ, &pc.bytes);
            println!("cheating prover [{name}]: level-0 roots equal the honest proof's: {same_roots}; {} front cells differ, first at {:?} (a, b, c at {o_abc}..{}; vab at {o_vab}; D_k at {o_d} + k); proof {} B -> {}",
                diff.len(), &diff[..diff.len().min(4)], o_abc + 2, pc.bytes.len(), match &r { Ok(()) => "ACCEPTED (FAILURE)".to_string(), Err(x) => format!("rejected: {x}") });
            all &= same_roots && !diff.is_empty() && matches!(&r, Err(x) if !x.starts_with("PANIC"));
        }
        // control: the same call with the cheat off is accepted (so the rejections above are due to the forgery)
        let pc = prove(&e.cx, &e.st, &circ, &e.pools, &mut e.ws, &bl, seed, Bad2::None, false);
        let r = verify_caught(&e.cx, &e.st, &circ, &pc.bytes);
        println!("cheating prover control (cheat off, same seed and inputs): identical to the honest proof: {}; verifier: {:?}", pc.bytes == pv.bytes, r);
        all &= r.is_ok() && pc.bytes == pv.bytes;
    }
    println!("ALL TAMPERINGS REJECTED: {all}");
    ok &= all;

    // ---- the honest proof against other statements
    let mut all_s = true;
    let mut show = |name: &str, r: Result<(), String>| { println!("other statement: {:<78} -> {}", name, match &r { Ok(()) => "ACCEPTED (FAILURE)".to_string(), Err(x) => format!("rejected: {x}") }); all_s &= matches!(&r, Err(x) if !x.starts_with("PANIC")); };
    let both = |s: &Stmt, c: &Circuit| -> Result<(), String> { match (verify_caught(&e.cx, s, c, &pv.bytes), verify_struct(&e.cx, s, c, &honest)) { (Err(a), Err(b)) => Err(format!("from bytes: {a} | object: {b}")), (a, b) => if a.is_ok() || b.is_ok() { Ok(()) } else { unreachable!() } } };
    let mut s = e.st.clone(); s.circuit_id[0] ^= 1;
    show("another circuit id (binding only; verifier's circuit unchanged)", both(&s, &circ));
    if circ.dummy_b {
        let no_dummy = Circuit { tr: &tr, pin: circ.pin, dummy_b: false };
        let old_id = circuit_digest(&no_dummy);
        assert_ne!(old_id, e.st.circuit_id, "dummy mask must be bound into the circuit digest");
        show("dummy B transpose contribution omitted, statement bytes unchanged (algebra only)", both(&e.st, &no_dummy));
        let old_statement = Stmt { circuit_id: old_id, ..e.st.clone() };
        show("old zero-quarter circuit id (binding only; dummy verifier unchanged)", both(&old_statement, &circ));
    }
    let mut s = e.st.clone(); s.log_triples = 15; s.n_compressions = 1 << 17;
    show("2^17 compressions declared (binding only)", both(&s, &circ));
    let mut s = e.st.clone(); s.profile_id[31] ^= 1;
    show("another profile id (binding only)", both(&s, &circ));
    // the transcript binding switched off on purpose (same statement bytes), so that the algebra alone must reject
    let c2 = Circuit { tr: &tr, pin: q4::C0 + 1, dummy_b: circ.dummy_b };
    show("pin at slot 513 instead of 512, statement bytes unchanged (algebra only)", both(&e.st, &c2));
    let tr_sw = |v: &[F]| { let (a, b) = q4::transpose_triple(v); (b, a) };
    let c3 = Circuit { tr: &tr_sw, pin: q4::C0, dummy_b: circ.dummy_b };
    show("A_T and B_T exchanged, statement bytes unchanged (algebra only)", both(&e.st, &c3));
    let tr_one = |v: &[F]| { let (mut a, b) = q4::transpose_triple(v); a[5000] += v[7000]; (a, b) };
    let c4 = Circuit { tr: &tr_one, pin: q4::C0, dummy_b: circ.dummy_b };
    show("one entry of A_T changed (row 7000, column 5000), statement bytes unchanged (algebra only)", both(&e.st, &c4));
    // and with the binding: the statement of the changed circuit
    let s4 = Stmt { circuit_id: circuit_digest(&c4), ..e.st.clone() };
    show("one entry of A_T changed, with its own circuit id", both(&s4, &c4));
    println!("ALL OTHER STATEMENTS REJECTED: {all_s}");
    ok &= all_s;
    ok
}

fn false_witness() -> bool {
    let mut e = setup();
    let tr = |v: &[F]| q4::transpose_triple(v);
    let circ = Circuit { tr: &tr, pin: q4::C0, dummy_b: q4::canonical_enabled() };
    let bl = blocks(0xC0FFEE, 4usize << LG);
    let mut ok = true;
    // control: the same path with the honest witness is accepted
    let pv = prove(&e.cx, &e.st, &circ, &e.pools, &mut e.ws, &bl, os_seed(), Bad2::None, false);
    let r = verify_caught(&e.cx, &e.st, &circ, &pv.bytes);
    println!("control (honest witness, same code path, self-check off): {:?}", r);
    ok &= r.is_ok();
    for (bad, name) in [(Bad2::ZInput, "one flipped bit of z at an input slot"), (Bad2::ZCarry, "a wrong carry (one carry bit of z flipped)"), (Bad2::A, "one bit of a = A z misreported where b = 1"), (Bad2::ZeroTriple, "an all-zero triple (only the pin is violated)")] {
        let pv = prove(&e.cx, &e.st, &circ, &e.pools, &mut e.ws, &bl, os_seed(), bad, false);
        let r = verify_caught(&e.cx, &e.st, &circ, &pv.bytes);
        println!("false witness: {:<48} prover's own relations (*, R1, R2, chain, statistics, claim) {:?}; proof {} bytes -> {}", name, pv.selfchecks, pv.bytes.len(), match &r { Ok(()) => "ACCEPTED (FAILURE)".to_string(), Err(x) => format!("rejected: {x}") });
        ok &= matches!(&r, Err(x) if !x.starts_with("PANIC"));
    }
    println!("ALL FALSE WITNESSES REJECTED: {ok}");
    ok
}

// ---------------------------------------------------------------------------------------------------------------------------------
// timing harness
// ---------------------------------------------------------------------------------------------------------------------------------
fn time_e2e(runs: usize) -> bool {
    let mut e = setup();
    let tr = |v: &[F]| q4::transpose_triple(v);
    let circ = Circuit { tr: &tr, pin: q4::C0, dummy_b: q4::canonical_enabled() };
    let n = 1usize << LG;
    let sets: Vec<Vec<Compression>> = (0..2).map(|i| blocks(0xC0FFEE ^ i as u64, 4 * n)).collect();
    let warm: usize = std::env::var("Q_WARM").ok().and_then(|x| x.parse().ok()).unwrap_or(2);
    println!("threads={} m={M} sub-instances=3 x 2^{LG} blocks (2^18 tight compressions); warm-up runs {warm}; load average at start {:?}", rayon::current_num_threads(), loadavg());
    let mut ok = true;
    let names = ["TOTAL seed -> proof file      ", "witness", "randomness (coins, 21 MB salts)", "level-0 message assembly", "level-0 commitment", "  fill + top layers", "  transform", "  salted leaves + trees", "front end (without W2)", "  projection x3", "  zero-check lockstep + adapter", "  z-fold x3", "  tail (gadget, lincheck, link, claim data)", "W2 commitment", "opening", "  claims + carried kernel", "serialisation", "  link step of the tail (excl. W2 commit)"];
    let mut cols: Vec<Vec<f64>> = vec![vec![]; names.len()];
    let (mut vt, mut sizes, mut disturbed) = (vec![], vec![], 0);
    let mut od: Vec<Vec<f64>> = Vec::new();
    // ZK_IN_SEED=<u64> (Round 7 worker C): a fixed base so that every arm of an A/B session proves the SAME input sequence
    // (run i, warm-ups included, uses base + i). Unset: a fresh OS draw per run. Either way the input seed is independent of the
    // prover's randomness key.
    let in_base: Option<u64> = std::env::var("ZK_IN_SEED").ok().map(|s| s.trim().parse().expect("ZK_IN_SEED: a u64"));
    println!("ZK_OFF mode {} ({}); input seed base {:?}; shape {}: t {:?} pow {:?} K {:?} n {:?}", crate::zc::zk_off(),
        match crate::zc::zk_off() { 0 => "zero knowledge, baseline protocol", 1 => "DIAGNOSTIC, not ZK: unsalted leaves", 2 => "DIAGNOSTIC, not ZK: unsalted leaves + revealed claims", _ => "DIAGNOSTIC, not ZK: revealed claims, retuned profile" },
        in_base, e.cx.shape.name, e.cx.shape.levels.iter().map(|l| l.t).collect::<Vec<_>>(), e.cx.shape.pow_bits, e.cx.shape.levels.iter().map(|l| l.k()).collect::<Vec<_>>(), e.cx.shape.levels.iter().map(|l| l.n()).collect::<Vec<_>>());
    for run in 0..warm + runs {
        if run == warm { let b = crate::zc::touch_parked(); println!("warm-up done: {} MiB parked and touched", b >> 20); }
        let seed = os_seed();
        // The benchmark input seed is its own draw, independent of the prover's 32-byte randomness key `seed`
        // (SEC_REVIEW.md finding 1: it used to be derived from the key's first 8 bytes, so the witness was a function of 64 key
        // bits and the "uniform secret key independent of the witness" premise of the masking argument did not hold in this mode).
        let in_seed = match in_base { Some(b) => b.wrapping_add(run as u64), None => u64::from_le_bytes(os_seed()[..8].try_into().unwrap()) };
        let la = loadavg();
        let (c0, f0) = (cpu_s(), faults().0);
        // Matched boundary (ZC_MATCHED, default on): like the challenge harness, the timed span starts at a fresh 64-bit input seed,
        // expands it to the 2^18 challenge inputs (Flock's own parallel reproduction of the challenge generator: cv, message,
        // counter, block_len 64, flags 11) and ends when the proof file is published (write + rename).
        let matched = std::env::var("ZC_MATCHED").map(|v| v != "0").unwrap_or(true);
        let t = Instant::now();
        let fresh;
        let closed = std::env::var("ZC_CLOSED_INPUT").map(|v| v != "0").unwrap_or(true);
        let bl = if matched && closed { flock_prover::seed_pipe::BlockSource::closed(LG as u32 + 2, in_seed) }
            else if matched { fresh = flock_prover::seed_pipe::generate_compressions_par(LG as u32 + 2, in_seed); flock_prover::seed_pipe::BlockSource::Slice(&fresh) }
            else { flock_prover::seed_pipe::BlockSource::Slice(&sets[run % 2]) };
        let t_in = t.elapsed().as_secs_f64();
        let pv = prove_source(&e.cx, &e.st, &circ, &e.pools, &mut e.ws, bl, seed, Bad2::None, false);
        let t_pr = t.elapsed().as_secs_f64();
        if matched {
            let (tmp, fin) = ("/tmp/zook-proof.bin.tmp", "/tmp/zook-proof.bin");
            std::fs::write(tmp, &pv.bytes).and_then(|_| std::fs::rename(tmp, fin)).expect("publish proof file");
        }
        let wall = t.elapsed().as_secs_f64();
        crate::zc::um("publish (write + rename)");
        if flock_core::zook_util::on() { for (l, w, c) in flock_core::zook_util::take() { println!("UTIL {} {} {} {}", run as i64 - warm as i64 + 1, w, c, l); } }
        if std::env::var_os("ZC_STAGE_CPU").is_some() { println!("outside prove: inputs {:.2} ms, publish {:.2} ms, prove {:.2} ms (stages sum {:.2})", t_in * 1e3, (wall - t_pr) * 1e3, (t_pr - t_in) * 1e3, pv.tm.total * 1e3); }
        let (cpu, fl) = (cpu_s() - c0, faults().0 - f0);
        let v = verify(&e.cx, &e.st, &circ, &pv.bytes, Engine::Factored);
        ok &= v.res.is_ok() && pv.selfchecks.iter().all(|x| *x) && pv.mism == 0 && pv.bytes.len() < 500_000;
        if run >= warm {
            let tm = &pv.tm;
            let ratio = cpu / wall;
            let dist = ratio < 0.97 || fl > 2000;
            disturbed += dist as usize;
            for (i, x) in [wall, tm.wit, tm.rand, tm.msg, tm.commit, tm.c_fill, tm.c_ntt, tm.c_mer, tm.front, tm.f_ab, tm.f_zc, tm.f_zf, tm.f_tail, tm.w2, tm.open, tm.o_kernel, tm.ser, tm.f_link].into_iter().enumerate() { cols[i].push(x); }
            vt.push(v.t_parse + v.t_front + v.t_open); sizes.push(pv.bytes.len());
            println!("run {}: total {wall:.3} s  cpu {cpu:.3} s  cpu/wall {ratio:.3}  minor faults {fl}  load {:.1}{}  [witness {:.3} rand {:.3} msg {:.3} commit {:.3} (fill {:.3} ntt {:.3} merkle {:.3}) front {:.3} (proj {:.3} zc {:.3} zfold {:.3} tail {:.4}) W2 {:.4} opening {:.3} ser {:.4}]  proof {} B  verify {:?} {:.4} s (parse {:.4} front {:.4} opening {:.4})",
                run + 1 - warm, la[0], if dist { "  DISTURBED" } else { "" }, tm.wit, tm.rand, tm.msg, tm.commit, tm.c_fill, tm.c_ntt, tm.c_mer, tm.front, tm.f_ab, tm.f_zc, tm.f_zf, tm.f_tail, tm.w2, tm.open, tm.ser, pv.bytes.len(), v.res, v.t_parse + v.t_front + v.t_open, v.t_parse, v.t_front, v.t_open);
            for (i, (_, s)) in tm.open_detail.iter().enumerate() { if od.len() <= i { od.push(Vec::new()); } od[i].push(*s); }
            if run + 1 == warm + runs {
                println!("opening detail, median over the {} measured runs (min, max):", od[0].len());
                for (i, (nm, _)) in tm.open_detail.iter().enumerate() { let v = &od[i]; println!("     {:<70} {:.4}  ({:.4}, {:.4})", nm, med(v.clone()), v.iter().cloned().fold(f64::MAX, f64::min), v.iter().cloned().fold(0.0, f64::max)); }
            }
        }
    }
    let mn = |v: &Vec<f64>| v.iter().cloned().fold(f64::MAX, f64::min);
    let mx = |v: &Vec<f64>| v.iter().cloned().fold(0.0, f64::max);
    println!("RUNS {runs}  disturbed (cpu/wall < 0.97 or more than 2000 minor faults) {disturbed}  load average at end {:?}  peak rss {:.0} MiB", loadavg(), faults().1);
    for (i, nm) in names.iter().enumerate() { println!("  MEDIAN {:<46} {:.4} s   (min {:.4}, max {:.4})", nm, med(cols[i].clone()), mn(&cols[i]), mx(&cols[i])); }
    { let l = &cols[names.len() - 1]; println!("  T9 link step median {:.1} us (min {:.1}, max {:.1}) over {} runs", med(l.clone()) * 1e6, mn(l) * 1e6, mx(l) * 1e6, l.len()); }
    println!("  MEDIAN verifier (parse + front end + opening, factored kernel)  {:.4} s (min {:.4}, max {:.4})", med(vt.clone()), mn(&vt), mx(&vt));
    println!("  proof bytes: min {} max {}", sizes.iter().min().unwrap(), sizes.iter().max().unwrap());
    println!("  all proofs verified, all self-checks true: {ok}");
    ok
}

/// Fixed inputs and prover coins for comparing the full generic and branded paths
/// in separate processes. The optimization flag is intentionally absent from the statement.
fn canonical_vector(path: &str) -> bool {
    let mut e = setup();
    let tr = |v: &[F]| q4::transpose_triple(v);
    let circ = Circuit { tr: &tr, pin: q4::C0, dummy_b: q4::canonical_enabled() };
    let bl = blocks(0xC0FFEE, 4usize << LG);
    let pv = prove(&e.cx, &e.st, &circ, &e.pools, &mut e.ws, &bl, [0xA5; 32], Bad2::None, true);
    let r = verify_caught(&e.cx, &e.st, &circ, &pv.bytes);
    let ok = pv.selfchecks.iter().all(|x| *x) && pv.mism == 0 && r.is_ok() && pv.bytes.len() < 500_000;
    println!("canonical vector: dummy {} brand {} proof {} bytes hash {} self-checks {:?} verify {:?}",
        circ.dummy_b, q4::canonical_brand_enabled(), pv.bytes.len(), blake3::hash(&pv.bytes).to_hex(), pv.selfchecks, r);
    if ok { std::fs::write(path, &pv.bytes).expect("write deterministic verified proof"); }
    ok
}

/// Whole ranked input sequence and complete proofs agree for the two sources.
fn source_selfcheck() -> bool {
    use flock_prover::seed_pipe::{BlockSource, generate_compressions_par};
    for seed in [0, 1, 0xdeadbeef12345678, u64::MAX] {
        let materialized = generate_compressions_par(LG as u32 + 2, seed);
        let source = BlockSource::closed(LG as u32 + 2, seed);
        let pad: Compression = ([0; 8], [0; 16], 0, 0, 0);
        for (i, want) in materialized.iter().enumerate() { source.with_block(i, &pad, |got| assert_eq!(got, want)); }
        assert!(closed_inputs_match(LG as u32 + 2, seed), "closed form differs from the literal challenge generator, seed {seed:#x}");
    }
    println!("closed source equals Flock's parallel reproduction and the literal serial challenge generator on 4 full-size seeds");
    let mut e = setup();
    let tr = |v: &[F]| q4::transpose_triple(v);
    let circ = Circuit { tr: &tr, pin: q4::C0, dummy_b: q4::canonical_enabled() };
    let source = BlockSource::closed(LG as u32 + 2, 0xdeadbeef12345678);
    let materialized = source.to_vec();
    let a = prove(&e.cx, &e.st, &circ, &e.pools, &mut e.ws, &materialized, [0xA5; 32], Bad2::None, true);
    let b = prove_source(&e.cx, &e.st, &circ, &e.pools, &mut e.ws, source, [0xA5; 32], Bad2::None, true);
    assert_eq!(a.bytes, b.bytes, "source changes complete proof bytes");
    let verified = verify_caught(&e.cx, &e.st, &circ, &b.bytes).is_ok();
    println!("closed source: four full input sequences, identical {}-byte proof, verify={verified}", b.bytes.len());
    verified && a.selfchecks.iter().all(|x| *x) && b.selfchecks.iter().all(|x| *x)
}

/// The switches that run.sh exports are also this binary's own defaults: the challenge harness clears the worker environment
/// (only RAYON_NUM_THREADS and TMPDIR survive). Called first thing in main, before any thread exists.
fn set_default_env() {
    for (k, v) in [("FLOCK_WIDE_M", "30"), ("Q_SKIP_L0_COMMIT", "1"), ("RAYON_NUM_THREADS", "16"), ("Q_FRONT_THREADS", "16"), ("ZC_CANONICAL", "1"), ("ZC_COMPACT_AB", "1"),
        ("ZC_LOWER_VEC", "1"), ("ZC_SPARSE_PAR", "1"), ("ZC_DFS_BYTES", "131072"), ("ZC_PASS8", "0"), ("ZC_CLOSED_INPUT", "1"), ("ZC_AB_PARTIAL", "1"), ("ZC_AB_DIRECT", "0"),
        ("ZC_L0_MAP_TABLE", "1"), ("ZC_L0_MAP_REUSE", "1"), ("ZC_L0_FACTORED", "0")] {
        if std::env::var_os(k).is_none() { unsafe { std::env::set_var(k, v); } }
    }
}
/// The challenge's input generator, exactly as in Flock's protected wrapper (benchmark-tools/common/src/lib.rs): serial.
fn challenge_inputs(log2_size: u32, seed: u64) -> Vec<Compression> {
    struct R(u64);
    impl R {
        fn next_u32(&mut self) -> u32 {
            self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
            let mut z = self.0;
            z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
            (z ^ (z >> 31)) as u32
        }
    }
    let mut rng = R(seed ^ u64::from(log2_size).rotate_left(29));
    (0..1usize << log2_size).map(|_| {
        let cv = std::array::from_fn(|_| rng.next_u32());
        let m = std::array::from_fn(|_| rng.next_u32());
        let counter = u64::from(rng.next_u32());
        (cv, m, counter, 64, 11)
    }).collect()
}
/// True when the closed form of Flock's seed pipe (the source the `time` mode proves from and, by default, the worker) yields
/// exactly the 2^log2 inputs that the challenge generator defines for `seed`: every block is compared with the literal serial
/// generator above.
fn closed_inputs_match(log2: u32, seed: u64) -> bool {
    let want = challenge_inputs(log2, seed);
    let source = flock_prover::seed_pipe::BlockSource::closed(log2, seed);
    let pad: Compression = ([0; 8], [0; 16], 0, 0, 0);
    source.len() == want.len() && want.iter().enumerate().all(|(i, w)| source.with_block(i, &pad, |got| got == w))
}
/// Challenge-style worker with the interface of Flock's protected wrapper (benchmark-tools/worker/src/main.rs):
/// `LOG2 READY_PATH PROOF_PATH`. Setup, untimed fixed-seed warm-up proofs, ready file, decimal seed line on stdin, the 2^18
/// inputs of that seed, proof, publication by temporary file and rename. Prover randomness is a separate OS draw.
///
/// Round 7, harness-only overhead (the workload is unchanged: same inputs for the same seed, same proof system):
///  * Inputs. The timed proof reads the inputs of the seed from the closed form of Flock's seed pipe, as the `time` mode
///    does, instead of first writing all 2^18 of them serially into a fresh vector. The closed form is used only if, in this
///    process and before the ready file, it reproduced every block of the literal challenge generator (`challenge_inputs`)
///    for three full-size seeds; otherwise the worker says so and uses the serial generator. ZOOK_WORKER_INPUT=serial
///    selects the serial generator.
///  * Warm-up. Two untimed warm-up proofs instead of one (ZOOK_WORKER_WARMUPS, default 2), on the input path of the timed
///    proof. The second proof of a process still takes about 124 MiB of new memory in the zero-check tail (measured, +4.3 ms);
///    from the third proof on the prover reuses what it holds, which is the state the `time` mode measures.
fn worker(log2: u32, ready: &str, proof: &str) -> bool {
    use flock_prover::seed_pipe::BlockSource;
    const WARM_SEED: u64 = 0x00C0_FFEE_BEEF_D15C;
    assert_eq!(log2 as usize, LG + 2, "this build proves 2^18 compressions");
    let mut e = setup();
    let tr = |v: &[F]| q4::transpose_triple(v);
    let circ = Circuit { tr: &tr, pin: q4::C0, dummy_b: q4::canonical_enabled() };
    let dbg = std::env::var_os("ZOOK_WORKER_DEBUG").is_some();
    let serial = std::env::var("ZOOK_WORKER_INPUT").map(|v| v == "serial").unwrap_or(false);
    let closed = !serial && [WARM_SEED, 0, u64::MAX].iter().all(|s| closed_inputs_match(log2, *s));
    if !serial && !closed { eprintln!("[worker] the closed form does NOT reproduce the challenge generator: using the serial generator"); }
    let warmups: usize = std::env::var("ZOOK_WORKER_WARMUPS").ok().and_then(|x| x.parse().ok()).unwrap_or(2);
    let mut warm = Vec::new();
    {
        let blocks = if closed { Vec::new() } else { challenge_inputs(log2, WARM_SEED) };
        for _ in 0..warmups {
            let bl = if closed { BlockSource::closed(log2, WARM_SEED) } else { BlockSource::Slice(&blocks) };
            let (t, f0) = (Instant::now(), faults().0);
            std::hint::black_box(prove_source(&e.cx, &e.st, &circ, &e.pools, &mut e.ws, bl, os_seed(), Bad2::None, false));
            warm.push(format!("{:.2} ms, {} faults", t.elapsed().as_secs_f64() * 1e3, faults().0 - f0));
        }
    }
    if dbg {
        eprintln!("[worker] inputs: {}; {warmups} warm-up proof(s): {}; pass-2 schedule {}", if closed { "closed form, equal to the literal challenge generator on 3 full-size seeds" } else { "serial challenge generator" }, warm.join(" | "), crate::zc::p2_sched());
    }
    let _ = crate::zc::touch_parked();
    std::fs::write(ready, b"ready\n").expect("ready file");
    let mut line = String::new();
    std::io::stdin().read_line(&mut line).expect("seed line");
    let t = Instant::now();
    let f0 = if dbg { faults().0 } else { 0 };
    let seed: u64 = line.trim().parse().expect("decimal seed");
    let blocks;
    let bl = if closed { BlockSource::closed(log2, seed) } else { blocks = challenge_inputs(log2, seed); BlockSource::Slice(&blocks) };
    let t_in = t.elapsed().as_secs_f64();
    let pv = prove_source(&e.cx, &e.st, &circ, &e.pools, &mut e.ws, bl, os_seed(), Bad2::None, false);
    let t_pr = t.elapsed().as_secs_f64();
    let tmp = format!("{proof}.tmp");
    std::fs::write(&tmp, &pv.bytes).and_then(|_| std::fs::rename(&tmp, proof)).expect("publish proof file");
    if dbg {
        let t_all = t.elapsed().as_secs_f64();
        eprintln!("[worker] timed: inputs {:.2} ms, prove {:.2} ms, publish {:.2} ms, total {:.2} ms, {} faults, proof {} B; pass-2 schedule {}", t_in * 1e3, (t_pr - t_in) * 1e3, (t_all - t_pr) * 1e3, t_all * 1e3, faults().0 - f0, pv.bytes.len(), crate::zc::p2_sched());
    }
    true
}
/// Verify a proof file with this build's verifier (used by the matched harness after the timed interval).
fn verify_file(path: &str) -> bool {
    let e = setup();
    let tr = |v: &[F]| q4::transpose_triple(v);
    let circ = Circuit { tr: &tr, pin: q4::C0, dummy_b: q4::canonical_enabled() };
    let bytes = std::fs::read(path).expect("proof file");
    let v = verify(&e.cx, &e.st, &circ, &bytes, Engine::Factored);
    println!("verify-file: {} bytes, {:?}", bytes.len(), v.res);
    v.res.is_ok() && bytes.len() <= 500_000
}

fn main() {
    set_default_env();
    let a: Vec<String> = std::env::args().collect();
    // ZC_HUGE=1: transparent huge pages for every large buffer (measured: no gain on this host; default 4 KiB pages)
    if std::env::var("ZC_HUGE").map(|v| v != "1").unwrap_or(true) { flock_prover::recycle_alloc::zook_set_hugepages(false); }
    // T11: the pinned two-threads-per-core pool (flock_core topology_pool) can only be built before rayon's global pool
    // exists; the thread-count print below used to create an unpinned pool first. ZC_PIN=0 restores that order.
    if std::env::var("ZC_PIN").map(|v| v != "0").unwrap_or(true) { let _ = flock_prover::init_perf_thread_pool(); }
    println!("global_threads={} front_threads={}", rayon::current_num_threads(), std::env::var("Q_FRONT_THREADS").unwrap_or_else(|_| rayon::current_num_threads().to_string()));
    println!("ZK_OFF={} (0 = zero knowledge, the protocol; 1..3 = diagnostic builds without zero knowledge, X86_FULL/ZK_OFF.md)", crate::zc::zk_off());
    // Flock's wrapper interface: three positional arguments LOG2 READY_PATH PROOF_PATH
    let positional = a.len() == 4 && a[1].parse::<u32>().is_ok();
    let mode = if positional { "worker" } else { a.get(1).map(|s| s.as_str()).unwrap_or("test") };
    assert!(std::env::var_os("Q_SKIP_L0_COMMIT").is_some() && crate::zc::ranked_m(M), "set FLOCK_WIDE_M=30 Q_SKIP_L0_COMMIT=1");
    let _ = flock_prover::init_perf_thread_pool();
    println!("T11: pinned topology pool built: {}; ZC_P2_SPLIT {}", flock_core::ranked_pool_built(), crate::zc::p2_split_enabled());
    let ok = match mode {
        "partial-test" => { q4::partial_ab_selfcheck(); true },
        "source-test" => source_selfcheck(),
        "map-test" => { qopen_fold::l0_map_reuse_selfcheck(); true },
        "sparse-test" => { qopen_code::sparse_basis_selfcheck(); true },
        "test" => test(),
        "false" => false_witness(),
        "canonical-vector" => canonical_vector(a.get(2).expect("canonical-vector requires an output path")),
        "time" => time_e2e(a.get(2).and_then(|x| x.parse().ok()).unwrap_or(7)),
        "worker" => worker(a[1].parse().unwrap(), &a[2], &a[3]),
        "verify-file" => verify_file(a.get(2).expect("verify-file requires a path")),
        _ => panic!("mode: test | false | time <runs> | canonical-vector <path>"),
    };
    println!("RESULT {mode}: {}", if ok { "PASS" } else { "FAIL" });
    if !ok { std::process::exit(1); }
}
