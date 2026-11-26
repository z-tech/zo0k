// SCRATCH (bizook-3b): Design Q front end on ONE transcript.
// The three sub-instances (2^16 Flock-shaped blocks each, m = 30) run Flock's own round-1 projection, zero-check and lincheck
// (`prove_fast_core`, per-instance commitment switched off) in LOCKSTEP: every verifier challenge is drawn once, after all three
// instances have sent their messages for that round, and handed to all three. This is how the prover computes the zero-check of
// the single padded instance (2^18 blocks, last quarter zero) at three quarters of the cost.
// Mechanism: each instance runs on its own one-thread rayon pool; a baton lets exactly one of them run at a time, so the timing is
// single-threaded. NOT a prover: stand-in circuit (three independent Flock instances), no masks, no opening, no verifier.
// Modes:
//   trace          one instance, print the transcript operations it performs
//   seq  <runs>    three instances one after the other on one transcript, main thread (as q_bench)
//   seqp <runs>    the same inside a one-thread pool
//   lock <runs>    lockstep, shared challenges
//   check          lockstep once, then each instance alone against the recorded challenges; the prover messages must be identical
// env: FLOCK_WIDE_M=30 Q_SKIP_L0_COMMIT=1 plus the single-thread kill switches (raw/env1t.sh)
use flock_core::field::F128;
use flock_core::hash::HashKind;
use flock_prover::challenger::{Challenger, FsChallenger};
use flock_prover::pcs::ligerito::LigeritoProfile;
use flock_prover::r1cs_hashes::blake3::{Blake3Setup, Compression, generate_witness_with_ab_packed_and_lincheck};
use std::hint::black_box;
use std::sync::{Arc, Condvar, Mutex};
use std::time::Instant;

const LG: usize = 16;
unsafe extern "C" {
    fn clock_gettime(clk: i32, ts: *mut [i64; 2]) -> i32;
    fn pthread_set_qos_class_self_np(qos_class: u32, relative_priority: i32) -> i32;
    fn getrusage(who: i32, ru: *mut [i64; 18]) -> i32;
}
/// (minor page faults, peak resident MiB) of the process so far
fn faults() -> (i64, f64) { let mut r = [0i64; 18]; unsafe { getrusage(0, &mut r); } (r[8], r[4] as f64 / 1048576.0) }
fn cpu_s() -> f64 { let mut t = [0i64; 2]; unsafe { clock_gettime(12, &mut t); } t[0] as f64 + t[1] as f64 * 1e-9 }
struct Rng(u64);
impl Rng { fn next_u32(&mut self) -> u32 { self.0 = self.0.wrapping_add(0x9E3779B97F4A7C15); let mut z = self.0; z = (z ^ (z >> 30)).wrapping_mul(0xBF58476D1CE4E5B9); z = (z ^ (z >> 27)).wrapping_mul(0x94D049BB133111EB); (z ^ (z >> 31)) as u32 } }
fn blocks(seed: u64, n: usize) -> Vec<Compression> {
    let mut r = Rng(seed);
    (0..n).map(|_| { let cv: [u32; 8] = std::array::from_fn(|_| r.next_u32()); let m: [u32; 16] = std::array::from_fn(|_| r.next_u32()); (cv, m, r.next_u32() as u64, 64u32, 11u32) }).collect()
}
fn med(mut v: Vec<f64>) -> f64 { v.sort_by(f64::total_cmp); v[v.len() / 2] }

#[derive(Clone, PartialEq, Debug)]
enum Obs { Label(Vec<u8>), F(F128), Slice(Vec<F128>), Bytes(Vec<u8>) }
#[derive(Clone, PartialEq, Debug)]
enum Req { One, Many(usize), Grind(u32) }
fn absorb(fs: &mut FsChallenger, o: &Obs) {
    match o { Obs::Label(l) => fs.observe_label(l), Obs::F(v) => fs.observe_f128(*v), Obs::Slice(v) => fs.observe_f128_slice(v), Obs::Bytes(b) => fs.observe_bytes(b) }
}
fn answer(fs: &mut FsChallenger, r: &Req) -> (Vec<F128>, u64) {
    match r { Req::One => (vec![fs.sample_f128()], 0), Req::Many(n) => (fs.sample_f128_vec(*n), 0), Req::Grind(b) => (vec![], fs.grind_pow(*b)) }
}

// ---- trace: what one instance does to the transcript -------------------------------------------------------------------------
struct Trace { fs: FsChallenger, ops: Vec<String> }
impl Challenger for Trace {
    fn observe_label(&mut self, l: &[u8]) { self.ops.push(format!("label {:?}", String::from_utf8_lossy(l))); self.fs.observe_label(l) }
    fn observe_f128(&mut self, v: F128) { self.ops.push("obs 1".into()); self.fs.observe_f128(v) }
    fn observe_f128_slice(&mut self, v: &[F128]) { self.ops.push(format!("obs {}", v.len())); self.fs.observe_f128_slice(v) }
    fn observe_bytes(&mut self, b: &[u8]) { self.ops.push(format!("bytes {}", b.len())); self.fs.observe_bytes(b) }
    fn sample_f128(&mut self) -> F128 { self.ops.push("SAMPLE 1".into()); self.fs.sample_f128() }
    fn sample_f128_vec(&mut self, n: usize) -> Vec<F128> { self.ops.push(format!("SAMPLE vec {n}")); self.fs.sample_f128_vec(n) }
    fn grind_pow(&mut self, bits: u32) -> u64 { self.ops.push(format!("GRIND {bits}")); self.fs.grind_pow(bits) }
}

// ---- lockstep hub ------------------------------------------------------------------------------------------------------------
struct St {
    turn: usize,
    pend: [Vec<Obs>; 3],
    want: [Option<Req>; 3],
    reply: [Option<(Vec<F128>, u64)>; 3],
    done: [bool; 3],
    fs: FsChallenger,
    resolves: usize,
    mismatches: usize,
    keep: bool,
    record: Vec<(Req, Vec<F128>, u64)>,
    logs: [Vec<Obs>; 3],
}
struct Hub { st: Mutex<St>, cv: Condvar }
impl Hub {
    fn new(fs: FsChallenger, keep: bool) -> Self {
        Hub { st: Mutex::new(St { turn: 0, pend: Default::default(), want: Default::default(), reply: Default::default(), done: [false; 3], fs, resolves: 0, mismatches: 0, keep, record: vec![], logs: Default::default() }), cv: Condvar::new() }
    }
    fn enter(&self, id: usize) { let mut g = self.st.lock().unwrap(); while g.turn != id { g = self.cv.wait(g).unwrap(); } }
    /// Hand the baton on. Caller `id` cannot continue (it waits for a challenge, or it is done).
    fn advance(g: &mut St) {
        let from = if g.turn < 3 { g.turn } else { 0 };
        for d in 1..=3 { let j = (from + d) % 3; if !g.done[j] && g.want[j].is_none() && g.reply[j].is_none() { g.turn = j; return; } }
        // an instance that already holds its reply but has not resumed yet goes first
        for j in 0..3 { if !g.done[j] && g.reply[j].is_some() { g.turn = j; return; } }
        let live: Vec<usize> = (0..3).filter(|&j| !g.done[j]).collect();
        // every live instance waits for a challenge (or all are done): absorb this round's messages, instance by instance
        for j in 0..3 { let ops = std::mem::take(&mut g.pend[j]); for o in &ops { absorb(&mut g.fs, o); } }
        if live.is_empty() { g.turn = usize::MAX; return; }
        let req = g.want[live[0]].clone().unwrap();
        for &j in &live { if g.want[j].as_ref() != Some(&req) { g.mismatches += 1; } }
        let ans = answer(&mut g.fs, &req);
        if g.keep { g.record.push((req.clone(), ans.0.clone(), ans.1)); }
        for &j in &live { g.reply[j] = Some(ans.clone()); g.want[j] = None; }
        g.resolves += 1;
        g.turn = live[0];
    }
    fn observe(&self, id: usize, o: Obs) {
        let mut g = self.st.lock().unwrap();
        debug_assert_eq!(g.turn, id);
        if g.keep { g.logs[id].push(o.clone()); }
        g.pend[id].push(o);
    }
    fn request(&self, id: usize, r: Req) -> (Vec<F128>, u64) {
        let mut g = self.st.lock().unwrap();
        g.want[id] = Some(r);
        Self::advance(&mut g);
        self.cv.notify_all();
        while !(g.turn == id && g.reply[id].is_some()) { g = self.cv.wait(g).unwrap(); }
        g.reply[id].take().unwrap()
    }
    fn finish(&self, id: usize) {
        let mut g = self.st.lock().unwrap();
        g.done[id] = true;
        Self::advance(&mut g);
        self.cv.notify_all();
    }
}
struct LockCh { id: usize, hub: Arc<Hub> }
impl Challenger for LockCh {
    fn observe_label(&mut self, l: &[u8]) { self.hub.observe(self.id, Obs::Label(l.to_vec())) }
    fn observe_f128(&mut self, v: F128) { self.hub.observe(self.id, Obs::F(v)) }
    fn observe_f128_slice(&mut self, v: &[F128]) { self.hub.observe(self.id, Obs::Slice(v.to_vec())) }
    fn observe_bytes(&mut self, b: &[u8]) { self.hub.observe(self.id, Obs::Bytes(b.to_vec())) }
    fn sample_f128(&mut self) -> F128 { self.hub.request(self.id, Req::One).0[0] }
    fn sample_f128_vec(&mut self, n: usize) -> Vec<F128> { self.hub.request(self.id, Req::Many(n)).0 }
    fn grind_pow(&mut self, bits: u32) -> u64 { self.hub.request(self.id, Req::Grind(bits)).1 }
}
// ---- replay: one instance alone against recorded challenges -----------------------------------------------------------------
struct Replay { rec: Vec<(Req, Vec<F128>, u64)>, pos: usize, log: Vec<Obs> }
impl Replay { fn next(&mut self, r: Req) -> (Vec<F128>, u64) { let e = &self.rec[self.pos]; assert_eq!(e.0, r, "request {} differs", self.pos); self.pos += 1; (e.1.clone(), e.2) } }
impl Challenger for Replay {
    fn observe_label(&mut self, l: &[u8]) { self.log.push(Obs::Label(l.to_vec())) }
    fn observe_f128(&mut self, v: F128) { self.log.push(Obs::F(v)) }
    fn observe_f128_slice(&mut self, v: &[F128]) { self.log.push(Obs::Slice(v.to_vec())) }
    fn observe_bytes(&mut self, b: &[u8]) { self.log.push(Obs::Bytes(b.to_vec())) }
    fn sample_f128(&mut self) -> F128 { self.next(Req::One).0[0] }
    fn sample_f128_vec(&mut self, n: usize) -> Vec<F128> { self.next(Req::Many(n)).0 }
    fn grind_pow(&mut self, bits: u32) -> u64 { self.next(Req::Grind(bits)).1 }
}

/// End of one front end. `prove_fast_core` hands the packed witness back inside the result (Flock's opening consumes it and
/// recycles it); nothing here opens, so return it to the scratch pool of the calling thread instead of unmapping 256 MiB
/// that the next witness generation then has to map and fault again. Q_NO_RECYCLE=1 restores the plain drop.
fn retire(mut core: flock_prover::prover::ProveCore) {
    if std::env::var_os("Q_NO_RECYCLE").is_none() { flock_core::scratch::give_f128(std::mem::take(&mut core.z_packed)); }
    drop(core);
}
type Wit = (Vec<F128>, Vec<F128>, Vec<F128>, Vec<u8>);
/// One-thread pool for sub-instance `i`.
fn pool1(i: usize, arenas: bool) -> rayon::ThreadPool {
    rayon::ThreadPoolBuilder::new().num_threads(1).start_handler(move |_| { unsafe { let _ = pthread_set_qos_class_self_np(0x21, 0); } if arenas { flock_core::scratch::set_thread_arena(i + 1); } }).build().unwrap()
}
fn lockstep(setup: &Blake3Setup, pools: &[rayon::ThreadPool], wit: Vec<Wit>, keep: bool) -> Arc<Hub> {
    let mut fs = FsChallenger::with_hash(b"q-lock-v0", HashKind::Blake3);
    fs.observe_label(b"three sub-instances, one transcript");
    let hub = Arc::new(Hub::new(fs, keep));
    std::thread::scope(|sc| {
        for (i, w) in wit.into_iter().enumerate() {
            let hub = hub.clone();
            let pool = &pools[i];
            sc.spawn(move || {
                pool.install(|| {
                    hub.enter(i);
                    let (z, a_p, b_p, stripe) = w;
                    let mut ch = LockCh { id: i, hub: hub.clone() };
                    let core = flock_prover::prover::prove_fast_core(&setup.r1cs, &setup.pcs_params, z, a_p, b_p, stripe, setup.lincheck_circuit(), &mut ch);
                    hub.finish(i);
                    black_box(&core);
                    retire(core);
                })
            });
        }
    });
    hub
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let mode = a.get(1).map(|s| s.as_str()).unwrap_or("trace");
    let runs: usize = a.get(2).and_then(|x| x.parse().ok()).unwrap_or(5);
    assert!(std::env::var_os("Q_SKIP_L0_COMMIT").is_some(), "set Q_SKIP_L0_COMMIT=1");
    let _ = flock_prover::init_perf_thread_pool();
    let n = 1usize << LG;
    let mut setup = Blake3Setup::with_profile(n, LigeritoProfile::Secure);
    setup.pcs_params.merkle_hash = HashKind::Blake3;
    println!("m={} threads={} mode={mode}", setup.m(), rayon::current_num_threads());
    // Per-instance scratch arenas (lock/check only; Q_NO_ARENA=1 restores the shared pool): the witness of sub-instance s is
    // generated with arena s+1 selected on the main thread, and its front end runs on a pool thread that selected the same arena.
    let arenas = matches!(mode, "lock" | "check") && std::env::var_os("Q_NO_ARENA").is_none();
    // The setup pre-warms the shared pool for ONE instance (1.4 GiB at m = 30). With arenas nothing would ever take those
    // buffers, so release them; each arena is filled and pre-faulted by the untimed warm-up runs instead.
    if arenas { flock_core::scratch::clear(); }
    let gen3 = |run: usize| -> Vec<Wit> { (0..3).map(|s| {
        let prev = if arenas { flock_core::scratch::set_thread_arena(s + 1) } else { 0 };
        let w = generate_witness_with_ab_packed_and_lincheck(&blocks(0xC0FFEE ^ (3 * run + s) as u64, n), LG);
        if arenas { flock_core::scratch::set_thread_arena(prev); }
        w
    }).collect() };
    let pools: Vec<rayon::ThreadPool> = (0..3).map(|i| pool1(i, arenas)).collect();
    match mode {
        "trace" => {
            let mut w = gen3(0);
            let (z, a_p, b_p, stripe) = w.remove(0);
            let mut ch = Trace { fs: FsChallenger::with_hash(b"q-lock-v0", HashKind::Blake3), ops: vec![] };
            let core = flock_prover::prover::prove_fast_core(&setup.r1cs, &setup.pcs_params, z, a_p, b_p, stripe, setup.lincheck_circuit(), &mut ch);
            black_box(&core);
            // run-length print
            let mut i = 0;
            while i < ch.ops.len() { let mut j = i; while j < ch.ops.len() && ch.ops[j] == ch.ops[i] { j += 1; } println!("{:4} x {}", j - i, ch.ops[i]); i = j; }
            println!("total ops {} samples {}", ch.ops.len(), ch.ops.iter().filter(|o| o.starts_with("SAMPLE") || o.starts_with("GRIND")).count());
        }
        "seq" | "seqp" | "lock" => {
            let (mut tf, mut tc) = (vec![], vec![]);
            // Untimed warm-up: WARM full runs (default 2), then every page of every parked scratch buffer is faulted in.
            // Blocks of 16 KiB and more that are not pool buffers go through Flock's recycling allocator, as in Flock's own prove.
            let warm: usize = std::env::var("Q_WARM").ok().and_then(|x| x.parse().ok()).unwrap_or(2);
            if std::env::var_os("Q_NO_RECYCLE").is_none() { flock_prover::recycle_alloc::open_classes(); }
            for run in 0..warm + runs {
                let wit = gen3(run);
                if run == warm && std::env::var_os("Q_NO_TOUCH").is_none() { let b = flock_core::scratch::touch_parked(); println!("warm-up done: {} MiB parked and touched", b >> 20); }
                let c0 = cpu_s();
                let f0 = faults().0;
                let t = Instant::now();
                let extra;
                if mode == "lock" {
                    let hub = lockstep(&setup, &pools, wit, false);
                    let g = hub.st.lock().unwrap();
                    extra = format!("resolves {} mismatches {}", g.resolves, g.mismatches);
                } else {
                    let body = |wit: Vec<Wit>| {
                        let mut ch = FsChallenger::with_hash(b"q-lock-v0", HashKind::Blake3);
                        ch.observe_label(b"three sub-instances, one transcript");
                        for (z, a_p, b_p, stripe) in wit {
                            let core = flock_prover::prover::prove_fast_core(&setup.r1cs, &setup.pcs_params, z, a_p, b_p, stripe, setup.lincheck_circuit(), &mut ch);
                            black_box(&core);
                            retire(core);
                        }
                    };
                    if mode == "seqp" { pools[0].install(|| body(wit)); } else { body(wit); }
                    extra = String::new();
                }
                let f = t.elapsed().as_secs_f64();
                let cc = cpu_s() - c0;
                let (f1, rss) = faults();
                if run >= warm { tf.push(f); tc.push(cc); println!("run {}: front x3 {f:.3} s  cpu {cc:.3} ratio {:.2}  minor faults {} peak rss {rss:.0} MiB  {extra}", run + 1 - warm, cc / f, f1 - f0); }
            }
            println!("MEDIAN {mode} front x3 {:.3} s (cpu {:.3})  MIN {:.3}", med(tf.clone()), med(tc), tf.iter().cloned().fold(f64::MAX, f64::min));
        }
        "check" => {
            let hub = lockstep(&setup, &pools, gen3(0), true);
            let (rec, logs, resolves, mism) = { let mut g = hub.st.lock().unwrap(); (std::mem::take(&mut g.record), std::mem::take(&mut g.logs), g.resolves, g.mismatches) };
            println!("lockstep: {resolves} shared challenges, {mism} request mismatches, messages per instance {:?}", logs.iter().map(|l| l.len()).collect::<Vec<_>>());
            let wit = gen3(0);
            let mut all_ok = true;
            for (i, (z, a_p, b_p, stripe)) in wit.into_iter().enumerate() {
                let mut ch = Replay { rec: rec.clone(), pos: 0, log: vec![] };
                let core = flock_prover::prover::prove_fast_core(&setup.r1cs, &setup.pcs_params, z, a_p, b_p, stripe, setup.lincheck_circuit(), &mut ch);
                black_box(&core);
                let same = ch.log == logs[i];
                let first_diff = ch.log.iter().zip(logs[i].iter()).position(|(x, y)| x != y);
                println!("instance {i}: alone {} messages, lockstep {} messages, requests used {}/{}, identical: {same} (first difference at {:?})", ch.log.len(), logs[i].len(), ch.pos, rec.len(), first_diff);
                all_ok &= same;
            }
            println!("CHECK {}", if all_ok && mism == 0 { "PASS: lockstep messages equal the single-instance messages under the same challenges" } else { "FAIL" });
        }
        _ => panic!("mode"),
    }
}
