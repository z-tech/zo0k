// SCRATCH harness (not part of the pinned checkout). Usage:
//   flock_cmp <log2_blocks> <fast|secure> <runs> <merkle:blake3|sha256> <fs:blake3|sha256>
use flock_prover::challenger::FsChallenger;
use flock_prover::hash::HashKind;
use flock_prover::pcs::ligerito::LigeritoProfile;
use flock_prover::r1cs_hashes::blake3::{Blake3Setup, Compression};
use std::hint::black_box;
use std::time::Instant;
unsafe extern "C" { fn clock_gettime(clk: i32, ts: *mut [i64;2]) -> i32; }
fn cpu_s() -> f64 { let mut t=[0i64;2]; unsafe{clock_gettime(12,&mut t);} t[0] as f64 + t[1] as f64*1e-9 }

struct Rng(u64);
impl Rng {
    fn next_u32(&mut self) -> u32 {
        self.0 = self.0.wrapping_add(0x9E3779B97F4A7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58476D1CE4E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D049BB133111EB);
        (z ^ (z >> 31)) as u32
    }
}
fn blocks(seed: u64, n: usize) -> Vec<Compression> {
    let mut r = Rng(seed);
    (0..n).map(|_| {
        let cv: [u32; 8] = std::array::from_fn(|_| r.next_u32());
        let m: [u32; 16] = std::array::from_fn(|_| r.next_u32());
        (cv, m, r.next_u32() as u64, 64u32, 11u32)
    }).collect()
}
fn med(mut v: Vec<f64>) -> f64 { v.sort_by(f64::total_cmp); let n=v.len(); if n%2==1 {v[n/2]} else {(v[n/2-1]+v[n/2])/2.0} }
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let lg: u32 = a[1].parse().unwrap();
    let prof = match a[2].as_str() { "fast" => LigeritoProfile::Fast, "secure" => LigeritoProfile::Secure, _ => panic!() };
    let runs: usize = a[3].parse().unwrap();
    let mh = HashKind::parse(&a[4]).unwrap();
    let fh = HashKind::parse(&a[5]).unwrap();
    let _ = flock_prover::init_perf_thread_pool();
    let n = 1usize << lg;
    let t = Instant::now();
    let mut setup = Blake3Setup::with_profile(n, prof);
    setup.pcs_params.merkle_hash = mh;
    if let Ok(u) = std::env::var("STEP1_USEFUL") { setup.r1cs.useful_bits = u.parse().unwrap(); println!("STEP1_USEFUL override: useful_bits={}", setup.r1cs.useful_bits); }
    println!("setup_s={:.3} m={} profile={:?} log_inv_rate={} merkle={} fs={} threads={}", t.elapsed().as_secs_f64(), setup.m(), prof, setup.pcs_params.log_inv_rate, mh, fh, rayon::current_num_threads());
    let fs = || FsChallenger::with_hash(b"flock-bench-v0", fh);
    let sets: Vec<Vec<Compression>> = (0..=runs as u64 + 1).map(|r| blocks(0xC0FFEE ^ r, n)).collect();
    // one warm-up
    { let mut c = fs(); let (p,_,_) = setup.prove_fast(&sets[0], &mut c); black_box(&p); }
    let mut tot = vec![]; let mut cpus = vec![];
    for r in 0..runs {
        eprintln!("##RUN {r}");
        flock_core::tmark::reset();
        let mut c = fs();
        let c0 = cpu_s();
        let t = Instant::now();
        let (p,_,_) = setup.prove_fast(&sets[r+1], &mut c);
        let e = t.elapsed().as_secs_f64();
        flock_core::tmark::dump();
        let cc = cpu_s()-c0;
        black_box(&p); tot.push(e); cpus.push(cc);
        println!("prove_fast run {r}: wall {:.4} s  process-cpu {:.4} s  ratio {:.2}", e, cc, cc/e);
    }
    println!("MEDIAN prove_fast_s={:.4} cpu_s={:.4}", med(tot.clone()), med(cpus.clone()));
    // verify, serialization, size
    eprintln!("##END");
    let mut c = fs();
    let (proof, commitment, _) = setup.prove_fast(&sets[0], &mut c);
    let mut vt = vec![]; 
    for _ in 0..runs { let mut cv = fs(); let t = Instant::now(); setup.verify(&commitment, &proof, &mut cv).expect("verify"); vt.push(t.elapsed().as_secs_f64()); }
    println!("MEDIAN verify_s={:.4}", med(vt));
    let bundle = flock_prover::proof_io::R1csProofBundleLigerito { commitment, proof };
    let mut st = vec![]; let mut sz = 0;
    for _ in 0..runs { let t = Instant::now(); let b = bundle.to_bytes(); st.push(t.elapsed().as_secs_f64()); sz = b.len(); black_box(&b); }
    println!("MEDIAN serialize_s={:.5} proof_bytes={}", med(st), sz);
    // phase breakdown (prove_fast_timed path)
    let (mut w, mut cm, mut z, mut l, mut o, mut tt) = (vec![],vec![],vec![],vec![],vec![],vec![]);
    {   let mut c = fs(); let _ = black_box(setup.prove_fast_timed(&sets[0], &mut c)); } // warm timed path
    for r in 0..runs.min(3) {
        let mut c = fs();
        let t0 = Instant::now();
        let (_p,_c,_cl,tm) = setup.prove_fast_timed(&sets[r+1], &mut c);
        tt.push(t0.elapsed().as_secs_f64());
        w.push(tm.witness_s); cm.push(tm.commit_s); z.push(tm.zerocheck_s); l.push(tm.lincheck_s); o.push(tm.open_s);
    }
    println!("TIMED-PATH MEDIANS total={:.4} witness={:.4} commit={:.4} zerocheck={:.4} lincheck={:.4} open={:.4}", med(tt),med(w),med(cm),med(z),med(l),med(o));
}
