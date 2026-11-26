//! Full-size native-q probe: prints the derived configuration and times commit/prove/verify.
use std::time::Instant;
use ark_ff::{AdditiveGroup, Field};
use whir::{mldsa_bridge::Setup, mldsa_q6::{from_coordinates, Q, Q6}};
fn main() {
    let args: Vec<String> = std::env::args().collect();
    let security: u32 = args.get(1).map_or(80, |s| s.parse().unwrap());
    let iters: usize = args.get(2).map_or(3, |s| s.parse().unwrap());
    let n = 41312usize;
    let triples: Vec<[usize; 3]> = (0..18).map(|i| [3 * i, 3 * i + 1, 3 * i + 2]).collect();
    let members: Vec<usize> = (100..136).collect();
    let t0 = Instant::now();
    let s = Setup::new(n, triples.clone(), members.clone(), security).unwrap();
    println!("setup_ms={:.3} size={}", t0.elapsed().as_secs_f64() * 1e3, s.size);
    if std::env::var("PRINT_CONFIG").is_ok() {
        println!("{:#?}", s.config);
    }
    let mut seed = 0x1234_5678_9abc_def1u64;
    let mut next = || { seed ^= seed << 13; seed ^= seed >> 7; seed ^= seed << 17; seed % 8380417 };
    let mut w: Vec<Q6> = (0..n).map(|_| from_coordinates(std::array::from_fn(|_| Q::from(next())))).collect();
    for t in &triples { w[t[2]] = w[t[0]] * w[t[1]]; }
    for &m in &members { w[m] = Q6::from(next()); }
    let a: Vec<Q6> = (0..n).map(|_| from_coordinates(std::array::from_fn(|_| Q::from(next())))).collect();
    let b: Q6 = a.iter().zip(&w).map(|(x, y)| *x * y).sum();
    let mut cs = Vec::new(); let mut ps = Vec::new(); let mut vs = Vec::new(); let mut bytes = 0;
    for it in 0..iters + 1 {
        let t = Instant::now();
        let (state, token) = s.commit(&w, &[1; 32]).unwrap();
        let c = t.elapsed().as_secs_f64() * 1e3;
        let t = Instant::now();
        let proof = s.prove(state, &[2; 32], &a, b).unwrap();
        let p = t.elapsed().as_secs_f64() * 1e3;
        let t = Instant::now();
        assert!(s.verify(&[1; 32], &token, &[2; 32], &a, b, &proof));
        let v = t.elapsed().as_secs_f64() * 1e3;
        bytes = proof.narg_string.len() + proof.hints.len();
        println!("iter={it} commit_ms={c:.3} prove_ms={p:.3} verify_ms={v:.3} narg={} hints={} bytes={bytes}", proof.narg_string.len(), proof.hints.len());
        if it > 0 { cs.push(c); ps.push(p); vs.push(v); }
    }
    let med = |v: &mut Vec<f64>| { v.sort_by(|a, b| a.partial_cmp(b).unwrap()); v[v.len() / 2] };
    println!("MEDIAN security={security} commit_ms={:.3} prove_ms={:.3} verify_ms={:.3} bytes={bytes}", med(&mut cs), med(&mut ps), med(&mut vs));
    let _ = Q6::ZERO; let _ = Q6::ONE;
}
