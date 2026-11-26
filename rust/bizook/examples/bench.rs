//! Full-size benchmark: the credential's binary domain shape (80,724 cells,
//! 138 triples of which 120 squarings, 64 subfield members). One thread.
//! Usage: bench [trials] (default 5; medians are reported).
use bizook3::field::{as_bytes, dot, F128};
use bizook3::protocol::{commit, security_bits, verify, Layout, Triple};
use bizook3::sha::Rng;
use std::time::Instant;

fn median(mut v: Vec<f64>) -> f64 {
    v.sort_by(|a, b| a.partial_cmp(b).unwrap());
    v[v.len() / 2]
}
fn main() {
    let trials: usize = std::env::args()
        .nth(1)
        .map_or(5, |s| s.parse().expect("trial count"));
    let n = 80_724usize;
    let mut rng = Rng::from_seed([42; 32]);
    let mut w = rng.fields(n);
    let mut triples = Vec::new();
    for k in 0..120u32 {
        let (a, o) = (2 * k, 2 * k + 1);
        w[o as usize] = w[a as usize].square();
        triples.push(Triple {
            left: a,
            right: a,
            output: o,
        });
    }
    for k in 0..18u32 {
        let (l, r, o) = (240 + 3 * k, 241 + 3 * k, 242 + 3 * k);
        w[o as usize] = w[l as usize] * w[r as usize];
        triples.push(Triple {
            left: l,
            right: r,
            output: o,
        });
    }
    let members: Vec<u32> = (0..64u32).map(|k| 1000 + 97 * k).collect();
    let norm: u128 = (0..8).map(|k| 1u128 << (16 * k)).sum();
    for &m in &members {
        w[m as usize] = rng.field().pow(norm);
    }
    let form = rng.fields(n);
    let target = dot(&form, &w);
    let sec = security_bits();
    let lay = Layout::new(n, &triples, &members, sec).unwrap();
    println!(
        "backend: {}",
        if cfg!(all(
            target_arch = "aarch64",
            target_feature = "aes",
            target_feature = "sha2"
        )) {
            "aarch64 PMULL + SHA-2 instructions"
        } else {
            "portable"
        }
    );
    println!(
        "statement: n={n} triples={} (squarings {}, general {}) members={} target_bits={sec}",
        triples.len(),
        triples.iter().filter(|t| t.left == t.right).count(),
        lay.general.len(),
        members.len()
    );
    println!("stage 0: columns=16 (8 witness + 8 mask) L0={} P0={} coefficients/column={} D0=2^{}={} rate={:.5} queries t0={}", lay.l0, lay.p0, lay.m0, lay.d0, 1usize << lay.d0, lay.m0 as f64 / (1u64 << lay.d0) as f64, lay.t0);
    println!(
        "stage 1: columns=16 L1={} D1=2^{}={} rate={:.5} queries t1={}",
        lay.l1,
        lay.d1,
        1usize << lay.d1,
        lay.l1 as f64 / (1u64 << lay.d1) as f64,
        lay.t1
    );
    let (mut cs, mut ps, mut vs) = (Vec::new(), Vec::new(), Vec::new());
    let mut bytes = 0;
    let mut previous: Vec<u8> = Vec::new();
    for trial in 0..trials + 1 {
        let start = Instant::now();
        let mut c = commit(&w, &triples, &members).unwrap();
        let commit_ms = start.elapsed().as_secs_f64() * 1e3;
        let root = c.root();
        let start = Instant::now();
        let proof = c.prove(&form, target, b"bench").unwrap();
        let prove_ms = start.elapsed().as_secs_f64() * 1e3;
        let start = Instant::now();
        let ok = verify(
            n, &triples, &members, &root, &form, target, b"bench", &proof,
        );
        let verify_ms = start.elapsed().as_secs_f64() * 1e3;
        assert!(ok, "proof rejected");
        assert!(proof != previous, "proof randomness reused");
        assert!(!verify(
            n,
            &triples,
            &members,
            &root,
            &form,
            target + F128::ONE,
            b"bench",
            &proof
        ));
        bytes = proof.len();
        println!("trial={trial}{} commit_ms={commit_ms:.3} prove_ms={prove_ms:.3} verify_ms={verify_ms:.3} bytes={bytes}", if trial == 0 { " (warmup)" } else { "" });
        if trial > 0 {
            cs.push(commit_ms);
            ps.push(prove_ms);
            vs.push(verify_ms);
        }
        previous = proof;
    }
    let (c, p, v) = (median(cs), median(ps), median(vs));
    println!("MEDIAN trials={trials} commit_ms={c:.3} prove_ms={p:.3} commit_prove_ms={:.3} verify_ms={v:.3} proof_bytes={bytes}", c + p);
    println!("proof sections:");
    for (name, len) in lay.sections() {
        println!("  {name:<22} {len:>8}");
    }
    assert_eq!(bytes, lay.proof_len());
    let _ = as_bytes(&w);
}
