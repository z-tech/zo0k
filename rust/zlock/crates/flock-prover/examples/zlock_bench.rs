//! Native Flock versus its experimental ZK extension on the same packed
//! BLAKE3 compression witness. Uses real Fiat–Shamir on both paths.
//!
//! cargo run --release -p flock-prover --example zlock_bench -- [blocks=64] [repeats=3] [threads=1]
//! Setup and witness generation are reported separately. Both provers use
//! the fused witness generator and native block-major folding kernels.
use flock_prover::{
    challenger::FsChallenger,
    hash::HashKind,
    pcs::ligerito::LigeritoProfile,
    prover,
    r1cs_hashes::blake3::{
        BLAKE3_IV, Blake3Setup, Compression, generate_witness_with_ab_packed_and_lincheck,
    },
    zk,
};
use std::{error::Error, time::Instant};

#[derive(Clone, Copy)]
struct Measurement {
    prove_ms: f64,
    verify_ms: f64,
    bytes: usize,
}

fn median(values: impl Iterator<Item = f64>) -> f64 {
    let mut values: Vec<_> = values.collect();
    values.sort_by(f64::total_cmp);
    let n = values.len();
    if n % 2 == 1 {
        values[n / 2]
    } else {
        (values[n / 2 - 1] + values[n / 2]) * 0.5
    }
}

fn run(
    block_count: usize,
    repeats: usize,
    threads: usize,
) -> Result<(), Box<dyn Error + Send + Sync>> {
    let start = Instant::now();
    // The pinned native Secure profile starts at m22. Pad both systems to
    // that same registered shape; actual and padded counts are printed.
    let mut setup = Blake3Setup::with_profile(block_count.max(256), LigeritoProfile::Secure);
    setup.pcs_params.merkle_hash = HashKind::Blake3;
    // Validate profile support before proving; tiny native configurations may
    // not have enough codeword positions for the secure query budget.
    setup
        .pcs_params
        .ligerito_prover_config()
        .map_err(std::io::Error::other)?;
    let setup_ms = start.elapsed().as_secs_f64() * 1000.0;
    let start = Instant::now();
    let hidden_setup = zk::Setup::new(setup.r1cs.clone()).map_err(std::io::Error::other)?;
    let zk_preprocessing_ms = start.elapsed().as_secs_f64() * 1000.0;
    let blocks: Vec<Compression> = (0..block_count)
        .map(|i| {
            let message = std::array::from_fn(|j| {
                (i as u32)
                    .wrapping_mul(0x9e37_79b9)
                    .wrapping_add((j as u32).wrapping_mul(0x85eb_ca6b))
            });
            (BLAKE3_IV, message, i as u64, 64, 3)
        })
        .collect();
    let start = Instant::now();
    let (packed, a, b, _stripe) =
        generate_witness_with_ab_packed_and_lincheck(&blocks, setup.n_blocks_log());
    let witness_ms = start.elapsed().as_secs_f64() * 1000.0;
    let context = b"zlock-packed-blake3-comparison-v1";
    let native = || -> Result<Measurement, Box<dyn Error + Send + Sync>> {
        let mut cp = FsChallenger::new(context);
        // A real caller transfers the newly generated vectors directly.
        // Cloning retained benchmark inputs is outside proof timing.
        let (native_z, native_a, native_b) = (packed.clone(), a.clone(), b.clone());
        let start = Instant::now();
        let (proof, commitment, claim) = prover::prove_fast_ligerito_from_block_major_witness(
            &setup.r1cs,
            &setup.pcs_params,
            native_z,
            native_a,
            native_b,
            setup.r1cs.csc_lincheck_circuit(),
            None,
            &mut cp,
        );
        let prove_ms = start.elapsed().as_secs_f64() * 1000.0;
        let start = Instant::now();
        let mut cv = FsChallenger::new(context);
        let verified = setup
            .verify(&commitment, &proof, &mut cv)
            .map_err(|e| std::io::Error::other(format!("native verification: {e:?}")))?;
        if verified != claim {
            return Err(std::io::Error::other("native claim mismatch").into());
        }
        let verify_ms = start.elapsed().as_secs_f64() * 1000.0;
        let bytes = bincode::serialized_size(&(commitment, proof))? as usize;
        Ok(Measurement {
            prove_ms,
            verify_ms,
            bytes,
        })
    };
    let hidden = || -> Result<Measurement, Box<dyn Error + Send + Sync>> {
        let start = Instant::now();
        let proof = hidden_setup
            .prove_with_projections(&packed, &a, &b, context)
            .map_err(std::io::Error::other)?;
        let prove_ms = start.elapsed().as_secs_f64() * 1000.0;
        let start = Instant::now();
        if !hidden_setup.verify(context, &proof) {
            return Err(std::io::Error::other("Zlock verification failed").into());
        }
        let verify_ms = start.elapsed().as_secs_f64() * 1000.0;
        let bytes = bincode::serialized_size(&proof)? as usize;
        Ok(Measurement {
            prove_ms,
            verify_ms,
            bytes,
        })
    };
    println!(
        "# blake3_compressions={block_count} padded_slots={} m={} threads={threads} repeats={repeats}",
        setup.n_block_slots(),
        setup.m()
    );
    println!(
        "# both: Secure Ligerito profile, BLAKE3 Merkle, real FS, fused A/B projections, block-major folds"
    );
    println!(
        "# shared_setup_ms={setup_ms:.3} zk_preprocessing_extra_ms={zk_preprocessing_ms:.3} witness_ms={witness_ms:.3}; proof bytes include commitment"
    );
    println!("# circuit satisfiability only; no caller-public input/output statement is bound");
    let start = Instant::now();
    native()?;
    hidden()?;
    println!(
        "# one verified warmup per system_ms={:.3}",
        start.elapsed().as_secs_f64() * 1000.0
    );
    println!("# end_to_end_ms = shared witness_ms + prove_ms; setup and verification excluded");
    println!("system,iteration,prove_ms,end_to_end_ms,verify_ms,proof_bytes");
    let mut natives = Vec::with_capacity(repeats);
    let mut hidden_runs = Vec::with_capacity(repeats);
    for i in 0..repeats {
        // Alternate order to reduce thermal/order bias.
        let (a, b) = if i % 2 == 0 {
            (native()?, hidden()?)
        } else {
            let b = hidden()?;
            let a = native()?;
            (a, b)
        };
        for (name, v) in [("flock", a), ("zlock", b)] {
            println!(
                "{name},{i},{:.3},{:.3},{:.3},{}",
                v.prove_ms,
                v.prove_ms + witness_ms,
                v.verify_ms,
                v.bytes
            );
        }
        natives.push(a);
        hidden_runs.push(b);
    }
    let native_prove = median(natives.iter().map(|m| m.prove_ms));
    let hidden_prove = median(hidden_runs.iter().map(|m| m.prove_ms));
    println!(
        "# median flock: prove_ms={native_prove:.3} verify_ms={:.3} proof_bytes={:.0}",
        median(natives.iter().map(|m| m.verify_ms)),
        median(natives.iter().map(|m| m.bytes as f64))
    );
    println!(
        "# median zlock: prove_ms={hidden_prove:.3} verify_ms={:.3} proof_bytes={:.0}",
        median(hidden_runs.iter().map(|m| m.verify_ms)),
        median(hidden_runs.iter().map(|m| m.bytes as f64))
    );
    println!(
        "# zlock/flock proving_ratio={:.3}",
        hidden_prove / native_prove
    );
    Ok(())
}

fn main() -> Result<(), Box<dyn Error + Send + Sync>> {
    let args: Vec<_> = std::env::args().skip(1).collect();
    if args.len() > 3 {
        return Err("usage: zlock_bench [blocks=64] [repeats=3] [threads=1]".into());
    }
    let parse = |i: usize, default: usize| -> Result<usize, Box<dyn Error + Send + Sync>> {
        let n = args
            .get(i)
            .map(|s| s.parse())
            .transpose()?
            .unwrap_or(default);
        if n == 0 {
            return Err("all arguments must be positive".into());
        }
        Ok(n)
    };
    let (blocks, repeats, threads) = (parse(0, 64)?, parse(1, 3)?, parse(2, 1)?);
    if blocks > 8192 {
        return Err("experimental Zlock supports at most 8192 BLAKE3 compression blocks".into());
    }
    let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(threads)
        .build()?;
    pool.install(|| run(blocks, repeats, threads))
}
