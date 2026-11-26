//! Prepared public-statement Keccak-f[1600] benchmark. This does not implement SHAKE
//! padding/absorption/squeezing or ML-DSA verification.
use std::{env, time::Instant};
use zlock::{Gate, keccak::keccak_f1600, protocol::PreparedCircuit};

fn median(values: &mut [f64]) -> f64 {
    values.sort_unstable_by(f64::total_cmp);
    let n = values.len();
    if n % 2 == 0 {
        (values[n / 2 - 1] + values[n / 2]) / 2.0
    } else {
        values[n / 2]
    }
}

fn main() -> Result<(), String> {
    println!(
        "parallel backend: {} (RAYON_NUM_THREADS controls pool size)",
        cfg!(feature = "parallel")
    );
    let args: Vec<_> = env::args().skip(1).collect();
    if args.len() > 1 {
        return Err("usage: prepared_keccak [iterations=3]".into());
    }
    let runs = args.first().map_or(Ok(3usize), |s| {
        s.parse::<usize>()
            .map_err(|_| "invalid iteration count".to_string())
    })?;
    if !(1..=1000).contains(&runs) {
        return Err("iterations must be in 1..=1000".into());
    }
    let mut circuit = keccak_f1600();
    // Publish 256 of the output bits rather than the entire invertible state.
    // This is a truncated-permutation statement, still not a SHAKE digest.
    circuit.outputs.truncate(256);
    let inputs: Vec<_> = (0..25u64)
        .flat_map(|i| {
            let lane = i
                .wrapping_add(0x0123456789abcdef)
                .wrapping_mul(0x9e3779b97f4a7c15);
            (0..64).map(move |z| lane >> z & 1 != 0)
        })
        .collect();
    let witness = circuit.evaluate(&inputs)?;
    let outputs: Vec<_> = circuit.outputs.iter().map(|&i| witness[i]).collect();
    let context = b"zlock/benchmark/keccak-f1600/v1";
    let start = Instant::now();
    let prepared = PreparedCircuit::new(&circuit, &outputs)?;
    let preparation_ms = start.elapsed().as_secs_f64() * 1000.0;
    let warmup = prepared.prove(&inputs, context)?;
    if !prepared.verify(context, &warmup) {
        return Err("warmup verification failed".into());
    }
    if prepared.verify(b"changed context", &warmup) {
        return Err("changed context unexpectedly verified".into());
    }
    let mut proving = Vec::with_capacity(runs);
    let mut verification = Vec::with_capacity(runs);
    for _ in 0..runs {
        let start = Instant::now();
        let proof = prepared.prove(&inputs, context)?;
        proving.push(start.elapsed().as_secs_f64() * 1000.0);
        let start = Instant::now();
        let accepted = prepared.verify(context, &proof);
        verification.push(start.elapsed().as_secs_f64() * 1000.0);
        if !accepted || proof.len() != warmup.len() {
            return Err("proof verification or fixed-size check failed".into());
        }
    }
    println!(
        "public preparation: {preparation_ms:.3} ms (one-time validated shape + statement digest)"
    );
    println!("zlock prepared: one complete Keccak-f[1600] permutation, 24 rounds");
    println!(
        "gates={} wires={} private input bits={} public output bits={} runs={runs} warmups=1",
        circuit.gates.len(),
        circuit.wire_count(),
        inputs.len(),
        outputs.len()
    );
    println!(
        "committed circuit cells: {} (inputs + AND outputs; excludes hiding masks)",
        circuit.input_count
            + circuit
                .gates
                .iter()
                .filter(|g| matches!(g, Gate::And(..)))
                .count()
    );
    println!(
        "prove median:  {:.3} ms (excludes public prep; includes fresh RNG, witness generation and both commitments)",
        median(&mut proving)
    );
    println!(
        "verify median: {:.3} ms (excludes public prep)",
        median(&mut verification)
    );
    println!("proof: {} bytes", warmup.len());
    println!("all proofs verified; changed context rejected");
    println!("This measures the permutation circuit, not SHAKE or ML-DSA.");
    Ok(())
}
