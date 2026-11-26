//! End-to-end single-thread benchmark, including witness generation and both
//! commitments. Run `cargo run --release --example bench -- [gates] [runs]`.
use std::{env, time::Instant};
use zlock::{Circuit, Gate, prove, verify};

// Deterministic fixture generation only. Protocol randomness comes from the OS.
fn next(seed: &mut u64) -> u64 {
    *seed = seed.wrapping_add(0x9e3779b97f4a7c15);
    let mut z = *seed;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
    z ^ (z >> 31)
}

fn fixture(gate_count: usize) -> (Circuit, Vec<bool>) {
    const INPUTS: usize = 64;
    let mut seed = 0x7a6c6f636b;
    let inputs = (0..INPUTS).map(|_| next(&mut seed) & 1 != 0).collect();
    let gates = (0..gate_count)
        .map(|i| {
            let output = INPUTS + i;
            let a = output - 1;
            let b = (next(&mut seed) % output as u64) as usize;
            match i % 3 {
                0 => Gate::And(a, b),
                1 => Gate::Xor(a, b),
                _ => Gate::Not(a),
            }
        })
        .collect();
    let wire_count = INPUTS + gate_count;
    let outputs = (wire_count - 8..wire_count).collect();
    (
        Circuit {
            input_count: INPUTS,
            gates,
            outputs,
        },
        inputs,
    )
}

fn median(values: &mut [f64]) -> f64 {
    values.sort_unstable_by(f64::total_cmp);
    let mid = values.len() / 2;
    if values.len() % 2 == 0 {
        (values[mid - 1] + values[mid]) / 2.0
    } else {
        values[mid]
    }
}

fn main() -> Result<(), String> {
    println!(
        "parallel backend: {} (RAYON_NUM_THREADS controls pool size)",
        cfg!(feature = "parallel")
    );
    let args: Vec<_> = env::args().skip(1).collect();
    if args.len() > 2 {
        return Err("usage: bench [gate_count=4096] [iterations=3]".into());
    }
    let parse = |i: usize, default: usize| -> Result<usize, String> {
        args.get(i).map_or(Ok(default), |s| {
            s.parse()
                .map_err(|_| format!("invalid numeric argument: {s}"))
        })
    };
    let gate_count = parse(0, 4096)?;
    let runs = parse(1, 3)?;
    if gate_count > (1 << 20) - 64 || !(1..=10_000).contains(&runs) {
        return Err("gates must be <= 1048512; iterations must be in 1..=10000".into());
    }
    let (circuit, inputs) = fixture(gate_count);
    let witness = circuit.evaluate(&inputs)?;
    let outputs: Vec<_> = circuit.outputs.iter().map(|&i| witness[i]).collect();
    let context = b"zlock/benchmark/v1";

    let warmup = prove(&circuit, &inputs, &outputs, context)?;
    if !verify(&circuit, &outputs, context, &warmup) {
        return Err("warmup proof failed verification".into());
    }
    if verify(&circuit, &outputs, b"changed benchmark context", &warmup) {
        return Err("changed context unexpectedly verified".into());
    }

    let mut proving = Vec::with_capacity(runs);
    let mut verification = Vec::with_capacity(runs);
    let mut proof_bytes = warmup.len();
    for _ in 0..runs {
        let start = Instant::now();
        let proof = prove(&circuit, &inputs, &outputs, context)?;
        proving.push(start.elapsed().as_secs_f64() * 1000.0);
        let start = Instant::now();
        let accepted = verify(&circuit, &outputs, context, &proof);
        verification.push(start.elapsed().as_secs_f64() * 1000.0);
        if !accepted {
            return Err("measured proof failed verification".into());
        }
        if proof.len() != proof_bytes {
            return Err("proof length changed for a fixed circuit shape".into());
        }
        proof_bytes = proof.len();
    }
    println!("zlock: experimental end-to-end benchmark");
    println!(
        "gates={gate_count} inputs={} wires={} outputs={} runs={runs} warmups=1",
        circuit.input_count,
        circuit.wire_count(),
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
        "prove median:  {:.3} ms (includes witness generation and both commitments)",
        median(&mut proving)
    );
    println!("verify median: {:.3} ms", median(&mut verification));
    println!("proof: {proof_bytes} bytes");
    println!("all proofs verified; changed context rejected");
    Ok(())
}
