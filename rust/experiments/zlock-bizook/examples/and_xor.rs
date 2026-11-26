//! Small complete example: prove `NOT((a AND b) XOR c)` from private bits.
use zlock::{Circuit, Gate, prove, verify};

fn main() -> Result<(), String> {
    let circuit = Circuit {
        input_count: 3,
        gates: vec![Gate::And(0, 1), Gate::Xor(3, 2), Gate::Not(4)],
        outputs: vec![5],
    };
    let private_inputs = [true, false, true];
    let witness = circuit.evaluate(&private_inputs)?;
    let public_outputs: Vec<bool> = circuit.outputs.iter().map(|&i| witness[i]).collect();
    let context = b"zlock/example/and-xor/v1";
    let proof = prove(&circuit, &private_inputs, &public_outputs, context)?;
    if !verify(&circuit, &public_outputs, context, &proof) {
        return Err("honest proof failed verification".into());
    }
    let changed_outputs = [!public_outputs[0]];
    if verify(&circuit, &changed_outputs, context, &proof) {
        return Err("changed public output unexpectedly verified".into());
    }
    if verify(&circuit, &public_outputs, b"another application", &proof) {
        return Err("changed context unexpectedly verified".into());
    }
    println!("Public output: {}", public_outputs[0]);
    println!("Proof: {} bytes; verified", proof.len());
    println!("Changed public output and context: rejected");
    Ok(())
}
