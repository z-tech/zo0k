//! Boolean circuits and their sparse characteristic-two R1CS relation.
//!
//! Inputs occupy wires `0..input_count`; gate `i` writes wire
//! `input_count + i`. Every gate may read only an earlier wire. Output wires
//! are explicitly public; all other wires remain part of the private witness.

/// Resource bound checked before evaluating or serializing a circuit.
pub const MAX_WIRES: usize = 1 << 20;
pub const MAX_OUTPUTS: usize = 1 << 20;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Gate {
    And(usize, usize),
    Xor(usize, usize),
    Not(usize),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Circuit {
    pub input_count: usize,
    pub gates: Vec<Gate>,
    pub outputs: Vec<usize>,
}

/// An affine form over a field of characteristic two. Repeated indices are
/// intentional: two occurrences cancel when the form is evaluated.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Affine {
    pub terms: Vec<usize>,
    pub constant: bool,
}

impl Affine {
    fn zero() -> Self {
        Self {
            terms: vec![],
            constant: false,
        }
    }

    fn one() -> Self {
        Self {
            terms: vec![],
            constant: true,
        }
    }

    fn wire(index: usize) -> Self {
        Self {
            terms: vec![index],
            constant: false,
        }
    }
}

/// One constraint `a(w) * b(w) = c(w)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Row {
    pub a: Affine,
    pub b: Affine,
    pub c: Affine,
}

impl Circuit {
    /// Number of witness wires. Invalid overflowing shapes saturate here and
    /// are rejected by `validate` before any allocation or indexed access.
    pub fn wire_count(&self) -> usize {
        self.input_count.saturating_add(self.gates.len())
    }

    pub fn validate(&self) -> Result<(), String> {
        let wires = self
            .input_count
            .checked_add(self.gates.len())
            .ok_or_else(|| "circuit wire count overflow".to_string())?;
        if self.input_count == 0 || wires > MAX_WIRES {
            return Err("circuit must have 1..=MAX_WIRES wires and at least one input".into());
        }
        if self.outputs.len() > MAX_OUTPUTS {
            return Err("too many public outputs".into());
        }
        for (i, gate) in self.gates.iter().enumerate() {
            let output = self.input_count + i;
            let valid = match *gate {
                Gate::And(a, b) | Gate::Xor(a, b) => a < output && b < output,
                Gate::Not(a) => a < output,
            };
            if !valid {
                return Err(format!("gate {i} references a nonpreceding wire"));
            }
        }
        if self.outputs.iter().any(|&i| i >= wires) {
            return Err("public output index out of range".into());
        }
        Ok(())
    }

    /// Evaluate the circuit and return its complete Boolean witness.
    pub fn evaluate(&self, inputs: &[bool]) -> Result<Vec<bool>, String> {
        self.validate()?;
        if inputs.len() != self.input_count {
            return Err("input length does not match circuit".into());
        }
        let mut wires = Vec::with_capacity(self.wire_count());
        wires.extend_from_slice(inputs);
        for gate in &self.gates {
            let output = match *gate {
                Gate::And(a, b) => wires[a] & wires[b],
                Gate::Xor(a, b) => wires[a] ^ wires[b],
                Gate::Not(a) => !wires[a],
            };
            wires.push(output);
        }
        Ok(wires)
    }

    /// Sparse rows for input Booleanity, gate semantics, and public outputs,
    /// in that order. Input Booleanity plus valid gate equations implies that
    /// every wire is Boolean, including for a witness supplied over GF(2^128).
    pub fn rows(&self, public_outputs: &[bool]) -> Result<Vec<Row>, String> {
        self.validate_outputs(public_outputs)?;
        let mut rows = Vec::with_capacity(self.wire_count() + self.outputs.len());
        for i in 0..self.input_count {
            rows.push(Row {
                a: Affine::wire(i),
                b: Affine::wire(i),
                c: Affine::wire(i),
            });
        }
        for (i, gate) in self.gates.iter().enumerate() {
            let output = self.input_count + i;
            rows.push(match *gate {
                Gate::And(a, b) => Row {
                    a: Affine::wire(a),
                    b: Affine::wire(b),
                    c: Affine::wire(output),
                },
                Gate::Xor(a, b) => Row {
                    a: Affine {
                        terms: vec![a, b, output],
                        constant: false,
                    },
                    b: Affine::one(),
                    c: Affine::zero(),
                },
                Gate::Not(a) => Row {
                    a: Affine {
                        terms: vec![a, output],
                        constant: true,
                    },
                    b: Affine::one(),
                    c: Affine::zero(),
                },
            });
        }
        for (&wire, &value) in self.outputs.iter().zip(public_outputs) {
            rows.push(Row {
                a: Affine {
                    terms: vec![wire],
                    constant: value,
                },
                b: Affine::one(),
                c: Affine::zero(),
            });
        }
        Ok(rows)
    }

    /// Canonical public statement encoding. All lengths and indices are
    /// little-endian u64; tags and Boolean values are single bytes.
    pub fn statement_bytes(&self, public_outputs: &[bool]) -> Result<Vec<u8>, String> {
        self.validate_outputs(public_outputs)?;
        let mut out = Vec::new();
        out.extend_from_slice(b"zlock/boolean-circuit/v1");
        out.extend_from_slice(&(self.input_count as u64).to_le_bytes());
        out.extend_from_slice(&(self.gates.len() as u64).to_le_bytes());
        for gate in &self.gates {
            match *gate {
                Gate::And(a, b) | Gate::Xor(a, b) => {
                    out.push(if matches!(gate, Gate::And(..)) { 0 } else { 1 });
                    out.extend_from_slice(&(a as u64).to_le_bytes());
                    out.extend_from_slice(&(b as u64).to_le_bytes());
                }
                Gate::Not(a) => {
                    out.push(2);
                    out.extend_from_slice(&(a as u64).to_le_bytes());
                }
            }
        }
        out.extend_from_slice(&(self.outputs.len() as u64).to_le_bytes());
        for (&index, &value) in self.outputs.iter().zip(public_outputs) {
            out.extend_from_slice(&(index as u64).to_le_bytes());
            out.push(u8::from(value));
        }
        Ok(out)
    }

    fn validate_outputs(&self, values: &[bool]) -> Result<(), String> {
        self.validate()?;
        if values.len() != self.outputs.len() {
            return Err("public output length does not match circuit".into());
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn eval(form: &Affine, wires: &[bool]) -> bool {
        form.terms
            .iter()
            .fold(form.constant, |sum, &i| sum ^ wires[i])
    }

    fn satisfied(rows: &[Row], wires: &[bool]) -> bool {
        rows.iter()
            .all(|r| (eval(&r.a, wires) & eval(&r.b, wires)) == eval(&r.c, wires))
    }

    #[test]
    fn gates_and_relation_agree_for_all_inputs() {
        let circuit = Circuit {
            input_count: 2,
            gates: vec![
                Gate::And(0, 1),
                Gate::Xor(0, 1),
                Gate::Not(2),
                Gate::Xor(3, 3),
            ],
            outputs: vec![2, 3, 4, 5, 2],
        };
        for x in [false, true] {
            for y in [false, true] {
                let wires = circuit.evaluate(&[x, y]).unwrap();
                assert_eq!(wires, vec![x, y, x & y, x ^ y, !(x & y), false]);
                let public: Vec<_> = circuit.outputs.iter().map(|&i| wires[i]).collect();
                let rows = circuit.rows(&public).unwrap();
                assert!(satisfied(&rows, &wires));
                for i in circuit.input_count..wires.len() {
                    let mut altered = wires.clone();
                    altered[i] ^= true;
                    assert!(!satisfied(&rows, &altered));
                }
                let mut wrong_public = public.clone();
                wrong_public[0] ^= true;
                assert!(!satisfied(&circuit.rows(&wrong_public).unwrap(), &wires));
            }
        }
    }

    #[test]
    fn invalid_shapes_and_lengths_are_errors() {
        for circuit in [
            Circuit {
                input_count: 0,
                gates: vec![],
                outputs: vec![],
            },
            Circuit {
                input_count: MAX_WIRES + 1,
                gates: vec![],
                outputs: vec![],
            },
            Circuit {
                input_count: usize::MAX,
                gates: vec![Gate::Not(0)],
                outputs: vec![],
            },
            Circuit {
                input_count: 1,
                gates: vec![Gate::Not(1)],
                outputs: vec![],
            },
            Circuit {
                input_count: 1,
                gates: vec![Gate::And(0, 2)],
                outputs: vec![],
            },
            Circuit {
                input_count: 1,
                gates: vec![],
                outputs: vec![1],
            },
        ] {
            assert!(circuit.validate().is_err());
            assert!(circuit.evaluate(&[]).is_err());
            assert!(circuit.statement_bytes(&[]).is_err());
        }
        let circuit = Circuit {
            input_count: 1,
            gates: vec![],
            outputs: vec![0],
        };
        assert!(circuit.evaluate(&[]).is_err());
        assert!(circuit.rows(&[]).is_err());
        assert!(circuit.statement_bytes(&[]).is_err());
        assert!(circuit.rows(&[true]).is_ok());
    }

    #[test]
    fn statement_binds_gate_tags_outputs_and_values() {
        let circuit = Circuit {
            input_count: 2,
            gates: vec![Gate::And(0, 1)],
            outputs: vec![2],
        };
        let bytes = circuit.statement_bytes(&[true]).unwrap();
        assert_eq!(bytes, circuit.statement_bytes(&[true]).unwrap());
        assert_ne!(bytes, circuit.statement_bytes(&[false]).unwrap());
        let mut other = circuit.clone();
        other.gates[0] = Gate::Xor(0, 1);
        assert_ne!(bytes, other.statement_bytes(&[true]).unwrap());
        other = circuit.clone();
        other.outputs[0] = 0;
        assert_ne!(bytes, other.statement_bytes(&[true]).unwrap());
    }
}
