//! Eliminate affine gates by walking a circuit backwards.
//!
//! Implements the circuit-walking idea in Flock, section 4.5:
//! <https://arxiv.org/html/2607.27491v1#S4.SS5>. This module is a new
//! implementation of that algebraic reduction, not copied upstream code.
//! Only inputs and AND outputs are committed. XOR/NOT wires are reconstructed
//! by an affine map; its transpose pulls full-wire linear claims back to the
//! committed cells without constructing dense substituted R1CS matrices.

use crate::circuit::{Circuit, Gate};
use crate::flock::F128 as F;

/// Compact reduced constraints: no heap-allocated affine term vectors.
#[derive(Clone, Copy, Debug)]
pub enum ReducedRow {
    Boolean(usize),
    And {
        left: usize,
        right: usize,
        output: usize,
    },
    Output {
        wire: usize,
        value: bool,
    },
}

impl ReducedRow {
    pub fn evaluate(self, w: &[F]) -> [F; 3] {
        match self {
            Self::Boolean(i) => [w[i], w[i], w[i]],
            Self::And {
                left,
                right,
                output,
            } => [w[left], w[right], w[output]],
            Self::Output { wire, value } => [
                w[wire] + if value { F::ONE } else { F::ZERO },
                F::ONE,
                F::ZERO,
            ],
        }
    }

    /// Accumulate c_A*A+c_B*B+c_C*C into the full-wire linear form;
    /// return the public affine constant. Duplicated operands add normally.
    pub fn accumulate(self, form: &mut [F], coeff: [F; 3]) -> F {
        match self {
            Self::Boolean(i) => {
                form[i] += coeff[0] + coeff[1] + coeff[2];
                F::ZERO
            }
            Self::And {
                left,
                right,
                output,
            } => {
                form[left] += coeff[0];
                form[right] += coeff[1];
                form[output] += coeff[2];
                F::ZERO
            }
            Self::Output { wire, value } => {
                form[wire] += coeff[0];
                coeff[1] + if value { coeff[0] } else { F::ZERO }
            }
        }
    }
}

#[derive(Clone, Debug)]
pub struct Reduction<'a> {
    /// Input Booleanity, AND semantics, and public output constraints.
    /// Terms retain their full-circuit wire indices.
    pub rows: Vec<ReducedRow>,
    /// Full-wire indices of inputs followed by AND outputs, in circuit order.
    pub committed_wires: Vec<usize>,
    pub full_wire_count: usize,
    gates: &'a [Gate],
    input_count: usize,
}

impl<'a> Reduction<'a> {
    pub fn new(circuit: &'a Circuit, outputs: &[bool]) -> Result<Self, String> {
        circuit.validate()?;
        if outputs.len() != circuit.outputs.len() {
            return Err("public output length does not match circuit".into());
        }
        let and_count = circuit
            .gates
            .iter()
            .filter(|g| matches!(g, Gate::And(..)))
            .count();
        let mut committed_wires: Vec<_> = (0..circuit.input_count).collect();
        committed_wires.reserve(and_count);
        let mut rows = Vec::with_capacity(circuit.input_count + and_count + outputs.len());
        for i in 0..circuit.input_count {
            rows.push(ReducedRow::Boolean(i));
        }
        for (i, gate) in circuit.gates.iter().enumerate() {
            if let Gate::And(left, right) = *gate {
                let output = circuit.input_count + i;
                committed_wires.push(output);
                rows.push(ReducedRow::And {
                    left,
                    right,
                    output,
                });
            }
        }
        for (&wire, &value) in circuit.outputs.iter().zip(outputs) {
            rows.push(ReducedRow::Output { wire, value });
        }
        Ok(Self {
            rows,
            committed_wires,
            full_wire_count: circuit.wire_count(),
            gates: &circuit.gates,
            input_count: circuit.input_count,
        })
    }

    /// Extract cells that need commitment. The caller has already validated
    /// the full witness length; this helper does not check gate satisfaction.
    pub fn compress(&self, full: &[F]) -> Vec<F> {
        assert_eq!(
            full.len(),
            self.full_wire_count,
            "full witness length mismatch"
        );
        self.committed_wires.iter().map(|&i| full[i]).collect()
    }

    /// Apply the affine reconstruction map. AND outputs are independent cells;
    /// the remaining R1CS rows, not this map, enforce their multiplication.
    #[cfg(test)]
    pub fn expand(&self, compact: &[F]) -> Vec<F> {
        assert_eq!(
            compact.len(),
            self.committed_wires.len(),
            "compact witness length mismatch"
        );
        let mut full = Vec::with_capacity(self.full_wire_count);
        full.extend_from_slice(&compact[..self.input_count]);
        let mut next = self.input_count;
        for gate in self.gates {
            let value = match *gate {
                Gate::Xor(a, b) => full[a] + full[b],
                Gate::Not(a) => F::ONE + full[a],
                Gate::And(..) => {
                    let value = compact[next];
                    next += 1;
                    value
                }
            };
            full.push(value);
        }
        full
    }

    /// Return `(compact_form, offset)` such that for every compact field vector
    /// `w`, `<full_form, expand(w)> = <compact_form,w> + offset`.
    /// Reverse traversal propagates a gate-output coefficient to its affine
    /// inputs. AND outputs terminate propagation because they are committed.
    pub fn pullback(&self, mut full_form: Vec<F>) -> (Vec<F>, F) {
        assert_eq!(
            full_form.len(),
            self.full_wire_count,
            "full form length mismatch"
        );
        let mut offset = F::ZERO;
        for (i, gate) in self.gates.iter().enumerate().rev() {
            let output = self.input_count + i;
            let coefficient = full_form[output];
            match *gate {
                Gate::Xor(a, b) => {
                    full_form[output] = F::ZERO;
                    full_form[a] += coefficient;
                    full_form[b] += coefficient;
                }
                Gate::Not(a) => {
                    full_form[output] = F::ZERO;
                    full_form[a] += coefficient;
                    offset += coefficient;
                }
                Gate::And(..) => {}
            }
        }
        (self.compress(&full_form), offset)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::circuit::{Affine, Row};

    fn dot(a: &[F], b: &[F]) -> F {
        assert_eq!(a.len(), b.len());
        a.iter().zip(b).fold(F::ZERO, |s, (&x, &y)| s + x * y)
    }
    fn affine(a: &Affine, w: &[F]) -> F {
        a.terms
            .iter()
            .fold(if a.constant { F::ONE } else { F::ZERO }, |s, &i| s + w[i])
    }
    fn full_satisfied(rows: &[Row], w: &[F]) -> bool {
        rows.iter()
            .all(|r| affine(&r.a, w) * affine(&r.b, w) == affine(&r.c, w))
    }
    fn satisfied(rows: &[ReducedRow], w: &[F]) -> bool {
        rows.iter().all(|row| {
            let [a, b, c] = row.evaluate(w);
            a * b == c
        })
    }
    fn fixture() -> Circuit {
        Circuit {
            input_count: 2,
            gates: vec![
                Gate::Xor(0, 1),
                Gate::Not(2),
                Gate::And(3, 0),
                Gate::Xor(4, 4),
                Gate::Not(5),
                Gate::And(6, 1),
                Gate::Xor(7, 3),
                Gate::Not(8),
            ],
            outputs: vec![9, 4, 9],
        }
    }

    #[test]
    fn reduction_preserves_honest_relation_and_rejects_bad_and_cells() {
        let circuit = fixture();
        for a in [false, true] {
            for b in [false, true] {
                let bits = circuit.evaluate(&[a, b]).unwrap();
                let outputs: Vec<_> = circuit.outputs.iter().map(|&i| bits[i]).collect();
                let reduction = Reduction::new(&circuit, &outputs).unwrap();
                let full: Vec<_> = bits
                    .iter()
                    .map(|&b| if b { F::ONE } else { F::ZERO })
                    .collect();
                assert_eq!(reduction.committed_wires, vec![0, 1, 4, 7]);
                assert_eq!(reduction.rows.len(), 2 + 2 + 3);
                assert_eq!(reduction.expand(&reduction.compress(&full)), full);
                assert!(satisfied(&reduction.rows, &full));
                assert!(full_satisfied(&circuit.rows(&outputs).unwrap(), &full));
                let compact = reduction.compress(&full);
                for i in 2..compact.len() {
                    let mut bad = compact.clone();
                    bad[i] += F::ONE;
                    assert!(!satisfied(&reduction.rows, &reduction.expand(&bad)));
                }
            }
        }
    }

    #[test]
    fn pullback_matches_full_dot_for_arbitrary_fields_and_duplicate_xor() {
        let circuit = fixture();
        let reduction = Reduction::new(&circuit, &[false; 3]).unwrap();
        let mut state = 0x5687_62ab_9123_cd09u64;
        let mut random = || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            let lo = state;
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            F::new(lo, state)
        };
        for _ in 0..64 {
            let compact: Vec<_> = (0..reduction.committed_wires.len())
                .map(|_| random())
                .collect();
            let form: Vec<_> = (0..reduction.full_wire_count).map(|_| random()).collect();
            let (small, offset) = reduction.pullback(form.clone());
            assert_eq!(
                dot(&form, &reduction.expand(&compact)),
                dot(&small, &compact) + offset
            );
        }
        // Duplicate XOR inputs cancel; NOT of that wire contributes only 1.
        let mut duplicate = vec![F::ZERO; 10];
        duplicate[5] = F::new(123, 456);
        assert_eq!(reduction.pullback(duplicate), (vec![F::ZERO; 4], F::ZERO));
        let mut not_duplicate = vec![F::ZERO; 10];
        let weight = F::new(987, 654);
        not_duplicate[6] = weight;
        assert_eq!(
            reduction.pullback(not_duplicate),
            (vec![F::ZERO; 4], weight)
        );
    }

    #[test]
    fn compact_rows_match_original_rows_and_scatter() {
        let circuit = fixture();
        let outputs = [true, false, true];
        let reduction = Reduction::new(&circuit, &outputs).unwrap();
        let old = circuit.rows(&outputs).unwrap();
        let indices: Vec<_> =
            (0..circuit.input_count)
                .chain(circuit.gates.iter().enumerate().filter_map(|(i, g)| {
                    matches!(g, Gate::And(..)).then_some(circuit.input_count + i)
                }))
                .chain(circuit.wire_count()..circuit.wire_count() + outputs.len())
                .collect();
        let w: Vec<_> = (0..circuit.wire_count())
            .map(|i| F::new(37 * i as u64 + 11, i as u64))
            .collect();
        let coeff = [F::new(7, 9), F::new(13, 15), F::new(21, 23)];
        for (new, index) in reduction.rows.iter().zip(indices) {
            let reference = &old[index];
            let values = [
                affine(&reference.a, &w),
                affine(&reference.b, &w),
                affine(&reference.c, &w),
            ];
            assert_eq!(new.evaluate(&w), values);
            let mut form = vec![F::ZERO; w.len()];
            let offset = new.accumulate(&mut form, coeff);
            assert_eq!(dot(&form, &w) + offset, dot(&values, &coeff));
        }
    }

    #[test]
    fn reduction_validates_before_building_rows() {
        let mut circuit = fixture();
        assert!(Reduction::new(&circuit, &[]).is_err());
        circuit.gates[0] = Gate::And(2, 0);
        assert!(Reduction::new(&circuit, &[false; 3]).is_err());
    }
}
