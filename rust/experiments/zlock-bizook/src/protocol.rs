//! Experimental hiding Boolean-circuit argument. See THEORY.md for assumptions.
use crate::circuit::{Circuit, Gate};
use crate::flock::F128 as F;
use crate::reduction::{ReducedRow, Reduction};
use crate::sumcheck::{
    advance_tail, cubic_factored, cubic_first, eval, fold, fold_first, mask_eval, mask_kernel,
    weights,
};
use bizook3::{
    Layout, Triple,
    protocol::{commit_with, verify_with},
    sha::{Hash, Rng, sha256},
};

const MAGIC: &[u8; 8] = b"ZLOCK\0\0\x01";
/// Backend query parameter, NOT a proved end-to-end security level.
pub const QUERY_BITS: u32 = 110;
const PRODUCT: [Triple; 1] = [Triple {
    left: 0,
    right: 1,
    output: 4,
}];

struct Transcript(Hash);
impl Transcript {
    fn start_digest(statement_digest: &Hash, context: &[u8]) -> Self {
        Self(sha256(&[
            b"zlock/transcript/v1",
            MAGIC,
            &QUERY_BITS.to_le_bytes(),
            statement_digest,
            &sha256(&[context]),
        ]))
    }
    fn absorb(&mut self, label: &[u8], bytes: &[u8]) {
        self.0 = sha256(&[
            &self.0,
            &(label.len() as u64).to_le_bytes(),
            label,
            &(bytes.len() as u64).to_le_bytes(),
            bytes,
        ]);
    }
    fn field(&self, label: &[u8], index: usize) -> F {
        let h = sha256(&[&self.0, b"challenge", label, &(index as u64).to_le_bytes()]);
        F::from_bytes(h[..16].try_into().unwrap())
    }
}

fn shape<'a>(
    c: &'a Circuit,
    outputs: &[bool],
) -> Result<(Reduction<'a>, usize, usize, usize), String> {
    let reduction = Reduction::new(c, outputs)?;
    let size = reduction.rows.len().max(2).next_power_of_two();
    let rounds = size.trailing_zeros() as usize;
    let n = reduction.committed_wires.len() + 3 * rounds + 1;
    // Check support before allocating the witness or building any commitments.
    Layout::new(n, &[], &[], QUERY_BITS)?;
    Ok((reduction, size, rounds, n))
}

fn evaluations(rows: &[ReducedRow], size: usize, w: &[F]) -> [Vec<F>; 3] {
    let mut out = std::array::from_fn(|_| vec![F::ZERO; size]);
    for (i, row) in rows.iter().enumerate() {
        let v = row.evaluate(w);
        for j in 0..3 {
            out[j][i] = v[j];
        }
    }
    out
}

/// Returns initial linear form and the public affine offset in the terminal form.
fn link_form(reduction: &Reduction, r: &[F], eta: &[F; 4], n: usize) -> (Vec<F>, F) {
    let mut full_form = vec![F::ZERO; reduction.full_wire_count];
    let mut offset = F::ZERO;
    for (row, weight) in reduction.rows.iter().zip(weights(r)) {
        offset += row.accumulate(
            &mut full_form,
            [weight * eta[0], weight * eta[1], weight * eta[2]],
        );
    }
    let (mut form, walk_offset) = reduction.pullback(full_form);
    offset += walk_offset;
    form.resize(n, F::ZERO);
    for (i, v) in mask_kernel(r).into_iter().enumerate() {
        form[reduction.committed_wires.len() + i] = eta[3] * v;
    }
    form[n - 1] = F::ONE;
    (form, offset)
}

fn terminal_form(eta: &[F; 4], theta: F, eq: F) -> [F; 6] {
    [
        eta[0],
        eta[1],
        eta[2] + theta * eq,
        eta[3] + theta,
        theta * eq,
        F::ONE,
    ]
}
fn backend(v: &[F]) -> Vec<bizook3::F128> {
    v.iter().copied().map(Into::into).collect()
}
fn inner(a: &[F], b: &[F]) -> F {
    a.iter()
        .zip(b)
        .fold(crate::flock::F256Unreduced::ZERO, |s, (&x, &y)| {
            s ^ x.mul_unreduced(y)
        })
        .reduce()
}

/// Validated, reusable PUBLIC circuit and output statement.
///
/// Preparation caches only public structure, dimensions, proof lengths and the
/// canonical statement digest. Each proof obtains fresh OS entropy; witnesses,
/// masks, linking pads and commitments are never retained here.
pub struct PreparedCircuit<'a> {
    circuit: &'a Circuit,
    outputs: Vec<bool>,
    reduction: Reduction<'a>,
    size: usize,
    rounds: usize,
    n: usize,
    statement_digest: Hash,
    opening_len0: usize,
    opening_len1: usize,
}

impl<'a> PreparedCircuit<'a> {
    pub fn new(circuit: &'a Circuit, outputs: &[bool]) -> Result<Self, String> {
        let (reduction, size, rounds, n) = shape(circuit, outputs)?;
        let statement_digest = sha256(&[&circuit.statement_bytes(outputs)?]);
        let opening_len0 = Layout::new(n, &[], &[], QUERY_BITS)?.proof_len();
        let opening_len1 = Layout::new(6, &PRODUCT, &[], QUERY_BITS)?.proof_len();
        Ok(Self {
            circuit,
            outputs: outputs.to_vec(),
            reduction,
            size,
            rounds,
            n,
            statement_digest,
            opening_len0,
            opening_len1,
        })
    }

    /// Prove this public statement with fresh randomness and single-use commitments.
    pub fn prove(&self, inputs: &[bool], context: &[u8]) -> Result<Vec<u8>, String> {
        self.prove_with_rng(inputs, context, &mut Rng::from_os()?)
    }

    fn prove_with_rng(
        &self,
        inputs: &[bool],
        context: &[u8],
        rng: &mut Rng,
    ) -> Result<Vec<u8>, String> {
        if inputs.len() != self.circuit.input_count {
            return Err("input length".into());
        }
        // Gate references were validated once at construction. The immutable
        // borrow prevents subsequent circuit mutation while this cache exists.
        let mut bits = Vec::with_capacity(self.circuit.wire_count());
        bits.extend_from_slice(inputs);
        for gate in &self.circuit.gates {
            bits.push(match *gate {
                Gate::And(a, b) => bits[a] & bits[b],
                Gate::Xor(a, b) => bits[a] ^ bits[b],
                Gate::Not(a) => !bits[a],
            });
        }
        if self
            .circuit
            .outputs
            .iter()
            .zip(&self.outputs)
            .any(|(&i, &b)| bits[i] != b)
        {
            return Err("public output mismatch".into());
        }
        let wires: Vec<_> = bits
            .into_iter()
            .map(|b| if b { F::ONE } else { F::ZERO })
            .collect();
        prove_prepared_witness(self, &wires, context, rng)
    }

    /// Verify against the same immutable circuit and public outputs.
    pub fn verify(&self, context: &[u8], proof: &[u8]) -> bool {
        verify_prepared(self, context, proof).unwrap_or(false)
    }
}

/// Prove the circuit's public output bits from private input bits.
/// Use `PreparedCircuit` to amortize public preparation across proofs.
pub fn prove(
    circuit: &Circuit,
    inputs: &[bool],
    outputs: &[bool],
    context: &[u8],
) -> Result<Vec<u8>, String> {
    PreparedCircuit::new(circuit, outputs)?.prove(inputs, context)
}

#[cfg(test)]
fn prove_witness(
    circuit: &Circuit,
    wires: &[F],
    outputs: &[bool],
    context: &[u8],
    rng: &mut Rng,
) -> Result<Vec<u8>, String> {
    let prepared = PreparedCircuit::new(circuit, outputs)?;
    prove_prepared_witness(&prepared, wires, context, rng)
}

fn prove_prepared_witness(
    prepared: &PreparedCircuit,
    wires: &[F],
    context: &[u8],
    rng: &mut Rng,
) -> Result<Vec<u8>, String> {
    let reduction = &prepared.reduction;
    let (size, rounds, n) = (prepared.size, prepared.rounds, prepared.n);
    if wires.len() != prepared.circuit.wire_count() {
        return Err("witness length".into());
    }
    let masks: Vec<F> = rng.fields(3 * rounds).into_iter().map(Into::into).collect();
    let delta = F::from(rng.field());
    let compact = reduction.compress(wires);
    let full = wires;
    let mut w = compact;
    w.extend_from_slice(&masks);
    w.push(delta);
    let mut initial = commit_with(&backend(&w), &[], &[], QUERY_BITS, rng, true)?;
    let mut tr = Transcript::start_digest(&prepared.statement_digest, context);
    let root = initial.root();
    tr.absorb(b"initial", &root);
    let tau: Vec<_> = (0..rounds).map(|i| tr.field(b"tau", i)).collect();
    let mut eq = F::ONE;
    let [mut a, mut b, mut c] = evaluations(&reduction.rows, size, full);
    let mut proof = Vec::with_capacity(
        MAGIC.len() + 32 + 48 * rounds + 32 + 16 + prepared.opening_len0 + prepared.opening_len1,
    );
    proof.extend_from_slice(MAGIC);
    proof.extend_from_slice(&root);
    let (mut running, mut carry) = (F::ZERO, F::ZERO);
    let mut r = Vec::with_capacity(rounds);
    let mut tail = weights(&tau[1..]);
    for i in 0..rounds {
        let mut h = if i == 0 {
            cubic_first(&a, &b, &c, &tail, eq * (F::ONE + tau[i]), eq)
        } else {
            cubic_factored(&a, &b, &c, &tail, eq * (F::ONE + tau[i]), eq)
        };
        let q = &masks[3 * i..3 * i + 3];
        h[0] += q[0];
        h[1] += carry + q[1] + q[2];
        h[2] += q[1];
        h[3] += q[2];
        // Only the three free coefficients are transmitted. The verifier
        // derives c1 from the running endpoint sum; invalid witnesses fail.
        let mut msg = Vec::with_capacity(48);
        for x in [h[0], h[2], h[3]] {
            msg.extend_from_slice(&x.to_bytes());
        }
        proof.extend_from_slice(&msg);
        tr.absorb(b"round", &msg);
        let x = tr.field(b"fold", i);
        h[1] = running + h[2] + h[3];
        running = eval(h, x);
        carry = carry * x + mask_eval(q, x);
        for v in [&mut a, &mut b, &mut c] {
            if i == 0 {
                fold_first(v, x);
            } else {
                fold(v, x);
            }
        }
        eq *= F::ONE + tau[i] + x;
        if i + 1 < rounds {
            advance_tail(&mut tail);
        }
        r.push(x);
    }
    // No terminal evaluation is ever sent in the clear.
    let terminal = [a[0], b[0], c[0], carry, a[0] * b[0], delta];
    let mut last = commit_with(&backend(&terminal), &PRODUCT, &[], QUERY_BITS, rng, true)?;
    proof.extend_from_slice(&last.root());
    tr.absorb(b"terminal", &last.root());
    let eta = std::array::from_fn(|i| tr.field(b"link", i));
    let (form, offset) = link_form(&reduction, &r, &eta, n);
    let target = inner(&form, &w);
    proof.extend_from_slice(&target.to_bytes());
    tr.absorb(b"target", &target.to_bytes());
    let theta = tr.field(b"terminal-check", 0);
    let form1 = terminal_form(&eta, theta, eq);
    let target1 = target + offset + theta * running;
    let ctx0 = sha256(&[&tr.0, b"initial-opening"]);
    let ctx1 = sha256(&[&tr.0, b"terminal-opening"]);
    proof.extend_from_slice(&initial.prove(&backend(&form), target.into(), &ctx0)?);
    // Internal unchecked entry point permits adversarial-witness regression
    // tests; the public API only constructs honest circuit witnesses.
    proof.extend_from_slice(&last.prove_with(&backend(&form1), target1.into(), &ctx1, false)?);
    Ok(proof)
}

struct Reader<'a>(&'a [u8]);
impl<'a> Reader<'a> {
    fn take(&mut self, n: usize) -> Option<&'a [u8]> {
        let out = self.0.get(..n)?;
        self.0 = &self.0[n..];
        Some(out)
    }
    fn field(&mut self) -> Option<F> {
        Some(F::from_bytes(self.take(16)?.try_into().ok()?))
    }
    fn hash(&mut self) -> Option<Hash> {
        self.take(32)?.try_into().ok()
    }
}

/// Rejects malformed proofs, changed public statements and trailing bytes.
/// This is a research protocol, not a security-audited verifier.
pub fn verify(circuit: &Circuit, outputs: &[bool], context: &[u8], proof: &[u8]) -> bool {
    PreparedCircuit::new(circuit, outputs).is_ok_and(|prepared| prepared.verify(context, proof))
}
fn verify_prepared(prepared: &PreparedCircuit, context: &[u8], proof: &[u8]) -> Option<bool> {
    let reduction = &prepared.reduction;
    let (rounds, n) = (prepared.rounds, prepared.n);
    let (len0, len1) = (prepared.opening_len0, prepared.opening_len1);
    if proof.len() != MAGIC.len() + 32 + 48 * rounds + 32 + 16 + len0 + len1 {
        return Some(false);
    }
    let mut rd = Reader(proof);
    if rd.take(8)? != MAGIC {
        return Some(false);
    }
    let root = rd.hash()?;
    let mut tr = Transcript::start_digest(&prepared.statement_digest, context);
    tr.absorb(b"initial", &root);
    let tau: Vec<_> = (0..rounds).map(|i| tr.field(b"tau", i)).collect();
    let mut running = F::ZERO;
    let mut r = Vec::with_capacity(rounds);
    let mut eq = F::ONE;
    for (i, &t) in tau.iter().enumerate() {
        let msg = rd.take(48)?;
        let f: Vec<_> = msg
            .chunks_exact(16)
            .map(|b| F::from_bytes(b.try_into().unwrap()))
            .collect();
        tr.absorb(b"round", msg);
        let x = tr.field(b"fold", i);
        running = eval([f[0], running + f[1] + f[2], f[1], f[2]], x);
        eq *= F::ONE + t + x;
        r.push(x);
    }
    let root1 = rd.hash()?;
    tr.absorb(b"terminal", &root1);
    let eta = std::array::from_fn(|i| tr.field(b"link", i));
    let target = rd.field()?;
    tr.absorb(b"target", &target.to_bytes());
    let theta = tr.field(b"terminal-check", 0);
    let (form, offset) = link_form(&reduction, &r, &eta, n);
    let form1 = terminal_form(&eta, theta, eq);
    let ctx0 = sha256(&[&tr.0, b"initial-opening"]);
    let ctx1 = sha256(&[&tr.0, b"terminal-opening"]);
    let ok0 = verify_with(
        n,
        &[],
        &[],
        QUERY_BITS,
        &root,
        &backend(&form),
        target.into(),
        &ctx0,
        rd.take(len0)?,
    );
    let ok1 = verify_with(
        6,
        &PRODUCT,
        &[],
        QUERY_BITS,
        &root1,
        &backend(&form1),
        (target + offset + theta * running).into(),
        &ctx1,
        rd.take(len1)?,
    );
    Some(ok0 && ok1 && rd.0.is_empty())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::circuit::Gate;
    fn circuit() -> Circuit {
        Circuit {
            input_count: 3,
            gates: vec![Gate::And(0, 1), Gate::Xor(3, 2), Gate::Not(4)],
            outputs: vec![5, 3],
        }
    }
    #[test]
    fn preparation_preserves_proof_bytes_and_never_reuses_secrets() {
        let c = circuit();
        let inputs = [true, true, false];
        let outputs = [false, true];
        let prepared = PreparedCircuit::new(&c, &outputs).unwrap();
        let wires: Vec<_> = c
            .evaluate(&inputs)
            .unwrap()
            .into_iter()
            .map(|b| if b { F::ONE } else { F::ZERO })
            .collect();
        let legacy = prove_witness(
            &c,
            &wires,
            &outputs,
            b"prepared",
            &mut Rng::from_seed([93; 32]),
        )
        .unwrap();
        let cached = prepared
            .prove_with_rng(&inputs, b"prepared", &mut Rng::from_seed([93; 32]))
            .unwrap();
        assert_eq!(legacy, cached);
        assert!(prepared.verify(b"prepared", &cached));
        assert!(!prepared.verify(b"other", &cached));
        assert!(
            !PreparedCircuit::new(&c, &[true, true])
                .unwrap()
                .verify(b"prepared", &cached)
        );
        let fresh = prepared.prove(&inputs, b"prepared").unwrap();
        let fresh2 = prepared.prove(&inputs, b"prepared").unwrap();
        assert_ne!(fresh, fresh2);
        assert!(prepared.verify(b"prepared", &fresh));
        assert!(prepared.verify(b"prepared", &fresh2));
        assert!(prepared.prove(&[], b"").is_err());
        assert!(prepared.prove(&[false, true, false], b"").is_err());
    }
    #[test]
    fn honest_and_statement_binding() {
        let c = circuit();
        let p = prove(&c, &[true, true, false], &[false, true], b"test").unwrap();
        assert!(verify(&c, &[false, true], b"test", &p));
        assert!(!verify(&c, &[true, true], b"test", &p));
        assert!(!verify(&c, &[false, true], b"other", &p));
        let mut changed = c.clone();
        changed.gates[0] = Gate::Xor(0, 1);
        assert!(!verify(&changed, &[false, true], b"test", &p));
        assert!(prove(&c, &[true, true, false], &[true, true], b"test").is_err());
    }
    #[test]
    fn rejects_malformed_and_each_protocol_section() {
        let c = circuit();
        let outputs = [false, true];
        let p = prove(&c, &[true, true, false], &outputs, b"").unwrap();
        let (_, _, m, n) = shape(&c, &outputs).unwrap();
        let opening = 8 + 32 + 48 * m + 32 + 16;
        let len0 = Layout::new(n, &[], &[], QUERY_BITS).unwrap().proof_len();
        for i in [
            0,
            8,
            40,
            40 + 48 * m,
            opening - 16,
            opening,
            opening + len0 - 1,
            opening + len0,
            p.len() - 1,
        ] {
            let mut bad = p.clone();
            bad[i] ^= 1;
            assert!(!verify(&c, &outputs, b"", &bad), "tamper {i}");
        }
        for len in [0, 7, 8, 40, p.len() - 1] {
            assert!(!verify(&c, &outputs, b"", &p[..len]));
        }
        let mut extra = p;
        extra.push(0);
        assert!(!verify(&c, &outputs, b"", &extra));
    }
    #[test]
    fn affine_witness_forgery_fails_even_with_consistent_downstream_and() {
        let c = Circuit {
            input_count: 2,
            gates: vec![Gate::Xor(0, 1), Gate::Not(2), Gate::And(3, 0)],
            outputs: vec![4],
        };
        // Both forgeries satisfy every stored AND/input/output row; only the
        // commitment link's affine pullback detects the forged virtual wire.
        for (seed, w) in [
            (34, [F::ONE, F::ZERO, F::ZERO, F::ONE, F::ONE]), // false XOR
            (35, [F::ONE, F::ZERO, F::ONE, F::ONE, F::ONE]),  // false NOT
        ] {
            let p = prove_witness(
                &c,
                &w,
                &[true],
                b"affine-forgery",
                &mut Rng::from_seed([seed; 32]),
            )
            .unwrap();
            assert!(!verify(&c, &[true], b"affine-forgery", &p));
        }
    }
    #[test]
    fn malicious_witnesses_do_not_pass() {
        let c = circuit();
        let mut w = vec![F::ONE, F::ONE, F::ZERO, F::ZERO, F::ZERO, F::ONE]; // wrong AND, consistent downstream
        let p = prove_witness(&c, &w, &[true, false], b"", &mut Rng::from_seed([13; 32])).unwrap();
        assert!(!verify(&c, &[true, false], b"", &p));
        // Correct field arithmetic, but a non-Boolean input.
        w[0] = F::new(123, 9);
        w[3] = w[0];
        w[4] = w[3];
        w[5] = w[4] + F::ONE;
        let no_outputs = Circuit {
            outputs: vec![],
            ..c
        };
        let p = prove_witness(&no_outputs, &w, &[], b"", &mut Rng::from_seed([14; 32])).unwrap();
        assert!(!verify(&no_outputs, &[], b"", &p));
    }
    #[test]
    fn duplicate_wires_cancel_and_fresh_proofs_differ() {
        let c = Circuit {
            input_count: 1,
            gates: vec![Gate::Xor(0, 0)],
            outputs: vec![1],
        };
        let p = prove(&c, &[true], &[false], b"").unwrap();
        let q = prove(&c, &[true], &[false], b"").unwrap();
        assert_ne!(p, q);
        assert!(verify(&c, &[false], b"", &p));
        assert!(verify(&c, &[false], b"", &q));
    }
}

#[cfg(test)]
mod compatibility {
    use super::*;
    #[test]
    fn proofs_match_pre_leader_snapshot_byte_for_byte() {
        let expected = [
            "bd151791b1562fe171fb2ac56c325028bc63df95ebf6195ad16701c97d105e2e",
            "a8641fdc89f6d912bf0f92a5f155ab04e48eb6943fc29ce908f352aac6d32f74",
        ];
        for (mut c, want) in [
            Circuit {
                input_count: 2,
                gates: vec![crate::Gate::And(0, 1), crate::Gate::Not(2)],
                outputs: vec![3],
            },
            crate::keccak::keccak_f1600(),
        ]
        .into_iter()
        .zip(expected)
        {
            c.outputs.truncate(256);
            let input: Vec<_> = (0..c.input_count).map(|i| i % 3 == 0).collect();
            let bits = c.evaluate(&input).unwrap();
            let outputs: Vec<_> = c.outputs.iter().map(|&i| bits[i]).collect();
            let wires: Vec<_> = bits
                .iter()
                .map(|&b| if b { F::ONE } else { F::ZERO })
                .collect();
            let p = prove_witness(
                &c,
                &wires,
                &outputs,
                b"leader-compatibility",
                &mut Rng::from_seed([71; 32]),
            )
            .unwrap();
            let hash = sha256(&[&p])
                .iter()
                .map(|b| format!("{b:02x}"))
                .collect::<String>();
            assert_eq!(hash, want);
            assert!(verify(&c, &outputs, b"leader-compatibility", &p));
        }
    }
}
