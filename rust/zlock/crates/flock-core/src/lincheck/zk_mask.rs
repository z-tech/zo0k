//! Experimental masking of native Flock lincheck. This module only reduces
//! claims: independent hiding commitments must bind every mask and certify the
//! returned linear links before a composed verifier may accept.
use super::{
    Challenger, F128 as F, LincheckCircuit, LincheckClaim, LincheckProof, QuirkyPoint,
    RootFoldSource, ZCaptureMode,
};
use serde::{Deserialize, Serialize};

/// Independently uniform, one-use cells, committed before lincheck starts.
#[derive(Clone)]
pub struct Mask {
    /// Per-round masks of q(1) and q(infinity).
    pub rounds: Vec<[F; 2]>,
    /// Independent mask on the native length-2^k_skip z_partial vector.
    pub partial: Vec<F>,
}
impl Mask {
    pub fn from_coefficients(k_log: usize, k_skip: usize, cells: &[F]) -> Result<Self, String> {
        if k_skip > k_log || k_log >= usize::BITS as usize || k_skip > 8 {
            return Err("lincheck mask dimension".into());
        }
        let rounds = k_log - k_skip;
        if cells.len() != 2 * rounds + (1 << k_skip) {
            return Err("lincheck mask coefficient length".into());
        }
        Ok(Self {
            rounds: cells[..2 * rounds]
                .chunks_exact(2)
                .map(|v| [v[0], v[1]])
                .collect(),
            partial: cells[2 * rounds..].to_vec(),
        })
    }
    pub fn coefficients(&self) -> Vec<F> {
        self.rounds
            .iter()
            .flatten()
            .chain(&self.partial)
            .copied()
            .collect()
    }
    pub fn final_mask(&self, initial: F, rhos: &[F]) -> F {
        assert_eq!(rhos.len(), self.rounds.len());
        self.rounds
            .iter()
            .zip(rhos)
            .fold(initial, |carry, (&[a, b], &r)| {
                carry * r + a + b * r * (F::ONE + r)
            })
    }
}

struct Adapter<'a, C> {
    inner: &'a mut C,
    mask: &'a Mask,
    input_masks: [F; 2],
    alpha: Option<F>,
    beta_pending: bool,
    carry: F,
    scalars: Vec<F>,
    partial: Option<Vec<F>>,
    rhos: Vec<F>,
}
impl<C: Challenger> Challenger for Adapter<'_, C> {
    fn observe_label(&mut self, label: &[u8]) {
        assert_eq!(label, b"flock-lincheck-v0");
        self.inner.observe_label(b"flock-zk-lincheck-v1");
    }
    fn observe_bytes(&mut self, bytes: &[u8]) {
        self.inner.observe_bytes(bytes);
    }
    fn observe_f128(&mut self, value: F) {
        let i = self.scalars.len();
        assert!(i < 2 * self.mask.rounds.len());
        let masked =
            value + self.mask.rounds[i / 2][i % 2] + if i % 2 == 0 { self.carry } else { F::ZERO };
        self.inner.observe_f128(masked);
        self.scalars.push(masked);
    }
    fn observe_f128_slice(&mut self, values: &[F]) {
        assert!(self.partial.is_none());
        assert_eq!(values.len(), self.mask.partial.len());
        let values: Vec<_> = values
            .iter()
            .zip(&self.mask.partial)
            .map(|(&a, &b)| a + b)
            .collect();
        self.inner.observe_f128_slice(&values);
        self.partial = Some(values);
    }
    fn sample_f128(&mut self) -> F {
        let x = self.inner.sample_f128();
        if self.alpha.is_none() {
            self.alpha = Some(x);
            self.carry = x * self.input_masks[0] + self.input_masks[1];
        } else if self.beta_pending {
            self.beta_pending = false;
        } else if self.partial.is_none() {
            let i = self.rhos.len();
            assert_eq!(self.scalars.len(), 2 * (i + 1));
            let [a, b] = self.mask.rounds[i];
            self.carry = self.carry * x + a + b * x * (F::ONE + x);
            self.rhos.push(x);
        }
        x
    }
}

/// Contains raw captured witness folds. Never serialize this output.
pub struct PrivateClaim {
    pub raw: LincheckClaim,
    pub captured: Option<Vec<F>>,
    pub capture_mode: ZCaptureMode,
    pub terminal_mask: F,
}

fn validate(
    m: usize,
    k_log: usize,
    k_skip: usize,
    useful_bits: usize,
    circuit: &dyn LincheckCircuit,
    x: &QuirkyPoint,
    mask: &Mask,
) -> Result<(), String> {
    if m < k_log
        || k_skip > k_log
        || k_skip > 8
        || m >= usize::BITS as usize
        || k_log >= usize::BITS as usize
    {
        return Err("lincheck dimensions".into());
    }
    if mask.rounds.len() != k_log - k_skip
        || mask.partial.len() != 1 << k_skip
        || circuit.n_cols() != 1 << k_log
        || useful_bits > 1 << k_log
        || x.x_inner_rest.len() != k_log - k_skip
        || x.x_outer.len() != m - k_log
    {
        return Err("lincheck shape".into());
    }
    if circuit.const_pin_col().is_some_and(|i| i >= 1 << k_log) {
        return Err("constant column".into());
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn prove_inner<C: Challenger>(
    z: super::PackedZ<'_>,
    m: usize,
    k_log: usize,
    k_skip: usize,
    useful_bits: usize,
    circuit: &dyn LincheckCircuit,
    x: &QuirkyPoint,
    mask: &Mask,
    input_masks: [F; 2],
    capture: ZCaptureMode,
    c: &mut C,
) -> Result<(LincheckProof, PrivateClaim), String> {
    validate(m, k_log, k_skip, useful_bits, circuit, x, mask)?;
    let mut adapter = Adapter {
        inner: c,
        mask,
        input_masks,
        alpha: None,
        beta_pending: circuit.const_pin_col().is_some(),
        carry: F::ZERO,
        scalars: vec![],
        partial: None,
        rhos: vec![],
    };
    let (mut proof, raw, captured, capture_mode) = super::prove_padded_inner(
        z,
        m,
        k_log,
        k_skip,
        useful_bits,
        circuit,
        x,
        capture,
        &mut adapter,
    );
    proof.rounds = adapter
        .scalars
        .chunks_exact(2)
        .map(|v| (v[0], v[1]))
        .collect();
    proof.z_partial = adapter.partial.take().expect("native partial vector");
    Ok((
        proof,
        PrivateClaim {
            raw,
            captured,
            capture_mode,
            terminal_mask: adapter.carry,
        },
    ))
}

/// Uses native stripe-packed optimized folding and fused sumcheck kernels.
#[allow(clippy::too_many_arguments)]
pub fn prove<C: Challenger>(
    z: &[u8],
    m: usize,
    k_log: usize,
    k_skip: usize,
    useful_bits: usize,
    circuit: &dyn LincheckCircuit,
    x: &QuirkyPoint,
    mask: &Mask,
    input_masks: [F; 2],
    capture: ZCaptureMode,
    c: &mut C,
) -> Result<(LincheckProof, PrivateClaim), String> {
    if m < 3 || m >= usize::BITS as usize || z.len() != (1usize << m) / 8 {
        return Err("packed stripe length".into());
    }
    prove_inner(
        super::PackedZ::LincheckStripe(z),
        m,
        k_log,
        k_skip,
        useful_bits,
        circuit,
        x,
        mask,
        input_masks,
        capture,
        c,
    )
}

/// Preserves native block-major/root-DAG folding and Fold8-tail capture reuse.
#[allow(clippy::too_many_arguments)]
pub fn prove_block_major<C: Challenger>(
    z: &[F],
    roots: Option<&RootFoldSource>,
    m: usize,
    k_log: usize,
    k_skip: usize,
    useful_bits: usize,
    circuit: &dyn LincheckCircuit,
    x: &QuirkyPoint,
    mask: &Mask,
    input_masks: [F; 2],
    capture: ZCaptureMode,
    c: &mut C,
) -> Result<(LincheckProof, PrivateClaim), String> {
    if m < 7 || k_log < 7 || m >= usize::BITS as usize || z.len() != (1usize << m) / 128 {
        return Err("packed block length".into());
    }
    prove_inner(
        super::PackedZ::BlockMajor(z, roots),
        m,
        k_log,
        k_skip,
        useful_bits,
        circuit,
        x,
        mask,
        input_masks,
        capture,
        c,
    )
}

/// Public reduction output. The terminal linear relation is
/// `<input_kernel,[r_a,r_b]> + <terminal_kernel,mask> = terminal_target`.
/// The output value `claim.w` has mask `<output_kernel,mask>`; downstream
/// ring-switch must link the unmasked value to the original commitment.
pub struct DeferredClaim {
    pub claim: LincheckClaim,
    pub alpha: F,
    pub input_kernel: [F; 2],
    pub terminal_kernel: Vec<F>,
    pub terminal_target: F,
    pub output_kernel: Vec<F>,
}
impl DeferredClaim {
    pub fn terminal_residual(&self, mask: &Mask, input_masks: [F; 2]) -> F {
        super::inner_product(&self.terminal_kernel, &mask.coefficients())
            + self.input_kernel[0] * input_masks[0]
            + self.input_kernel[1] * input_masks[1]
            + self.terminal_target
    }
}

/// Replay native sumcheck arithmetic but defer its masked terminal link.
/// Success is NOT verification: certify the returned linear relation using
/// the independently bound hidden mask cells before accepting a composed proof.
#[allow(clippy::too_many_arguments)]
pub fn reduce<C: Challenger>(
    m: usize,
    k_log: usize,
    k_skip: usize,
    circuit: &dyn LincheckCircuit,
    x: &QuirkyPoint,
    masked_a: F,
    masked_b: F,
    p: &LincheckProof,
    c: &mut C,
) -> Result<DeferredClaim, String> {
    if m < k_log
        || k_skip > k_log
        || k_skip > 8
        || m >= usize::BITS as usize
        || k_log >= usize::BITS as usize
    {
        return Err("lincheck dimensions".into());
    }
    let n = k_log - k_skip;
    let ell = 1 << k_skip;
    if x.x_inner_rest.len() != n
        || x.x_outer.len() != m - k_log
        || circuit.n_cols() != 1 << k_log
        || p.rounds.len() != n
        || p.z_partial.len() != ell
    {
        return Err("lincheck proof shape".into());
    }
    c.observe_label(b"flock-zk-lincheck-v1");
    let alpha = c.sample_f128();
    let eq = super::build_quirky_eq_table(x.z_skip, &x.x_inner_rest, k_skip);
    let mut comb = circuit.fold_alpha_batched(alpha, &eq);
    if comb.len() != 1 << k_log {
        return Err("circuit fold shape".into());
    }
    let mut running = alpha * masked_a + masked_b;
    if let Some(col) = circuit.const_pin_col() {
        if col >= comb.len() {
            return Err("constant column".into());
        }
        let beta = c.sample_f128();
        comb[col] += beta;
        running += beta;
    }
    let mut rhos = Vec::with_capacity(n);
    for &(e1, ei) in &p.rounds {
        c.observe_f128(e1);
        c.observe_f128(ei);
        let r = c.sample_f128();
        let e0 = running + e1;
        running = ei * r * r + (e0 + e1 + ei) * r + e0;
        super::sumcheck_bind_top_in_place_par(&mut comb, r);
        rhos.push(r);
    }
    c.observe_f128_slice(&p.z_partial);
    let target = running + super::inner_product(&comb, &p.z_partial);
    let skip = c.sample_f128();
    let lambda = super::lagrange_weights_naive(k_skip, skip);
    let w = super::inner_product(&lambda, &p.z_partial);
    let mut terminal_kernel = vec![F::ZERO; 2 * n + ell];
    let mut carry = F::ONE;
    for i in (0..n).rev() {
        let r = rhos[i];
        terminal_kernel[2 * i] = carry;
        terminal_kernel[2 * i + 1] = carry * r * (F::ONE + r);
        carry *= r;
    }
    terminal_kernel[2 * n..].copy_from_slice(&comb);
    let mut output_kernel = vec![F::ZERO; 2 * n];
    output_kernel.extend(lambda);
    rhos.reverse();
    Ok(DeferredClaim {
        claim: LincheckClaim {
            r_inner_skip: skip,
            r_inner_rest: rhos,
            w,
        },
        alpha,
        input_kernel: [alpha * carry, carry],
        terminal_kernel,
        terminal_target: target,
        output_kernel,
    })
}

/// Private, one-use uniform masks, precommitted before upstream challenges.
/// Commitment order `[r_a,r_b,a_0,b_0,...,a_(d-1),b_(d-1),p_0,...]`.
/// The first two cells must equal masked zerocheck's terminal A/B pads.
#[derive(Clone, Debug)]
pub struct MaskWitness {
    pub terminal_a_pad: F,
    pub terminal_b_pad: F,
    pub rounds: Vec<[F; 2]>,
    pub partial: Vec<F>,
}
impl MaskWitness {
    pub fn from_coefficients(k_log: usize, k_skip: usize, cells: &[F]) -> Result<Self, String> {
        if cells.len() < 2 {
            return Err("mask coefficient length".into());
        }
        let local = Mask::from_coefficients(k_log, k_skip, &cells[2..])?;
        Ok(Self {
            terminal_a_pad: cells[0],
            terminal_b_pad: cells[1],
            rounds: local.rounds,
            partial: local.partial,
        })
    }
    pub fn coefficients(&self) -> Vec<F> {
        [self.terminal_a_pad, self.terminal_b_pad]
            .into_iter()
            .chain(self.rounds.iter().flatten().chain(&self.partial).copied())
            .collect()
    }
    fn local(&self) -> Mask {
        Mask {
            rounds: self.rounds.clone(),
            partial: self.partial.clone(),
        }
    }
    fn input(&self) -> [F; 2] {
        [self.terminal_a_pad, self.terminal_b_pad]
    }
}

/// Distinct type prevents accidental native non-hiding verifier use.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct MaskedLincheckProof {
    pub rounds: Vec<(F, F)>,
    pub z_partial: Vec<F>,
}

/// Pending equation `dot(coefficients,committed_masks)==target`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LinearObligation {
    pub coefficients: Vec<F>,
    pub target: F,
}

/// The unmasked `private_claim` is private prover state, never public proof.
#[derive(Clone, Debug)]
pub struct MaskedProverOutput {
    pub proof: MaskedLincheckProof,
    pub masked_claim: LincheckClaim,
    pub private_claim: LincheckClaim,
}
fn output(proof: LincheckProof, private_claim: LincheckClaim, k_skip: usize) -> MaskedProverOutput {
    let lambda = super::lagrange_weights_naive(k_skip, private_claim.r_inner_skip);
    let masked_claim = LincheckClaim {
        w: super::inner_product(&lambda, &proof.z_partial),
        ..private_claim.clone()
    };
    MaskedProverOutput {
        proof: MaskedLincheckProof {
            rounds: proof.rounds,
            z_partial: proof.z_partial,
        },
        masked_claim,
        private_claim,
    }
}

/// Original striped-witness optimized prover with transcript masking.
#[allow(clippy::too_many_arguments)]
pub fn prove_masked_padded<C: Challenger>(
    z: &[u8],
    m: usize,
    k_log: usize,
    k_skip: usize,
    useful_bits: usize,
    circuit: &dyn LincheckCircuit,
    point: &QuirkyPoint,
    masks: &MaskWitness,
    challenger: &mut C,
) -> Result<MaskedProverOutput, String> {
    if m < k_log || m - k_log < 3 {
        return Err("stripe outer dimension".into());
    }
    let (proof, private) = prove(
        z,
        m,
        k_log,
        k_skip,
        useful_bits,
        circuit,
        point,
        &masks.local(),
        masks.input(),
        ZCaptureMode::None,
        challenger,
    )?;
    Ok(output(proof, private.raw, k_skip))
}

/// Preserves block-major root-DAG folding and the selected Fold8 capture.
/// Capture and unmasked claim are private prover state.
#[allow(clippy::too_many_arguments)]
pub fn prove_masked_block_major_with_roots<C: Challenger>(
    z: &[F],
    roots: Option<&RootFoldSource>,
    m: usize,
    k_log: usize,
    k_skip: usize,
    useful_bits: usize,
    circuit: &dyn LincheckCircuit,
    point: &QuirkyPoint,
    masks: &MaskWitness,
    capture: ZCaptureMode,
    challenger: &mut C,
) -> Result<(MaskedProverOutput, Option<Vec<F>>, ZCaptureMode), String> {
    let (proof, private) = prove_block_major(
        z,
        roots,
        m,
        k_log,
        k_skip,
        useful_bits,
        circuit,
        point,
        &masks.local(),
        masks.input(),
        capture,
        challenger,
    )?;
    Ok((
        output(proof, private.raw, k_skip),
        private.captured,
        private.capture_mode,
    ))
}

/// Original block-major path plus private pre-sumcheck fold capture.
#[allow(clippy::too_many_arguments)]
pub fn prove_masked_padded_capture_z_vec_block_major<C: Challenger>(
    z: &[F],
    m: usize,
    k_log: usize,
    k_skip: usize,
    useful_bits: usize,
    circuit: &dyn LincheckCircuit,
    point: &QuirkyPoint,
    masks: &MaskWitness,
    challenger: &mut C,
) -> Result<(MaskedProverOutput, Vec<F>), String> {
    let (result, capture, _) = prove_masked_block_major_with_roots(
        z,
        None,
        m,
        k_log,
        k_skip,
        useful_bits,
        circuit,
        point,
        masks,
        ZCaptureMode::PreSumcheck,
        challenger,
    )?;
    Ok((result, capture.expect("native pre-sumcheck capture")))
}

/// Success means only that transcript reduction completed. A composed
/// verifier must discharge these mask relations and the hidden witness link.
#[derive(Clone, Debug)]
pub struct MaskedReduction {
    pub masked_claim: LincheckClaim,
    pub terminal_consistency: LinearObligation,
    pub output_mask_coefficients: Vec<F>,
}
#[allow(clippy::too_many_arguments)]
pub fn reduce_masked<C: Challenger>(
    m: usize,
    k_log: usize,
    k_skip: usize,
    circuit: &dyn LincheckCircuit,
    point: &QuirkyPoint,
    v_a_masked: F,
    v_b_masked: F,
    proof: &MaskedLincheckProof,
    challenger: &mut C,
) -> Result<MaskedReduction, String> {
    let native = LincheckProof {
        rounds: proof.rounds.clone(),
        z_partial: proof.z_partial.clone(),
    };
    let r = reduce(
        m, k_log, k_skip, circuit, point, v_a_masked, v_b_masked, &native, challenger,
    )?;
    let coefficients = r
        .input_kernel
        .into_iter()
        .chain(r.terminal_kernel)
        .collect();
    let output_mask_coefficients = [F::ZERO; 2].into_iter().chain(r.output_kernel).collect();
    Ok(MaskedReduction {
        masked_claim: r.claim,
        terminal_consistency: LinearObligation {
            coefficients,
            target: r.terminal_target,
        },
        output_mask_coefficients,
    })
}

/// Uniform 128x128 binary tensor pad, in native polynomial-basis layout.
/// Commit all 16,384 bits and separately prove bitness. The transpose is
/// F2-linear, not F128-linear on a vector of 128 unrestricted field cells.
#[derive(Clone, Debug)]
pub struct TensorPad {
    rows: [F; 128],
}
impl TensorPad {
    pub fn from_rows(rows: [F; 128]) -> Self {
        Self { rows }
    }
    pub fn rows(&self) -> &[F; 128] {
        &self.rows
    }
    pub fn bits(&self) -> Vec<F> {
        self.rows
            .iter()
            .flat_map(|r| {
                (0..128).map(move |j| {
                    F::new(
                        if j < 64 {
                            (r.lo >> j) & 1
                        } else {
                            (r.hi >> (j - 64)) & 1
                        },
                        0,
                    )
                })
            })
            .collect()
    }
    pub fn mask(&self, tensor: &[F]) -> Result<Vec<F>, String> {
        if tensor.len() != 128 {
            return Err("ring-switch tensor length".into());
        }
        Ok(tensor.iter().zip(self.rows).map(|(&v, p)| v + p).collect())
    }
    pub fn transposed(&self) -> Vec<F> {
        crate::pcs::ring_switch::tensor_algebra_transpose(&self.rows)
    }
}
fn basis(bit: usize) -> F {
    if bit < 64 {
        F::new(1u64 << bit, 0)
    } else {
        F::new(0, 1u64 << (bit - 64))
    }
}
/// Linear form for `dot(weights,pad.rows())` on row-major committed bits.
pub fn tensor_row_coefficients(weights: &[F]) -> Result<Vec<F>, String> {
    if weights.len() != 128 {
        return Err("tensor weights length".into());
    }
    Ok(weights
        .iter()
        .flat_map(|&w| (0..128).map(move |j| w * basis(j)))
        .collect())
}
/// Linear form for `dot(weights,transpose(pad.rows()))` on the same bits.
/// This link requires a separate proof that the committed cells are Boolean.
pub fn tensor_transpose_coefficients(weights: &[F]) -> Result<Vec<F>, String> {
    if weights.len() != 128 {
        return Err("tensor weights length".into());
    }
    Ok((0..128)
        .flat_map(|i| weights.iter().map(move |&w| w * basis(i)))
        .collect())
}
