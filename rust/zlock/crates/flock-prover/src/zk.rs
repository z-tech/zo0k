//! Experimental, independent zero-knowledge extension of native Flock.
//!
//! The packed witness, native zerocheck/lincheck, bit-transpose ring switch,
//! additive encoder, Merkle tree and recursive Ligerito opening are retained.
//! All deferred mask equations are certified by the same hiding commitment.
//! See `ZLOCK_PROTOCOL.md` for the construction and remaining security analysis.
//! This API proves circuit satisfiability; application public inputs must be
//! encoded into the supplied circuit. `context` binds a session, not outputs.
use flock_core::{
    challenger::{Challenger, FsChallenger},
    field::F128 as F,
    lincheck::{self, QuirkyPoint, zk_mask as lmask},
    pcs::{hiding, ring_switch as rs, zk_relations as relations},
    r1cs::{BlockR1cs, WitnessLayout},
    zerocheck::{self, zk_mask as zmask},
};
use serde::{Deserialize, Serialize};
use std::io::Read;

const TENSOR_BITS: usize = 128 * 128;

/// Only masked messages and the native hiding opening are serialized.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Proof {
    pub commitment: hiding::Commitment,
    pub zerocheck: zerocheck::ZerocheckProof,
    pub lincheck: lincheck::LincheckProof,
    pub ring_vectors: Vec<Vec<F>>,
    pub opening: relations::Proof,
}

/// Immutable public preprocessing. Validates and hashes the circuit once and
/// retains native CSC gather tables for repeated proofs and verification.
pub struct Setup {
    r1cs: BlockR1cs,
    digest: [u8; 32],
}
impl Setup {
    pub fn new(mut r1cs: BlockR1cs) -> Result<Self, String> {
        validate(&r1cs)?;
        let digest = statement_digest(&r1cs);
        r1cs.csc_cache = Default::default();
        r1cs.csc_lincheck_circuit();
        Ok(Self { r1cs, digest })
    }
    pub fn r1cs(&self) -> &BlockR1cs {
        &self.r1cs
    }
    pub fn prove(&self, packed: &[F], context: &[u8]) -> Result<Proof, String> {
        if packed.len() != 1usize << (self.r1cs.m - 7) {
            return Err("packed witness length".into());
        }
        let a = self.r1cs.apply_a_packed(packed);
        let b = self.r1cs.apply_b_packed(packed);
        self.prove_with_projections(packed, &a, &b, context)
    }
    /// Accepts native fused witness-generator projections. They are linked to
    /// the circuit by lincheck; this skips generic sparse matrix application.
    pub fn prove_with_projections(
        &self,
        packed: &[F],
        a: &[F],
        b: &[F],
        context: &[u8],
    ) -> Result<Proof, String> {
        prove_inner(
            &self.r1cs,
            packed,
            a,
            b,
            context,
            &self.digest,
            self.r1cs.csc_lincheck_circuit(),
        )
    }
    pub fn verify(&self, context: &[u8], proof: &Proof) -> bool {
        verify_inner(
            &self.r1cs,
            context,
            proof,
            &self.digest,
            self.r1cs.csc_lincheck_circuit(),
        )
        .unwrap_or(false)
    }
}

struct Layout {
    packed: usize,
    zc: usize,
    zc_len: usize,
    lc: usize,
    lc_len: usize,
    pi: usize,
    pads: usize,
    len: usize,
}
impl Layout {
    fn new(r: &BlockR1cs) -> Self {
        let packed = 1usize << (r.m - 7);
        let zc_len = 128 + 2 * (r.m - 6) + 2;
        let lc_len = 2 * (r.k_log - 6) + 64;
        let lc = packed + zc_len;
        let pi = lc + lc_len;
        Self {
            packed,
            zc: packed,
            zc_len,
            lc,
            lc_len,
            pi,
            pads: pi + 1,
            len: pi + 1 + 2 * TENSOR_BITS,
        }
    }
    fn products(&self) -> [relations::Product; 1] {
        [relations::Product {
            a: self.zc + self.zc_len - 2,
            b: self.zc + self.zc_len - 1,
            c: self.pi,
        }]
    }
    fn squares(&self) -> Vec<(usize, usize)> {
        (self.pads..self.len).map(|i| (i, i)).collect()
    }
}

fn validate(r: &BlockR1cs) -> Result<(), String> {
    if !(13..=27).contains(&r.m)
        || !(7..=r.m).contains(&r.k_log)
        || r.k_skip != 6
        || r.layout != WitnessLayout::RowMajor
    {
        return Err(
            "experimental Zlock supports row-major C=I circuits, 13<=m<=27, k_log>=7, k_skip=6"
                .into(),
        );
    }
    let k = 1usize << r.k_log;
    for matrix in [&r.a_0, &r.b_0, &r.c_0] {
        if matrix.num_rows != k
            || matrix.num_cols != k
            || matrix.rows.len() != k
            || matrix.rows.iter().flatten().any(|&i| i >= k)
        {
            return Err("malformed circuit matrix".into());
        }
    }
    if !r.c0_is_identity() || r.useful_bits > k || r.const_pin.is_some_and(|i| i >= r.useful_bits) {
        return Err("identity C, valid padding and constant column required".into());
    }
    // The upstream padding optimization assumes these rows are identically zero.
    if r.a_0.rows[r.useful_bits..]
        .iter()
        .chain(&r.b_0.rows[r.useful_bits..])
        .any(|row| !row.is_empty())
    {
        return Err("nonzero circuit rows in skipped padding".into());
    }
    Ok(())
}

fn random_fields(n: usize) -> Result<Vec<F>, String> {
    let mut bytes = vec![0u8; 16 * n];
    std::fs::File::open("/dev/urandom")
        .and_then(|mut f| f.read_exact(&mut bytes))
        .map_err(|e| e.to_string())?;
    Ok(bytes
        .chunks_exact(16)
        .map(|b| {
            F::new(
                u64::from_le_bytes(b[..8].try_into().unwrap()),
                u64::from_le_bytes(b[8..].try_into().unwrap()),
            )
        })
        .collect())
}

fn statement_digest(r: &BlockR1cs) -> [u8; 32] {
    // Recompute instead of trusting upstream's publicly mutable cached digest.
    let mut h = blake3::Hasher::new();
    for value in [
        r.m,
        r.k_log,
        r.k_skip,
        r.useful_bits,
        r.const_pin.unwrap_or(usize::MAX),
    ] {
        h.update(&(value as u64).to_le_bytes());
    }
    for matrix in [&r.a_0, &r.b_0, &r.c_0] {
        for row in &matrix.rows {
            h.update(&(row.len() as u64).to_le_bytes());
            for &col in row {
                h.update(&(col as u64).to_le_bytes());
            }
        }
    }
    *h.finalize().as_bytes()
}
fn transcript(digest: &[u8; 32], commitment: &hiding::Commitment, context: &[u8]) -> FsChallenger {
    let mut tr = FsChallenger::new(b"zlock-native-flock-v1");
    tr.observe_bytes(digest);
    tr.observe_bytes(blake3::hash(context).as_bytes());
    tr.observe_bytes(&commitment.root);
    tr.observe_bytes(&(commitment.payload_len as u64).to_le_bytes());
    tr
}

fn packed_bytes(values: &[F]) -> &[u8] {
    // F128 is the native two-u64 packed representation. All supported upstream
    // SIMD platforms are little-endian; reject others at compilation below.
    unsafe { std::slice::from_raw_parts(values.as_ptr().cast(), std::mem::size_of_val(values)) }
}
#[cfg(not(target_endian = "little"))]
compile_error!("native packed Zlock requires little-endian field storage");

struct Obligation {
    parts: Vec<(usize, Vec<F>)>,
    target: F,
}
impl Obligation {
    fn new(offset: usize, coefficients: Vec<F>, target: F) -> Self {
        Self {
            parts: vec![(offset, coefficients)],
            target,
        }
    }
    fn add(&mut self, offset: usize, coefficients: Vec<F>) {
        self.parts.push((offset, coefficients));
    }
}

fn frontend_links(
    l: &Layout,
    z: &zmask::DeferredClaim,
    lc: &lmask::DeferredClaim,
) -> Vec<Obligation> {
    let mut zk = z.terminal_linear_kernel();
    let product = zk.pop().unwrap();
    let mut a = Obligation::new(l.zc, zk, z.terminal_target());
    a.add(l.pi, vec![product]);
    let mut b = Obligation::new(l.lc, lc.terminal_kernel.clone(), lc.terminal_target);
    b.add(l.zc + l.zc_len - 2, lc.input_kernel.to_vec());
    vec![a, b]
}

fn claim_points(
    r: &BlockR1cs,
    z: &zmask::DeferredClaim,
    lc: &lmask::DeferredClaim,
) -> [QuirkyPoint; 2] {
    let x = r.x_ab_from_mlv(z.z, &z.rhos);
    [
        r.ab_claim_point(lc.claim.r_inner_skip, &lc.claim.r_inner_rest, &x.x_outer),
        r.c_claim_point(z.z, &z.eq_rest),
    ]
}
fn suffix(point: &QuirkyPoint) -> Vec<F> {
    point
        .x_inner_rest
        .iter()
        .chain(&point.x_outer)
        .copied()
        .collect()
}

/// Reduce each masked tensor in both orientations; its bit-pad coefficients
/// are Boolean-constrained by `zk_relations`, not treated as K-linear transpose.
fn ring_links(
    l: &Layout,
    points: &[QuirkyPoint; 2],
    z: &zmask::DeferredClaim,
    lc: &lmask::DeferredClaim,
    vectors: &[Vec<F>],
    tr: &mut FsChallenger,
) -> Result<Vec<Obligation>, String> {
    if vectors.len() != 2 || vectors.iter().any(|v| v.len() != 128) {
        return Err("masked ring vector shape".into());
    }
    let mut obligations = Vec::with_capacity(4);
    for (i, (point, vector)) in points.iter().zip(vectors).enumerate() {
        let coordinates = suffix(point);
        let weights = rs::build_claim_weights(point.z_skip, coordinates[0]);
        let value = if i == 0 { lc.claim.w } else { z.masked_c };
        let mut claim = Obligation::new(
            l.pads + i * TENSOR_BITS,
            zmask::tensor_pad_kernel(&weights, &[F::ZERO; 128])?,
            value + rs::inner_product(&weights, vector),
        );
        if i == 0 {
            claim.add(l.lc, lc.output_kernel.clone());
        } else {
            claim.add(l.zc, z.c_mask_kernel());
        }
        obligations.push(claim);
        tr.observe_label(b"zlock-masked-ring-v1");
        tr.observe_bytes(&(i as u64).to_le_bytes());
        tr.observe_f128_slice(vector);
        let rprime = tr.sample_f128_vec(7);
        let eq = lincheck::build_eq_table(&rprime);
        let tensor = lincheck::build_eq_table(&coordinates[1..]);
        let target = rs::inner_product(&rs::tensor_algebra_transpose(vector), &eq);
        let mut source = Obligation::new(0, rs::fold_b128_elems(&tensor, &eq), target);
        source.add(
            l.pads + i * TENSOR_BITS,
            zmask::tensor_pad_kernel(&[F::ZERO; 128], &eq)?,
        );
        obligations.push(source);
    }
    Ok(obligations)
}

fn aggregate(
    l: &Layout,
    obligations: &[Obligation],
    tr: &mut FsChallenger,
) -> (Vec<F>, F, [u8; 16]) {
    tr.observe_label(b"zlock-mask-obligations-v1");
    let mut form = vec![F::ZERO; l.len];
    let mut target = F::ZERO;
    for obligation in obligations {
        let weight = tr.sample_f128();
        target += weight * obligation.target;
        for (offset, coefficients) in &obligation.parts {
            for (out, &a) in form[*offset..*offset + coefficients.len()]
                .iter_mut()
                .zip(coefficients)
            {
                *out += weight * a;
            }
        }
    }
    let end = tr.sample_f128();
    let mut ctx = [0u8; 16];
    ctx[..8].copy_from_slice(&end.lo.to_le_bytes());
    ctx[8..].copy_from_slice(&end.hi.to_le_bytes());
    (form, target, ctx)
}

/// Fresh one-use masks are read from the OS for every call. The witness stays
/// packed (128 Boolean wires per field cell); only fixed-size tensor pads lift
/// into Boolean cells. No Bizook code or prover is called.
pub fn prove(r: &BlockR1cs, packed: &[F], context: &[u8]) -> Result<Proof, String> {
    validate(r)?;
    if packed.len() != 1usize << (r.m - 7) {
        return Err("packed witness length".into());
    }
    let a = r.apply_a_packed(packed);
    let b = r.apply_b_packed(packed);
    prove_inner(
        r,
        packed,
        &a,
        &b,
        context,
        &statement_digest(r),
        &r.sparse_lincheck_circuit(),
    )
}
#[allow(clippy::too_many_arguments)]
fn prove_inner(
    r: &BlockR1cs,
    packed: &[F],
    a: &[F],
    b: &[F],
    context: &[u8],
    digest: &[u8; 32],
    circuit: &dyn lincheck::LincheckCircuit,
) -> Result<Proof, String> {
    let l = Layout::new(r);
    if [packed.len(), a.len(), b.len()]
        .iter()
        .any(|&n| n != l.packed)
    {
        return Err("packed witness/projection length".into());
    }
    if a.iter()
        .zip(b)
        .zip(packed)
        .any(|((&a, &b), &z)| (a.lo & b.lo) != z.lo || (a.hi & b.hi) != z.hi)
    {
        return Err("unsatisfied circuit".into());
    }
    if let Some(col) = r.const_pin {
        if (0..r.n_outer()).any(|i| {
            let bit = i * r.k() + col;
            let word = packed[bit / 128];
            let half = if bit % 128 < 64 { word.lo } else { word.hi };
            (half >> (bit % 64)) & 1 == 0
        }) {
            return Err("constant wire is not one".into());
        }
    }
    let mut source = packed.to_vec();
    source.extend(random_fields(l.zc_len + l.lc_len)?);
    let zm = zmask::Mask::from_coefficients(r.m, &source[l.zc..l.lc])?;
    let lm = lmask::Mask::from_coefficients(r.k_log, r.k_skip, &source[l.lc..l.pi])?;
    source.push(zm.terminal[0] * zm.terminal[1]);
    let pads = [random_fields(128)?, random_fields(128)?];
    for pad in &pads {
        source.extend(zmask::tensor_pad_bits(pad)?);
    }
    let committed = relations::commit(&source, &l.products(), &l.squares())?;
    drop(source);
    let commitment = committed.commitment();
    let mut pc = transcript(digest, &commitment, context);
    let mut vc = transcript(digest, &commitment, context);
    let (zerocheck, private_z) = zmask::prove_capture(
        packed_bytes(&a),
        packed_bytes(&b),
        packed_bytes(packed),
        r.m,
        &r.padding_spec(),
        &zm,
        &mut pc,
    )?;
    let z = zmask::reduce(r.m, &zerocheck, &mut vc)?;
    let x = r.x_ab_from_mlv(private_z.raw.z, &private_z.raw.mlv_challenges);
    let (lincheck, private_l) = lmask::prove_block_major(
        packed,
        None,
        r.m,
        r.k_log,
        r.k_skip,
        r.useful_bits,
        circuit,
        &x,
        &lm,
        zm.terminal,
        lincheck::ZCaptureMode::PreSumcheck,
        &mut pc,
    )?;
    let lc = lmask::reduce(
        r.m, r.k_log, r.k_skip, circuit, &x, z.masked_a, z.masked_b, &lincheck, &mut vc,
    )?;
    let points = claim_points(r, &z, &lc);
    // Reuse the native lincheck outer fold for AB instead of scanning the
    // packed witness again. The captured table remains prover-private.
    let ab = rs::s_hat_v_from_z_vec(
        private_l
            .captured
            .as_deref()
            .ok_or("missing native lincheck capture")?,
        &lc.claim.r_inner_rest[1..],
    );
    // C's tensor was already produced by the native fused zerocheck round.
    let c = private_z
        .captured_c
        .ok_or("missing native zerocheck capture")?
        .s_hat_v_c;
    let raw_vectors = [ab, c];
    let ring_vectors: Vec<Vec<F>> = raw_vectors
        .iter()
        .zip(&pads)
        .map(|(v, p)| v.iter().zip(p).map(|(&x, &r)| x + r).collect())
        .collect();
    let mut obligations = frontend_links(&l, &z, &lc);
    obligations.extend(ring_links(&l, &points, &z, &lc, &ring_vectors, &mut vc)?);
    let (form, target, ctx) = aggregate(&l, &obligations, &mut vc);
    let opening = committed.open(&form, target, &ctx)?;
    Ok(Proof {
        commitment,
        zerocheck,
        lincheck,
        ring_vectors,
        opening,
    })
}

/// Verify all frontend, tensor-pad, nonlinear and native opening obligations.
/// No deferred relation is accepted without the final commitment check.
pub fn verify(r: &BlockR1cs, context: &[u8], proof: &Proof) -> bool {
    if validate(r).is_err() {
        return false;
    }
    verify_inner(
        r,
        context,
        proof,
        &statement_digest(r),
        &r.sparse_lincheck_circuit(),
    )
    .unwrap_or(false)
}
fn verify_inner(
    r: &BlockR1cs,
    context: &[u8],
    proof: &Proof,
    digest: &[u8; 32],
    circuit: &dyn lincheck::LincheckCircuit,
) -> Result<bool, String> {
    let l = Layout::new(r);
    if proof.commitment.payload_len != l.len + 4 {
        return Ok(false);
    }
    let mut tr = transcript(digest, &proof.commitment, context);
    let z = zmask::reduce(r.m, &proof.zerocheck, &mut tr)?;
    let x = r.x_ab_from_mlv(z.z, &z.rhos);
    let lc = lmask::reduce(
        r.m,
        r.k_log,
        r.k_skip,
        circuit,
        &x,
        z.masked_a,
        z.masked_b,
        &proof.lincheck,
        &mut tr,
    )?;
    let points = claim_points(r, &z, &lc);
    let mut obligations = frontend_links(&l, &z, &lc);
    obligations.extend(ring_links(
        &l,
        &points,
        &z,
        &lc,
        &proof.ring_vectors,
        &mut tr,
    )?);
    let (form, target, ctx) = aggregate(&l, &obligations, &mut tr);
    Ok(relations::verify(
        &proof.commitment,
        l.len,
        &l.products(),
        &l.squares(),
        &form,
        target,
        &ctx,
        &proof.opening,
    ))
}
