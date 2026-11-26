//! Experimental single-use hiding linear opening over Flock's native Ligerito.
//!
//! This is a new construction, not a complete ZK Flock prover. It reuses the
//! pinned Flock encoder, Merkle tree, sumcheck and recursive opening verbatim.
//! Random LOW-degree coefficients hide sampled leaves even at the unshifted
//! domain's zero point. A committed adjacent random bank makes all messages
//! after the first folding challenge functions of a masked vector.
//!
//! Privacy is statistical in the interactive ideal-commitment model: the first
//! folding challenge may be zero with probability 2^-128. Concrete adaptive
//! Merkle/Fiat–Shamir simulation remains a security obligation. See HIDING.md.
use super::commit::{self, PcsParams, ProverData};
use super::ligerito::{self, LigeritoProfile, LigeritoProof, LigeritoSecurityConfig, ProverConfig, VerifierConfig};
use crate::challenger::{Challenger, FsChallenger};
use crate::field::{F128, F256Unreduced};
use crate::merkle::{Hash, HashKind};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::io::Read;

const LOG_LANES: usize = 6;
const LANES: usize = 1 << LOG_LANES;
const PAYLOAD_LANES: usize = LANES / 2;
const PAD: usize = 512;
pub(super) const MAX_PAYLOAD: usize = 1 << 22;

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Commitment {
    pub root: Hash,
    pub payload_len: usize,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Proof {
    pub mask_claim: F128,
    pub ligerito: LigeritoProof,
}

struct Shape {
    coefficients: usize,
    total: usize,
    params: PcsParams,
    prover: ProverConfig,
    verifier: VerifierConfig,
}
impl Shape {
    fn new(n: usize) -> Result<Self, String> {
        if n == 0 || n > MAX_PAYLOAD { return Err("hiding payload length out of bounds".into()); }
        let coefficients = (PAD + n.div_ceil(PAYLOAD_LANES)).next_power_of_two();
        let total = coefficients * LANES;
        let m = total.trailing_zeros() as usize + super::LOG_PACKING;
        let security = LigeritoSecurityConfig::derive_profile(m, LigeritoProfile::Secure)?;
        let (mut prover, mut verifier) = security.to_prover_verifier_configs()?;
        if prover.initial_k != LOG_LANES || prover.queries[0] + 2 > PAD {
            return Err("hiding pad does not cover configured initial queries".into());
        }
        if prover.ood_samples.iter().any(|&n| n != 0) { return Err("hiding requires UDR without OOD samples".into()); }
        prover.merkle_hash = HashKind::Blake3;
        verifier.merkle_hash = HashKind::Blake3;
        let params = PcsParams { m, log_inv_rate: prover.log_inv_rates[0], log_batch_size: LOG_LANES,
            profile: LigeritoProfile::Secure, merkle_hash: HashKind::Blake3 };
        Ok(Self { coefficients, total, params, prover, verifier })
    }
    /// The lowest lane bit is the mask bit, matching native LSB sumcheck.
    fn payload_index(&self, i: usize) -> usize { (PAD + i / PAYLOAD_LANES) * LANES + 2 * (i % PAYLOAD_LANES) }
    fn basis(&self, form: &[F128]) -> Vec<F128> {
        let mut b = vec![F128::ZERO; self.total];
        for (i,&a) in form.iter().enumerate() {
            let p = self.payload_index(i); b[p] = a; b[p+1] = a;
        }
        b
    }
}

/// Opaque secret state, consumed by opening. No Clone or reusable opening API.
pub struct Committed {
    commitment: Commitment,
    shape: Shape,
    cells: Vec<F128>,
    data: ProverData,
}
impl Committed {
    pub fn commitment(&self) -> Commitment { self.commitment.clone() }
    pub fn padded_field_elements(&self) -> usize { self.shape.total }
    pub fn initial_queries(&self) -> usize { self.shape.prover.queries[0] }

    /// Opens one linear form. Consumes the commitment even if the claim is false.
    pub fn open(self, form: &[F128], target: F128, context: &[u8]) -> Result<Proof, String> {
        if form.len() != self.commitment.payload_len { return Err("hiding form length".into()); }
        let mut actual = F256Unreduced::ZERO;
        let mut masked = F256Unreduced::ZERO;
        for (i,&a) in form.iter().enumerate() {
            let p = self.shape.payload_index(i);
            actual ^= self.cells[p].mul_unreduced(a);
            masked ^= self.cells[p+1].mul_unreduced(a);
        }
        if actual.reduce() != target { return Err("false hiding linear claim".into()); }
        let mask_claim = masked.reduce();
        let mut challenger = transcript(&self.commitment, form, target, mask_claim, context);
        let basis = self.shape.basis(form);
        let inner = ligerito::recursive_prover_with_basis(&self.shape.prover, self.cells, basis,
            target + mask_claim, &self.data.codeword, &self.data.merkle_tree, &mut challenger);
        // This first message is essential: without pinning it, c_r could hide
        // a wrong target. The first factor table is duplicated across the pair.
        if inner.sumcheck_transcript.first().is_none_or(|m| m.u_0 != target || m.u_2 != F128::ZERO) {
            return Err("hiding first fold invariant".into());
        }
        Ok(Proof { mask_claim, ligerito: inner })
    }
}

/// Commit packed field cells with fresh OS entropy. The cells may already pack
/// 128 Boolean wires each; this layer does not expand them into field elements.
pub fn commit(payload: &[F128]) -> Result<Committed, String> {
    let mut seed = [0u8;32];
    std::fs::File::open("/dev/urandom").and_then(|mut f| f.read_exact(&mut seed))
        .map_err(|e| format!("hiding entropy: {e}"))?;
    commit_seeded(payload, seed)
}

fn commit_seeded(payload: &[F128], seed: [u8;32]) -> Result<Committed, String> {
    let shape = Shape::new(payload.len())?;
    let mut random = Random::new(seed);
    let mut cells = vec![F128::ZERO; shape.total];
    // All odd lanes contain a full independent mask, including zero padding.
    for p in (1..shape.total).step_by(2) { cells[p] = random.field(); }
    // Low-degree pads in every payload lane; the upper unused coefficients
    // remain zero, and are never implicitly treated as secret randomness.
    for row in 0..PAD {
        for lane in 0..PAYLOAD_LANES { cells[row*LANES+2*lane] = random.field(); }
    }
    for (i,&v) in payload.iter().enumerate() { cells[shape.payload_index(i)] = v; }
    let (c, data) = commit::commit(&cells, &shape.params);
    Ok(Committed { commitment: Commitment { root: c.root, payload_len: payload.len() }, shape, cells, data })
}

pub fn verify(commitment: &Commitment, form: &[F128], target: F128, context: &[u8], proof: &Proof) -> bool {
    if form.len() != commitment.payload_len { return false; }
    let Ok(shape) = Shape::new(commitment.payload_len) else { return false; };
    if proof.ligerito.sumcheck_transcript.first().is_none_or(|m| m.u_0 != target || m.u_2 != F128::ZERO) { return false; }
    let mut challenger = transcript(commitment, form, target, proof.mask_claim, context);
    let basis = shape.basis(form);
    // Existing native verifier contains assertions for internal layout contracts.
    // Keep malformed externally supplied proof objects outside that panic surface.
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        ligerito::recursive_verifier_with_basis(&shape.verifier, &proof.ligerito, &basis,
            target + proof.mask_claim, &commitment.root, &mut challenger)
    })).unwrap_or(false)
}

fn transcript(c: &Commitment, form: &[F128], target: F128, mask_claim: F128, context: &[u8]) -> FsChallenger {
    let mut ch = FsChallenger::with_hash(b"zlock-hiding-ligerito-v1", HashKind::Blake3);
    ch.observe_bytes(&(c.payload_len as u64).to_le_bytes());
    ch.observe_bytes(&c.root);
    ch.observe_bytes(&Sha256::digest(context));
    // Stream the complete public form into a fixed digest to avoid duplicating
    // it in the challenger; coefficient order is part of the statement.
    let mut h = Sha256::new();
    for &x in form { h.update(x.lo.to_le_bytes()); h.update(x.hi.to_le_bytes()); }
    ch.observe_bytes(&h.finalize());
    ch.observe_f128(target);
    ch.observe_f128(mask_claim);
    ch
}

struct Random { seed: [u8;32], counter: u64, spare: Option<F128> }
impl Random {
    fn new(seed: [u8;32]) -> Self { Self { seed, counter:0, spare:None } }
    fn field(&mut self) -> F128 {
        if let Some(v) = self.spare.take() { return v; }
        let mut h = Sha256::new(); h.update(b"zlock-hiding-random-v1"); h.update(self.seed); h.update(self.counter.to_le_bytes());
        self.counter += 1;
        let d = h.finalize();
        let f = |s: &[u8]| F128::new(u64::from_le_bytes(s[..8].try_into().unwrap()),u64::from_le_bytes(s[8..16].try_into().unwrap()));
        self.spare = Some(f(&d[16..])); f(&d[..16])
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn dot(a:&[F128],b:&[F128])->F128 { a.iter().zip(b).fold(F128::ZERO, |s,(&x,&y)|s+x*y) }
    #[test]
    fn native_roundtrip_and_statement_mutations() {
        let w:Vec<_>=(0..97).map(|i|F128::new(i*79+13,i)).collect();
        let a:Vec<_>=(0..w.len()).map(|i|F128::new(i as u64+1,3)).collect();
        let b=dot(&a,&w);
        let committed=commit_seeded(&w,[17;32]).unwrap();
        assert!(committed.initial_queries()+2 <= PAD);
        let c=committed.commitment();
        let proof=committed.open(&a,b,b"context").unwrap();
        assert!(verify(&c,&a,b,b"context",&proof));
        assert!(!verify(&c,&a,b+F128::ONE,b"context",&proof));
        assert!(!verify(&c,&a,b,b"other",&proof));
        let mut bad=proof.clone(); bad.mask_claim+=F128::ONE;
        assert!(!verify(&c,&a,b,b"context",&bad));
        let mut bad=proof.clone(); bad.ligerito.final_proof.yr[0]+=F128::ONE;
        assert!(!verify(&c,&a,b,b"context",&bad));
        let mut bad=proof; bad.ligerito.sumcheck_transcript.clear();
        assert!(!verify(&c,&a,b,b"context",&bad));
    }
    #[test]
    fn rejects_false_claim_and_uses_fresh_commitments() {
        let w=vec![F128::ONE;33];let a=vec![F128::ONE;33];
        let c=commit(&w).unwrap();let d=commit(&w).unwrap();
        assert_ne!(c.commitment(),d.commitment());
        assert!(c.open(&a,F128::ZERO,b"").is_err());
        assert!(Shape::new(0).is_err()); assert!(Shape::new(MAX_PAYLOAD+1).is_err());
    }
    #[test]
    fn low_degree_pad_rank_includes_zero_domain_point() {
        // Obtain the actual native encoder's pad-column evaluation matrix.
        // Any prefix t coefficients span degree<t on this unshifted domain.
        use crate::ntt::AdditiveNttF128;
        let ntt=AdditiveNttF128::standard(5);
        let points=[0usize,1,3,7,16,23,30,31];
        let mut matrix=vec![vec![F128::ZERO;8];8];
        for j in 0..8 {
            let mut coeff=vec![F128::ZERO;32];coeff[j]=F128::ONE;
            ntt.forward_transform(&mut coeff);
            for (i,&p) in points.iter().enumerate(){matrix[i][j]=coeff[p];}
        }
        for col in 0..8 {
            let pivot=(col..8).find(|&i|matrix[i][col]!=F128::ZERO).expect("full pad rank");
            matrix.swap(col,pivot);let inv=matrix[col][col].inv();
            for j in col..8 {matrix[col][j]*=inv;}
            for i in 0..8 {if i!=col {let scale=matrix[i][col];for j in col..8 {let v=matrix[col][j];matrix[i][j]+=scale*v;}}}
        }
    }
}
