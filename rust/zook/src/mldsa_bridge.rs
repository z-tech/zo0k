//! Native-q terminal for the complete credential frontend.
//!
//! The witness is committed as base-field coordinates next to an equally long
//! uniformly random mask `r`, as the two halves of one zo0k commitment. The
//! opening proves one batched linear claim on the pair `(w, r)`; the first
//! folded variable selects between the halves, so every later prover message
//! is a function of `(1-g)*w + g*r`. Zero knowledge therefore comes from the
//! mask and from random pad coefficients in every witness column, and the
//! opening itself is zo0k's standard (non-ZK) mode in the unique-decoding
//! regime. See `DESIGN.md` for the argument and its assumptions.
use crate::{
    algebra::{
        embedding::Basefield,
        linear_form::LinearForm,
        multilinear_extend,
        ntt::{self, ReedSolomon},
    },
    hash,
    mldsa_q6::{base_engine, dot_base, extension_engine, q_to_u32, Q, Q6, P},
    protocols::{
        params::{
            DecodingRegime, FoldingFactor, Mode, PowBudget, ProtocolConfig, RateSchedule,
            SecuritySpec, TuningSpec,
        },
        zook::CommittedWitness,
    },
    transcript::{
        codecs::Empty, DomainSeparator, Proof, ProverState, VerifierMessage, VerifierState,
    },
};
use ark_ff::{AdditiveGroup, BigInt, Field, Fp};
use ark_std::rand::{rngs::StdRng, RngCore, SeedableRng};
use core::marker::PhantomData;
use std::sync::{Arc, Once};
type Config = ProtocolConfig<Basefield<Q6>>;
type Sponge = spongefish::instantiations::Hash<sha2::Sha256>;
/// Rows per mask column that carry fresh public coefficients (see `DESIGN.md`).
const MASK_ROWS: usize = 4;
/// Default configured security target in bits; no proof of work is used.
pub const SECURITY_BITS: u32 = 110;

fn env(key: &str, default: u32) -> u32 {
    std::env::var(key)
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(default)
}

pub struct Setup {
    pub n: usize,
    pub triples: Vec<[usize; 3]>,
    pub members: Vec<usize>,
    /// Committed length: witness half followed by mask half.
    pub size: usize,
    /// Number of witness columns (and of mask columns).
    pub columns: usize,
    /// Coefficients per column polynomial.
    pub chunk: usize,
    /// Random pad coefficients at the top of every witness column.
    pub pad: usize,
    pub security: u32,
    /// Direct final step and minimum base-case size (log2) used by this setup.
    pub direct: bool,
    pub base: usize,
    pub config: Config,
}
pub struct State {
    ps: ProverState<Sponge>,
    committed: CommittedWitness<Basefield<Q6>>,
    values: Vec<Q6>,
    mask: Vec<u32>,
}
/// Public form on the committed pair `(w, r)`: `lambda * form` on the witness
/// half and `form + mask rows` on the mask half. The prover only accumulates
/// it; the dense vector is built on first evaluation (verifier side).
pub struct Form {
    form: Vec<Q6>,
    rows: Vec<(usize, Q6)>,
    lambda: Q6,
    dense: std::sync::OnceLock<Vec<Q6>>,
    cache: std::sync::Mutex<Option<(Vec<Q6>, Vec<Q6>)>>,
}
impl Form {
    pub fn new(form: Vec<Q6>, rows: Vec<(usize, Q6)>, lambda: Q6) -> Self {
        assert!(form.len().is_power_of_two());
        Self {
            form,
            rows,
            lambda,
            dense: std::sync::OnceLock::new(),
            cache: std::sync::Mutex::new(None),
        }
    }
    fn dense(&self) -> &[Q6] {
        self.dense.get_or_init(|| {
            let mut v = vec![Q6::ZERO; 2 * self.form.len()];
            self.accumulate(&mut v, Q6::ONE);
            v
        })
    }
}
impl LinearForm<Q6> for Form {
    fn size(&self) -> usize {
        2 * self.form.len()
    }
    fn accumulate(&self, out: &mut [Q6], scalar: Q6) {
        let half = self.form.len();
        let (witness, mask) = out.split_at_mut(half);
        let scaled = scalar * self.lambda;
        if scalar == Q6::ONE {
            for ((w, m), c) in witness.iter_mut().zip(mask.iter_mut()).zip(&self.form) {
                *w += scaled * *c;
                *m += *c;
            }
        } else {
            for ((w, m), c) in witness.iter_mut().zip(mask.iter_mut()).zip(&self.form) {
                *w += scaled * *c;
                *m += scalar * *c;
            }
        }
        for &(i, c) in &self.rows {
            mask[i] += scalar * c;
        }
    }
    fn mle_evaluate(&self, point: &[Q6]) -> Q6 {
        let vector = self.dense();
        assert_eq!(vector.len(), 1usize << point.len());
        let k = point
            .iter()
            .rposition(|x| *x != Q6::ZERO && *x != Q6::ONE)
            .map_or(0, |i| i + 1);
        if k == point.len() {
            return multilinear_extend(vector, point);
        }
        let index = point[k..]
            .iter()
            .fold(0, |i, x| 2 * i + usize::from(*x == Q6::ONE));
        if k == 0 {
            return vector[index];
        }
        let mut cache = self.cache.lock().unwrap();
        if cache
            .as_ref()
            .is_none_or(|(prefix, _)| prefix != &point[..k])
        {
            let mut values = vector.to_vec();
            for &r in &point[..k] {
                let half = values.len() / 2;
                for i in 0..half {
                    values[i] = values[i] + (values[i + half] - values[i]) * r;
                }
                values.truncate(half);
            }
            *cache = Some((point[..k].to_vec(), values));
        }
        cache.as_ref().unwrap().1[index]
    }
}
fn init() {
    static ONCE: Once = Once::new();
    ONCE.call_once(|| {
        if std::env::var("ZQ_SLOW_NTT").is_ok() {
            ntt::NTT.insert(Arc::new(base_engine()) as Arc<dyn ReedSolomon<Q>>);
            ntt::NTT.insert(Arc::new(extension_engine()) as Arc<dyn ReedSolomon<Q6>>);
        } else {
            ntt::NTT.insert(Arc::new(crate::mldsa_ntt::FastQ) as Arc<dyn ReedSolomon<Q>>);
            ntt::NTT.insert(Arc::new(crate::mldsa_ntt::FastQ6) as Arc<dyn ReedSolomon<Q6>>);
        }
    });
}
fn claim_hash(context: &[u8; 32], a: &[Q6], b: Q6) -> [u8; 32] {
    use sha2::{Digest, Sha256};
    let mut h = Sha256::new();
    h.update(b"mdoc-q6-public-claim-v2");
    h.update(context);
    h.update((a.len() as u64).to_le_bytes());
    for &x in a {
        h.update(crate::mldsa_q6::encode(x));
    }
    h.update(crate::mldsa_q6::encode(b));
    h.finalize().into()
}
/// Uniform base-field elements from a ChaCha stream seeded by `rng`.
fn random_base(rng: &mut impl RngCore, count: usize) -> Vec<u32> {
    let mut seed = [0u8; 32];
    rng.fill_bytes(&mut seed);
    let mut fast = StdRng::from_seed(seed);
    let mut out = Vec::with_capacity(count);
    let mut buffer = [0u8; 4096];
    while out.len() < count {
        fast.fill_bytes(&mut buffer);
        for chunk in buffer.chunks_exact(4) {
            let v = u32::from_le_bytes(chunk.try_into().unwrap()) & 0x7f_ffff;
            if v < P && out.len() < count {
                out.push(v);
            }
        }
    }
    out
}
/// A base-field element from its raw Montgomery limb. A uniform limb below q
/// is a uniform field element, so masks need no conversion.
fn raw(limb: u32) -> Q {
    Fp(BigInt([u64::from(limb)]), PhantomData)
}
macro_rules! session {
    ($self:expr, $instance:expr) => {
        DomainSeparator::protocol(&$self.config)
            .session(&(
                "mdoc-native-q6-masked-v2",
                $self.n,
                &$self.triples,
                &$self.members,
                ($self.columns, $self.chunk, $self.pad, MASK_ROWS, $self.security),
                ("direct-final", $self.direct, $self.base),
                $instance.as_slice(),
            ))
            .instance(&Empty)
    };
}
impl Setup {
    /// Select this bridge's protocol options on the calling thread.
    fn apply(direct: bool, base: usize) {
        crate::protocols::params::regime::set_tuned_johnson(false);
        crate::protocols::params::layout::set_options(direct, base);
    }
    pub fn new(
        n: usize,
        triples: Vec<[usize; 3]>,
        members: Vec<usize>,
        security: u32,
    ) -> Result<Self, String> {
        init();
        if n == 0
            || n > 65536
            || triples.len() > 64
            || triples
                .iter()
                .flatten()
                .chain(members.iter())
                .any(|i| *i >= n)
        {
            return Err("invalid layout".into());
        }
        let (direct, base) = (env("ZQ_DIRECT", 1) == 1, env("ZQ_BASE", 10) as usize);
        Self::apply(direct, base);
        let security = env("ZQ_SEC", security);
        let first_fold = env("ZQ_FOLD0", 6) as usize;
        let columns = 1usize << (first_fold - 1);
        let cells = 6 * (n + 2 * triples.len());
        let mut half = cells.next_power_of_two().max(2 * columns);
        loop {
            let config = Config::derive(
                SecuritySpec {
                    mode: Mode::Standard,
                    decoding_regime: DecodingRegime::Unique,
                    target_security_bits: security,
                    pow_budget: PowBudget::Forbidden,
                    hash_id: hash::SHA2,
                },
                TuningSpec {
                    vector_size: 2 * half,
                    starting_log_inv_rate: env("ZQ_RATE0", 2),
                    folding_factor: FoldingFactor::ConstantFromSecondRound {
                        initial: first_fold,
                        rest: env("ZQ_FOLD", 3) as usize,
                    },
                    rate_schedule: RateSchedule::Capped {
                        max_log_inv_rate: env("ZQ_RATEMAX", 3),
                    },
                },
            )
            .map_err(|e| format!("config: {e:?}"))?;
            config.validate().map_err(|e| format!("validate: {e:?}"))?;
            // Small inputs are enlarged until the protocol has a first
            // code-switch round with the expected column layout.
            if let Some(round) = config.first_round() {
                let source = round.code_switch().source();
                if source.interleaving_depth() != 2 * columns || source.num_vectors() != 1 {
                    return Err("unexpected first-round layout".into());
                }
                // Every opened row reveals one symbol per witness column. The
                // top `MASK_ROWS` pad coefficients of a column only enter the
                // first sumcheck message (through the public mask-row
                // coefficients); the remaining `queries + 2` keep the opened
                // symbols uniform whatever those top coefficients are.
                let pad = source.in_domain_samples() + 2 + MASK_ROWS;
                let chunk = half / columns;
                if chunk > pad && columns * (chunk - pad) >= cells {
                    return Ok(Self {
                        n,
                        triples,
                        members,
                        size: 2 * half,
                        columns,
                        chunk,
                        pad,
                        security,
                        direct,
                        base,
                        config,
                    });
                }
            }
            half *= 2;
            if half > 1 << 24 {
                return Err("witness too large".into());
            }
        }
    }
    /// Position of flat coordinate `index` inside the witness half.
    #[inline]
    fn position(&self, index: usize) -> usize {
        let usable = self.chunk - self.pad;
        (index / usable) * self.chunk + index % usable
    }
    /// Batched form on the witness half, in committed positions, and its target.
    #[allow(clippy::too_many_arguments)]
    fn batched(&self, a: &[Q6], b: Q6, t: Q6, z: &[Q6], beta: Q6, eta: Q6, xi: Q6) -> (Vec<Q6>, Q6) {
        let half = self.size / 2;
        let mut form = vec![Q6::ZERO; half];
        let usable = self.chunk - self.pad;
        // Cell `i` occupies six coordinates; coordinate `j` carries c * X^j,
        // and multiplying by X is a rotation with one multiplication by 7.
        let add = |form: &mut [Q6], cell: usize, c: Q6| {
            let mut power = c.0;
            let (mut column, mut offset) = ((6 * cell) / usable, (6 * cell) % usable);
            for _ in 0..6 {
                form[column * self.chunk + offset] += Q6(power);
                power = [
                    crate::mldsa_q6::red(7 * u64::from(power[5])),
                    power[0],
                    power[1],
                    power[2],
                    power[3],
                    power[4],
                ];
                offset += 1;
                if offset == usable {
                    (column, offset) = (column + 1, 0);
                }
            }
        };
        for (i, c) in a.iter().enumerate() {
            add(&mut form, i, *c);
        }
        let mut target = b;
        // Products a*b=c with committed (r, r*b) and revealed z=r+t*a:
        // r + t*a = z and r*b + t*c - z*b = 0.
        let mut weight = xi;
        for (j, &[left, right, out]) in self.triples.iter().enumerate() {
            let r = self.n + 2 * j;
            add(&mut form, r, weight);
            add(&mut form, left, weight * t);
            target += weight * z[j];
            weight *= eta;
            add(&mut form, r + 1, weight);
            add(&mut form, out, weight * t);
            add(&mut form, right, -weight * z[j]);
            weight *= eta;
        }
        // Subfield cells: coordinates 1..5 are zero.
        let mut power = xi * xi;
        for &i in &self.members {
            for j in 1..6 {
                form[self.position(6 * i + j)] += power;
                power *= beta;
            }
        }
        (form, target)
    }
    /// Mask-half positions and coefficients of the public mask rows.
    fn mask_rows(&self, tau: &[Q6]) -> Vec<(usize, Q6)> {
        (0..self.columns)
            .flat_map(|c| {
                (0..MASK_ROWS).map(move |d| ((c + 1) * self.chunk - 1 - d, c * MASK_ROWS + d))
            })
            .map(|(position, index)| (position, tau[index]))
            .collect()
    }
    pub fn commit(&self, w: &[Q6], instance: &[u8; 32]) -> Result<(State, [u8; 32]), String> {
        self.commit_inner(w, instance, true)
    }
    fn commit_inner(
        &self,
        w: &[Q6],
        instance: &[u8; 32],
        check: bool,
    ) -> Result<(State, [u8; 32]), String> {
        if w.len() != self.n {
            return Err("source length".into());
        }
        Self::apply(self.direct, self.base);
        let ds = session!(self, instance);
        let mut ps = ProverState::new(&ds, Sponge::default());
        let half = self.size / 2;
        let mut values = w.to_vec();
        let product_masks = random_base(ps.rng(), 6 * self.triples.len());
        for (j, &[a, b, c]) in self.triples.iter().enumerate() {
            if check && w[a] * w[b] != w[c] {
                return Err("false product".into());
            }
            let r = Q6(product_masks[6 * j..6 * j + 6].try_into().unwrap());
            values.extend([r, r * w[b]]);
        }
        let mut vector = vec![Q::ZERO; self.size];
        for (cell, x) in values.iter().enumerate() {
            for j in 0..6 {
                vector[self.position(6 * cell + j)] = Q::from(x.0[j]);
            }
        }
        let pads = random_base(ps.rng(), self.columns * self.pad);
        for c in 0..self.columns {
            for d in 0..self.pad {
                vector[(c + 1) * self.chunk - 1 - d] = raw(pads[c * self.pad + d]);
            }
        }
        // The mask is stored by its Montgomery limbs; `mask` keeps the
        // canonical values for the prover's own inner product.
        let limbs = random_base(ps.rng(), half);
        for (slot, limb) in vector[half..].iter_mut().zip(&limbs) {
            *slot = raw(*limb);
        }
        let mask = vector[half..].iter().map(|x| q_to_u32(*x)).collect();
        let committed = self.config.commit(&mut ps, vector.into());
        let token = ps.verifier_message();
        Ok((
            State {
                ps,
                committed,
                values,
                mask,
            },
            token,
        ))
    }
    pub fn prove(
        &self,
        state: State,
        context: &[u8; 32],
        a: &[Q6],
        b: Q6,
    ) -> Result<Proof, String> {
        if a.len() != self.n {
            return Err("form length".into());
        }
        Self::apply(self.direct, self.base);
        let State {
            mut ps,
            committed,
            values,
            mask,
        } = state;
        ps.prover_message(&claim_hash(context, a, b));
        let t: Q6 = ps.verifier_message();
        let z = self
            .triples
            .iter()
            .enumerate()
            .map(|(j, p)| values[self.n + 2 * j] + t * values[p[0]])
            .collect::<Vec<_>>();
        ps.prover_messages(&z);
        let beta = ps.verifier_message();
        let eta = ps.verifier_message();
        let xi = ps.verifier_message();
        let tau: Vec<Q6> = ps.verifier_message_vec(self.columns * MASK_ROWS);
        let (form, target) = self.batched(a, b, t, &z, beta, eta, xi);
        // c_r = <form + mask rows, r>, fixed before lambda.
        let rows = self.mask_rows(&tau);
        let mask_sum = dot_base(&form, &mask)
            + rows.iter().map(|&(i, c)| c.mul_base(mask[i])).sum::<Q6>();
        ps.prover_message(&mask_sum);
        let lambda: Q6 = ps.verifier_message();
        let full = Form::new(form, rows, lambda);
        let refs: [&dyn LinearForm<Q6>; 1] = [&full];
        self.config
            .prove(&mut ps, committed, &refs, &[lambda * target + mask_sum]);
        Ok(ps.proof())
    }
    pub fn verify(
        &self,
        instance: &[u8; 32],
        token: &[u8; 32],
        context: &[u8; 32],
        a: &[Q6],
        b: Q6,
        proof: &Proof,
    ) -> bool {
        if a.len() != self.n {
            return false;
        }
        Self::apply(self.direct, self.base);
        let ds = session!(self, instance);
        let mut vs = VerifierState::new(&ds, proof, Sponge::default());
        let Ok(c) = self.config.receive_commitment(&mut vs) else {
            return false;
        };
        let got: [u8; 32] = vs.verifier_message();
        if &got != token {
            return false;
        }
        let Ok(ctx) = vs.prover_message::<[u8; 32]>() else {
            return false;
        };
        if ctx != claim_hash(context, a, b) {
            return false;
        }
        let t = vs.verifier_message();
        let Ok(z) = vs.prover_messages_vec::<Q6>(self.triples.len()) else {
            return false;
        };
        if z.len() != self.triples.len() {
            return false;
        }
        let beta = vs.verifier_message();
        let eta = vs.verifier_message();
        let xi = vs.verifier_message();
        let tau: Vec<Q6> = vs.verifier_message_vec(self.columns * MASK_ROWS);
        let (form, target) = self.batched(a, b, t, &z, beta, eta, xi);
        let Ok(mask_sum) = vs.prover_message::<Q6>() else {
            return false;
        };
        let lambda: Q6 = vs.verifier_message();
        let full = Form::new(form, self.mask_rows(&tau), lambda);
        let refs: [&dyn LinearForm<Q6>; 1] = [&full];
        let Ok(last) = self
            .config
            .verify(&mut vs, c, &refs, &[lambda * target + mask_sum])
        else {
            return false;
        };
        last.verify(&refs).is_ok() && vs.check_eof().is_ok()
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    use crate::mldsa_q6::from_coordinates;
    #[test]
    fn real_native_proof() {
        let s = Setup::new(16, vec![[0, 1, 2]], vec![3], 110).unwrap();
        let mut w = vec![Q6::from(3u64); 16];
        w[0] = from_coordinates([1u64, 2, 3, 4, 5, 6].map(Q::from));
        w[2] = w[0] * w[1];
        let a = vec![Q6::from(7u64); 16];
        let b = a.iter().zip(&w).map(|(x, y)| *x * y).sum();
        let (state, token) = s.commit(&w, &[1; 32]).unwrap();
        let p = s.prove(state, &[2; 32], &a, b).unwrap();
        assert!(s.verify(&[1; 32], &token, &[2; 32], &a, b, &p));
        assert!(!s.verify(&[1; 32], &token, &[3; 32], &a, b, &p));
        assert!(!s.verify(&[1; 32], &token, &[2; 32], &a, b + Q6::ONE, &p));
    }
}

#[cfg(test)]
mod adversarial {
    use super::*;
    #[test]
    fn actual_false_relations() {
        for kind in 0..2 {
            let s = Setup::new(16, vec![[0, 1, 2]], vec![3], 110).unwrap();
            let mut w = vec![Q6::from(3u64); 16];
            w[2] = w[0] * w[1];
            if kind == 0 {
                w[2] += Q6::ONE;
            } else {
                w[3] = Q6([0, 1, 0, 0, 0, 0]);
            }
            let a = vec![Q6::ONE; 16];
            let b = w.iter().copied().sum();
            let (st, token) = s.commit_inner(&w, &[7; 32], false).unwrap();
            let proof = s.prove(st, &[9; 32], &a, b).unwrap();
            assert!(!s.verify(&[7; 32], &token, &[9; 32], &a, b, &proof));
        }
    }
    #[test]
    fn full_credential_configuration() {
        let s = Setup::new(41312, vec![[0, 1, 2]; 18], (0..36).collect(), 110).unwrap();
        assert_eq!(s.size, 524_288);
        assert!(s.columns * (s.chunk - s.pad) >= 6 * (41312 + 36));
        assert_eq!(s.security, 110);
    }
}

#[cfg(test)]
mod cache_tests {
    use super::*;
    #[test]
    fn cached_public_forms_match_direct() {
        let values = (0..256)
            .map(|i| Q6::from((i * i + 9) as u64))
            .collect::<Vec<_>>();
        let form = Form::new(values[..128].to_vec(), vec![(5, Q6::from(9u64))], Q6::from(11u64));
        let values = form.dense().to_vec();
        for shift in [0u64, 5] {
            for k in 0..=8 {
                for suffix in 0..(1usize << (8 - k)) {
                    let mut point = (0..k)
                        .map(|i| Q6::from(i as u64 + 3 + shift))
                        .collect::<Vec<_>>();
                    point.extend(
                        (0..8 - k)
                            .rev()
                            .map(|b| Q6::from(((suffix >> b) & 1) as u64)),
                    );
                    assert_eq!(
                        form.mle_evaluate(&point),
                        multilinear_extend(&values, &point)
                    );
                }
            }
        }
    }
}
