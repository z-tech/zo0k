//! Experimental C ABI for Longfellow's masked residual, with membership and
//! multiplication adapters. This is local integration code, not upstream zo0k.
use std::{
    panic::{AssertUnwindSafe, catch_unwind},
    ptr, slice,
    sync::Mutex,
};

use ark_ff::{AdditiveGroup, BigInteger, Field, PrimeField};
use ark_std::UniformRand;

use crate::{
    algebra::{
        embedding::Identity,
        fields::{P256, P256Ext},
        linear_form::LinearForm,
        multilinear_extend,
    },
    hash,
    protocols::{
        params::{
            DecodingRegime, FoldingFactor, Mode, PowBudget, ProtocolConfig, RateSchedule,
            SecuritySpec, TuningSpec,
        },
        zook::CommittedWitness,
    },
    transcript::{
        DomainSeparator, Proof, ProverState, VerifierMessage, VerifierState, codecs::Empty,
    },
};
type F = P256Ext;
type Sponge = spongefish::instantiations::Hash<sha2::Sha256>;
type Config = ProtocolConfig<Identity<F>>;
/// Same linear form as upstream Covector. Cache folding of a shared prefix when
/// zo0k queries many Boolean suffixes of that prefix (initial mask binding).
/// Only public coefficient vectors are cached; this changes no transcript data.
pub struct CachedCovector {
    vector: Vec<F>,
    cache: Mutex<Option<(Vec<F>, Vec<F>)>>,
}
impl CachedCovector {
    pub fn new(vector: Vec<F>) -> Self {
        assert!(vector.len().is_power_of_two());
        Self {
            vector,
            cache: Mutex::new(None),
        }
    }
}
impl LinearForm<F> for CachedCovector {
    fn size(&self) -> usize {
        self.vector.len()
    }
    fn accumulate(&self, out: &mut [F], scalar: F) {
        for (x, c) in out.iter_mut().zip(&self.vector) {
            *x += scalar * *c
        }
    }
    fn mle_evaluate(&self, point: &[F]) -> F {
        assert_eq!(self.vector.len(), 1usize << point.len());
        let k = point
            .iter()
            .rposition(|x| *x != F::ZERO && *x != F::ONE)
            .map_or(0, |i| i + 1);
        if k == point.len() {
            return multilinear_extend(&self.vector, point);
        }
        let index = point[k..]
            .iter()
            .fold(0, |i, x| 2 * i + usize::from(*x == F::ONE));
        if k == 0 {
            return self.vector[index];
        }
        let mut cache = self.cache.lock().unwrap();
        if cache
            .as_ref()
            .is_none_or(|(prefix, _)| prefix != &point[..k])
        {
            let mut values = self.vector.clone();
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
type Covector = CachedCovector;
pub struct Setup {
    config: Config,
    original: usize,
    products: Vec<[usize; 3]>,
    size: usize,
    rho: usize,
}
pub struct State {
    ps: ProverState<Sponge>,
    committed: CommittedWitness<Identity<F>>,
    witness: Vec<F>,
}
#[repr(C)]
pub struct Bytes {
    pub data: *mut u8,
    pub len: usize,
}
fn output(v: Vec<u8>) -> Bytes {
    let mut b = v.into_boxed_slice();
    let out = Bytes {
        data: b.as_mut_ptr(),
        len: b.len(),
    };
    std::mem::forget(b);
    out
}
fn base(bytes: &[u8]) -> Option<P256> {
    if bytes.len() != 32 {
        return None;
    }
    let value = P256::from_le_bytes_mod_order(bytes);
    (value.into_bigint().to_bytes_le() == bytes).then_some(value)
}
fn lift(x: P256) -> F {
    F::new(x, P256::ZERO)
}
fn membership(size: usize, rho: usize, r: P256) -> Covector {
    let r = lift(r);
    let mut power = r;
    let mut v = vec![F::ZERO; size];
    for (i, x) in v.iter_mut().enumerate() {
        if i == rho {
            *x = F::ONE
        } else {
            *x = power;
            power *= r
        }
    }
    Covector::new(v)
}
fn forms(
    s: &Setup,
    rows: usize,
    coeff: &[u8],
    rhs: &[u8],
    t: F,
    z: &[F],
    r: P256,
    m: F,
) -> Option<(Vec<Covector>, Vec<F>)> {
    if rows == 0
        || rows > 128
        || z.len() != s.products.len()
        || coeff.len() != rows * s.original * 32
        || rhs.len() != rows * 32
    {
        return None;
    }
    let mut forms = Vec::new();
    let mut values = Vec::new();
    for row in 0..rows {
        let mut v = vec![F::ZERO; s.size];
        for (i, x) in v.iter_mut().take(s.original).enumerate() {
            *x = lift(base(
                &coeff[(row * s.original + i) * 32..(row * s.original + i + 1) * 32],
            )?)
        }
        forms.push(Covector::new(v));
        values.push(lift(base(&rhs[row * 32..(row + 1) * 32])?));
    }
    for (j, &[a, b, c]) in s.products.iter().enumerate() {
        let k = s.original + 2 * j;
        let mut v = vec![F::ZERO; s.size];
        v[k] = F::ONE;
        v[a] += t;
        forms.push(Covector::new(v));
        values.push(z[j]);
        let mut v = vec![F::ZERO; s.size];
        v[k + 1] = F::ONE;
        v[c] += t;
        v[b] -= z[j];
        forms.push(Covector::new(v));
        values.push(F::ZERO);
    }
    forms.push(membership(s.size, s.rho, r));
    values.push(m);
    Some((forms, values))
}
fn dot(a: &[F], b: &[F]) -> F {
    a.iter().zip(b).map(|(x, y)| *x * *y).sum()
}

#[no_mangle]
pub unsafe extern "C" fn zg_setup(
    original: usize,
    triples: *const usize,
    count: usize,
    fold: usize,
    rate: u32,
    security: u32,
) -> *mut Setup {
    catch_unwind(AssertUnwindSafe(|| {
        if original == 0
            || original > 65536
            || count == 0
            || count > 64
            || !(2..=5).contains(&fold)
            || !(1..=6).contains(&rate)
            || !(115..=256).contains(&security)
        {
            return ptr::null_mut();
        }
        let products: Vec<[usize; 3]> = slice::from_raw_parts(triples, 3 * count)
            .chunks_exact(3)
            .map(|x| [x[0], x[1], x[2]])
            .collect();
        if products.iter().flatten().any(|&i| i >= original) {
            return ptr::null_mut();
        }
        let rho = original + 2 * count;
        let size = (rho + 1).next_power_of_two();
        let spec = SecuritySpec {
            mode: Mode::ZeroKnowledge,
            decoding_regime: DecodingRegime::Johnson,
            target_security_bits: security,
            pow_budget: PowBudget::Forbidden,
            hash_id: hash::SHA2,
        };
        let tune = TuningSpec {
            vector_size: size,
            starting_log_inv_rate: rate,
            folding_factor: FoldingFactor::Constant(fold),
            rate_schedule: RateSchedule::Capped {
                max_log_inv_rate: rate,
            },
        };
        let Ok(config) = Config::derive(spec, tune) else {
            return ptr::null_mut();
        };
        Box::into_raw(Box::new(Setup {
            config,
            original,
            products,
            size,
            rho,
        }))
    }))
    .unwrap_or(ptr::null_mut())
}
#[no_mangle]
pub unsafe extern "C" fn zg_setup_free(s: *mut Setup) {
    if !s.is_null() {
        drop(Box::from_raw(s));
    }
}
#[no_mangle]
pub unsafe extern "C" fn zg_bytes_free(b: Bytes) {
    if !b.data.is_null() {
        drop(Box::from_raw(slice::from_raw_parts_mut(b.data, b.len)));
    }
}
#[no_mangle]
pub unsafe extern "C" fn zg_state_free(s: *mut State) {
    if !s.is_null() {
        drop(Box::from_raw(s));
    }
}

// Instance digest is computed from public circuit/statement only by C++.
#[no_mangle]
pub unsafe extern "C" fn zg_commit(
    s: *const Setup,
    instance: *const u8,
    raw: *const u8,
    token: *mut u8,
) -> *mut State {
    catch_unwind(AssertUnwindSafe(|| {
        let s = &*s;
        let instance = slice::from_raw_parts(instance, 32);
        let ds = DomainSeparator::protocol(&s.config)
            .session(&("ecdsa-residual-v1", s.original, &s.products, instance))
            .instance(&Empty);
        let mut ps = ProverState::new(&ds, Sponge::default());
        if std::env::var_os("ZKGOLF_BYTE_LEDGER").is_some() {
            ps.enable_byte_ledger();
        }
        ps.set_byte_ledger_phase("initial_commit");
        let raw = slice::from_raw_parts(raw, 32 * s.original);
        let mut witness = vec![F::ZERO; s.size];
        for (i, x) in raw.chunks_exact(32).enumerate() {
            let Some(v) = base(x) else {
                return ptr::null_mut();
            };
            witness[i] = lift(v)
        }
        for (j, &[a, b, c]) in s.products.iter().enumerate() {
            if witness[a] * witness[b] != witness[c] {
                return ptr::null_mut();
            }
            let r = lift(P256::rand(ps.rng()));
            let k = s.original + 2 * j;
            witness[k] = r;
            witness[k + 1] = r * witness[b];
        }
        witness[s.rho] = lift(P256::rand(ps.rng()));
        let committed = s.config.commit(&mut ps, witness.clone().into());
        let bridge: [u8; 32] = ps.verifier_message();
        ptr::copy_nonoverlapping(bridge.as_ptr(), token, 32);
        Box::into_raw(Box::new(State {
            ps,
            committed,
            witness,
        }))
    }))
    .unwrap_or(ptr::null_mut())
}

// Consumes the state even on failure. The outer proof hash is transmitted and
// checked by the verifier, fixing the entire outer transcript before adapters.
#[no_mangle]
pub unsafe extern "C" fn zg_finish(
    s: *const Setup,
    state: *mut State,
    outer_hash: *const u8,
    rows: usize,
    coeff: *const u8,
    rhs: *const u8,
    out: *mut Bytes,
) -> bool {
    if state.is_null() {
        return false;
    }
    let state = Box::from_raw(state);
    catch_unwind(AssertUnwindSafe(|| {
        let s = &*s;
        if rows == 0 || rows > 128 {
            return false;
        }
        let State {
            mut ps,
            committed,
            witness,
        } = *state;
        ps.set_byte_ledger_phase("outer_binding_and_adapters");
        let hash: [u8; 32] = slice::from_raw_parts(outer_hash, 32).try_into().unwrap();
        ps.prover_message(&hash);
        let t = lift(ps.verifier_message::<P256>());
        let z: Vec<F> = s
            .products
            .iter()
            .enumerate()
            .map(|(j, p)| witness[s.original + 2 * j] + t * witness[p[0]])
            .collect();
        // Base-field encoding makes membership of all disclosed responses explicit.
        for v in &z {
            ps.prover_message(&v.c0)
        }
        let r: P256 = ps.verifier_message();
        let m = dot(&membership(s.size, s.rho, r).vector, &witness);
        ps.prover_message(&m.c0);
        let Some((forms, values)) = forms(
            s,
            rows,
            slice::from_raw_parts(coeff, rows * s.original * 32),
            slice::from_raw_parts(rhs, rows * 32),
            t,
            &z,
            r,
            m,
        ) else {
            return false;
        };
        if forms
            .iter()
            .zip(&values)
            .any(|(f, v)| dot(&f.vector, &witness) != *v)
        {
            return false;
        }
        let refs: Vec<&dyn LinearForm<F>> = forms.iter().map(|f| f as &dyn LinearForm<F>).collect();
        ps.set_byte_ledger_phase("linear_opening");
        s.config.prove(&mut ps, committed, &refs, &values);
        if let Some(report) = ps.byte_ledger_report() {
            eprintln!(
                "BYTE_LEDGER {}",
                serde_json::to_string(&report).expect("serialize byte ledger")
            );
        }
        let proof = ps.proof();
        let mut wire = Vec::new();
        wire.extend_from_slice(&(proof.narg_string.len() as u64).to_le_bytes());
        wire.extend_from_slice(&(proof.hints.len() as u64).to_le_bytes());
        wire.extend_from_slice(&proof.narg_string);
        wire.extend_from_slice(&proof.hints);
        *out = output(wire);
        true
    }))
    .unwrap_or(false)
}

#[no_mangle]
pub unsafe extern "C" fn zg_verify(
    s: *const Setup,
    instance: *const u8,
    token: *const u8,
    outer_hash: *const u8,
    rows: usize,
    coeff: *const u8,
    rhs: *const u8,
    wire: *const u8,
    len: usize,
) -> bool {
    catch_unwind(AssertUnwindSafe(|| {
        let s = &*s;
        if rows == 0 || rows > 128 || len < 16 || len > 16 * 1024 * 1024 {
            return false;
        }
        let wire = slice::from_raw_parts(wire, len);
        let n = u64::from_le_bytes(wire[..8].try_into().unwrap()) as usize;
        let h = u64::from_le_bytes(wire[8..16].try_into().unwrap()) as usize;
        if n > len - 16 || h != len - 16 - n {
            return false;
        }
        let proof = Proof {
            narg_string: wire[16..16 + n].to_vec(),
            hints: wire[16 + n..].to_vec(),
            #[cfg(debug_assertions)]
            pattern: Vec::new(),
        };
        let instance = slice::from_raw_parts(instance, 32);
        let ds = DomainSeparator::protocol(&s.config)
            .session(&("ecdsa-residual-v1", s.original, &s.products, instance))
            .instance(&Empty);
        let mut vs = VerifierState::new(&ds, &proof, Sponge::default());
        let Ok(commitment) = s.config.receive_commitment(&mut vs) else {
            return false;
        };
        let bridge: [u8; 32] = vs.verifier_message();
        if bridge != slice::from_raw_parts(token, 32) {
            return false;
        }
        let Ok(hash) = vs.prover_message::<[u8; 32]>() else {
            return false;
        };
        if hash != slice::from_raw_parts(outer_hash, 32) {
            return false;
        }
        let t = lift(vs.verifier_message::<P256>());
        let mut z = Vec::new();
        for _ in &s.products {
            let Ok(v) = vs.prover_message::<P256>() else {
                return false;
            };
            z.push(lift(v));
        }
        let r: P256 = vs.verifier_message();
        let Ok(m) = vs.prover_message::<P256>() else {
            return false;
        };
        let Some((forms, values)) = forms(
            s,
            rows,
            slice::from_raw_parts(coeff, rows * s.original * 32),
            slice::from_raw_parts(rhs, rows * 32),
            t,
            &z,
            r,
            lift(m),
        ) else {
            return false;
        };
        let refs: Vec<&dyn LinearForm<F>> = forms.iter().map(|f| f as &dyn LinearForm<F>).collect();
        let Ok(final_claim) = s.config.verify(&mut vs, commitment, &refs, &values) else {
            return false;
        };
        final_claim.verify(&refs).is_ok() && vs.check_eof().is_ok()
    }))
    .unwrap_or(false)
}
