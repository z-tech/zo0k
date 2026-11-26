//! Native ML-DSA field `Q = F_q` (q = 8380417) and the frontend's challenge
//! field `Q6 = F_q[X]/(X^6 - 7)`.
//!
//! `Q6` is a hand-written field type: six canonical 23-bit coefficients in
//! polynomial basis, multiplied by lazy schoolbook (36 products, one Barrett
//! reduction per output coefficient). It replaces the generic
//! cubic-over-quadratic arkworks tower, whose multiplication cost about 25 ns.
//! The represented field, its coordinate order and its 18-byte wire encoding
//! are unchanged.
use crate::{
    algebra::ntt::NttEngine,
    transcript::{Decoding, Encoding, NargDeserialize, VerificationResult},
};
use ark_ff::{
    AdditiveGroup, Field, Fp64, LegendreSymbol, MontBackend, MontConfig, One, PrimeField,
    SqrtPrecomputation, Zero,
};
use ark_serialize::{
    CanonicalDeserialize, CanonicalDeserializeWithFlags, CanonicalSerialize,
    CanonicalSerializeWithFlags, Compress, Flags, Read, SerializationError, Valid, Validate, Write,
};
use ark_std::rand::{
    distributions::{Distribution, Standard},
    Rng,
};
use core::{
    fmt,
    iter::{Product, Sum},
    ops::{Add, AddAssign, Div, DivAssign, Mul, MulAssign, Neg, Sub, SubAssign},
};
use zeroize::Zeroize;

#[derive(MontConfig)]
#[modulus = "8380417"]
#[generator = "10"]
pub struct QC;
pub type Q = Fp64<MontBackend<QC, 1>>;

pub const P: u32 = 8_380_417;
const P64: u64 = P as u64;
/// floor(2^64 / q), for Barrett reduction of values below 2^63.
const BARRETT: u64 = ((1u128 << 64) / P as u128) as u64;
/// zeta = 7^((q-1)/6): X^q = zeta * X.
const ZETA_POW: [u32; 6] = [1, 949_248, 949_247, 8_380_416, 7_431_169, 7_431_170];

/// Reduce `x < 2^63` modulo q.
#[inline(always)]
pub const fn red(x: u64) -> u32 {
    let quotient = ((x as u128 * BARRETT as u128) >> 64) as u64;
    let r = x - quotient * P64;
    (if r >= P64 { r - P64 } else { r }) as u32
}
#[inline(always)]
const fn addm(a: u32, b: u32) -> u32 {
    let s = a + b;
    if s >= P {
        s - P
    } else {
        s
    }
}
#[inline(always)]
const fn subm(a: u32, b: u32) -> u32 {
    if a >= b {
        a - b
    } else {
        a + P - b
    }
}
/// Canonical representative of a base-field element.
#[inline(always)]
pub fn q_to_u32(a: Q) -> u32 {
    a.into_bigint().0[0] as u32
}
#[inline(always)]
pub fn u32_to_q(a: u32) -> Q {
    Q::from(a)
}

/// Element of F_q[X]/(X^6 - 7); `self.0[i]` is the canonical coefficient of X^i.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Default, PartialOrd, Ord)]
#[repr(transparent)]
pub struct Q6(pub [u32; 6]);

impl Q6 {
    pub const fn from_u32(a: u32) -> Self {
        Self([a % P, 0, 0, 0, 0, 0])
    }
    #[inline(always)]
    fn mul_inner(a: &[u32; 6], b: &[u32; 6]) -> [u32; 6] {
        let mut m = [0u64; 11];
        for i in 0..6 {
            for j in 0..6 {
                m[i + j] += u64::from(a[i]) * u64::from(b[j]);
            }
        }
        // Every m[k] < 6 * 2^46; folding X^6 = 7 stays below 2^52.
        [
            red(m[0] + 7 * m[6]),
            red(m[1] + 7 * m[7]),
            red(m[2] + 7 * m[8]),
            red(m[3] + 7 * m[9]),
            red(m[4] + 7 * m[10]),
            red(m[5]),
        ]
    }
    #[inline(always)]
    pub fn mul_base(&self, s: u32) -> Self {
        let s = u64::from(s);
        Self(core::array::from_fn(|i| red(u64::from(self.0[i]) * s)))
    }
    #[inline]
    fn frobenius(&self, power: usize) -> Self {
        Self(core::array::from_fn(|i| {
            red(u64::from(self.0[i]) * u64::from(ZETA_POW[(i * power) % 6]))
        }))
    }
    /// (product of the five nontrivial conjugates, norm in F_q).
    fn conjugates_and_norm(&self) -> (Self, u32) {
        let mut y = self.frobenius(1);
        for k in 2..6 {
            y *= self.frobenius(k);
        }
        let n = *self * y;
        debug_assert!(n.0[1..].iter().all(|c| *c == 0));
        (y, n.0[0])
    }
}

macro_rules! binop {
    ($tr:ident, $f:ident, $tra:ident, $fa:ident, |$a:ident, $b:ident| $body:expr) => {
        impl $tra<Q6> for Q6 {
            #[inline(always)]
            fn $fa(&mut self, rhs: Q6) {
                let $a = &*self;
                let $b = &rhs;
                *self = $body;
            }
        }
        impl<'a> $tra<&'a Q6> for Q6 {
            #[inline(always)]
            fn $fa(&mut self, rhs: &'a Q6) {
                let $a = &*self;
                let $b = rhs;
                *self = $body;
            }
        }
        impl<'a> $tra<&'a mut Q6> for Q6 {
            #[inline(always)]
            fn $fa(&mut self, rhs: &'a mut Q6) {
                let $a = &*self;
                let $b = &*rhs;
                *self = $body;
            }
        }
        impl $tr<Q6> for Q6 {
            type Output = Q6;
            #[inline(always)]
            fn $f(self, rhs: Q6) -> Q6 {
                let $a = &self;
                let $b = &rhs;
                $body
            }
        }
        impl<'a> $tr<&'a Q6> for Q6 {
            type Output = Q6;
            #[inline(always)]
            fn $f(self, rhs: &'a Q6) -> Q6 {
                let $a = &self;
                let $b = rhs;
                $body
            }
        }
        impl<'a> $tr<&'a mut Q6> for Q6 {
            type Output = Q6;
            #[inline(always)]
            fn $f(self, rhs: &'a mut Q6) -> Q6 {
                let $a = &self;
                let $b = &*rhs;
                $body
            }
        }
    };
}
binop!(Add, add, AddAssign, add_assign, |a, b| Q6(core::array::from_fn(|i| addm(a.0[i], b.0[i]))));
binop!(Sub, sub, SubAssign, sub_assign, |a, b| Q6(core::array::from_fn(|i| subm(a.0[i], b.0[i]))));
binop!(Mul, mul, MulAssign, mul_assign, |a, b| Q6(Q6::mul_inner(&a.0, &b.0)));
binop!(Div, div, DivAssign, div_assign, |a, b| *a
    * b.inverse().expect("division by zero in Q6"));

impl Neg for Q6 {
    type Output = Self;
    #[inline(always)]
    fn neg(self) -> Self {
        Self(core::array::from_fn(|i| subm(0, self.0[i])))
    }
}
impl Zero for Q6 {
    #[inline]
    fn zero() -> Self {
        Self([0; 6])
    }
    #[inline]
    fn is_zero(&self) -> bool {
        self.0 == [0; 6]
    }
}
impl One for Q6 {
    #[inline]
    fn one() -> Self {
        Self([1, 0, 0, 0, 0, 0])
    }
}
impl Sum<Self> for Q6 {
    fn sum<I: Iterator<Item = Self>>(iter: I) -> Self {
        iter.fold(Self::ZERO, |a, b| a + b)
    }
}
impl<'a> Sum<&'a Self> for Q6 {
    fn sum<I: Iterator<Item = &'a Self>>(iter: I) -> Self {
        iter.fold(Self::ZERO, |a, b| a + b)
    }
}
impl Product<Self> for Q6 {
    fn product<I: Iterator<Item = Self>>(iter: I) -> Self {
        iter.fold(Self::ONE, |a, b| a * b)
    }
}
impl<'a> Product<&'a Self> for Q6 {
    fn product<I: Iterator<Item = &'a Self>>(iter: I) -> Self {
        iter.fold(Self::ONE, |a, b| a * b)
    }
}
macro_rules! from_unsigned {
    ($($t:ty),*) => {$(impl From<$t> for Q6 {
        fn from(x: $t) -> Self { Self([(x as u128 % P as u128) as u32, 0, 0, 0, 0, 0]) }
    })*};
}
from_unsigned!(u8, u16, u32, u64, u128);
macro_rules! from_signed {
    ($($t:ty),*) => {$(impl From<$t> for Q6 {
        fn from(x: $t) -> Self {
            let m = (x as i128).rem_euclid(P as i128) as u32;
            Self([m, 0, 0, 0, 0, 0])
        }
    })*};
}
from_signed!(i8, i16, i32, i64, i128);
impl From<bool> for Q6 {
    fn from(x: bool) -> Self {
        Self([u32::from(x), 0, 0, 0, 0, 0])
    }
}
impl fmt::Debug for Q6 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Q6{:?}", self.0)
    }
}
impl fmt::Display for Q6 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Q6{:?}", self.0)
    }
}
impl Zeroize for Q6 {
    fn zeroize(&mut self) {
        self.0.zeroize();
    }
}
impl Distribution<Q6> for Standard {
    fn sample<R: Rng + ?Sized>(&self, rng: &mut R) -> Q6 {
        Q6(core::array::from_fn(|_| loop {
            let v = rng.next_u32() & 0x7f_ffff;
            if v < P {
                break v;
            }
        }))
    }
}

fn write_coords<W: Write>(x: &Q6, mut w: W, extra: u8) -> Result<(), SerializationError> {
    let mut b = [0u8; 18];
    for (i, c) in x.0.iter().enumerate() {
        b[3 * i..3 * i + 3].copy_from_slice(&c.to_le_bytes()[..3]);
    }
    b[17] |= extra;
    w.write_all(&b)?;
    Ok(())
}
fn read_coords(b: &[u8; 18]) -> Option<Q6> {
    let mut a = [0u32; 6];
    for (i, c) in b.chunks_exact(3).enumerate() {
        a[i] = u32::from_le_bytes([c[0], c[1], c[2], 0]);
        if a[i] >= P {
            return None;
        }
    }
    Some(Q6(a))
}
impl Valid for Q6 {
    fn check(&self) -> Result<(), SerializationError> {
        if self.0.iter().all(|c| *c < P) {
            Ok(())
        } else {
            Err(SerializationError::InvalidData)
        }
    }
}
impl CanonicalSerialize for Q6 {
    fn serialize_with_mode<W: Write>(&self, w: W, _: Compress) -> Result<(), SerializationError> {
        write_coords(self, w, 0)
    }
    fn serialized_size(&self, _: Compress) -> usize {
        18
    }
}
impl CanonicalSerializeWithFlags for Q6 {
    fn serialize_with_flags<W: Write, F: Flags>(
        &self,
        mut w: W,
        flags: F,
    ) -> Result<(), SerializationError> {
        if F::BIT_SIZE > 8 {
            return Err(SerializationError::NotEnoughSpace);
        }
        write_coords(self, &mut w, 0)?;
        if F::BIT_SIZE > 0 {
            w.write_all(&[flags.u8_bitmask()])?;
        }
        Ok(())
    }
    fn serialized_size_with_flags<F: Flags>(&self) -> usize {
        18 + usize::from(F::BIT_SIZE > 0)
    }
}
impl CanonicalDeserialize for Q6 {
    fn deserialize_with_mode<R: Read>(
        mut r: R,
        _: Compress,
        _: Validate,
    ) -> Result<Self, SerializationError> {
        let mut b = [0u8; 18];
        r.read_exact(&mut b)?;
        read_coords(&b).ok_or(SerializationError::InvalidData)
    }
}
impl CanonicalDeserializeWithFlags for Q6 {
    fn deserialize_with_flags<R: Read, F: Flags>(mut r: R) -> Result<(Self, F), SerializationError> {
        let mut b = [0u8; 18];
        r.read_exact(&mut b)?;
        let x = read_coords(&b).ok_or(SerializationError::InvalidData)?;
        let mut flag = [0u8; 1];
        if F::BIT_SIZE > 0 {
            r.read_exact(&mut flag)?;
        }
        F::from_u8(flag[0])
            .map(|f| (x, f))
            .ok_or(SerializationError::UnexpectedFlags)
    }
}

impl AdditiveGroup for Q6 {
    type Scalar = Self;
    const ZERO: Self = Self([0; 6]);
    #[inline]
    fn double_in_place(&mut self) -> &mut Self {
        *self = *self + *self;
        self
    }
    #[inline]
    fn neg_in_place(&mut self) -> &mut Self {
        *self = -*self;
        self
    }
}
impl Field for Q6 {
    type BasePrimeField = Q;
    const SQRT_PRECOMP: Option<SqrtPrecomputation<Self>> = None;
    const ONE: Self = Self([1, 0, 0, 0, 0, 0]);
    const NEG_ONE: Self = Self([P - 1, 0, 0, 0, 0, 0]);
    fn extension_degree() -> u64 {
        6
    }
    fn to_base_prime_field_elements(&self) -> impl Iterator<Item = Q> {
        self.0.into_iter().map(u32_to_q)
    }
    fn from_base_prime_field_elems(elems: impl IntoIterator<Item = Q>) -> Option<Self> {
        let mut a = [0u32; 6];
        let mut n = 0;
        for e in elems {
            if n == 6 {
                return None;
            }
            a[n] = q_to_u32(e);
            n += 1;
        }
        (n == 6).then_some(Self(a))
    }
    #[inline]
    fn from_base_prime_field(elem: Q) -> Self {
        Self([q_to_u32(elem), 0, 0, 0, 0, 0])
    }
    fn from_random_bytes_with_flags<F: Flags>(bytes: &[u8]) -> Option<(Self, F)> {
        if bytes.len() < 18 {
            return None;
        }
        let x = read_coords(bytes[..18].try_into().ok()?)?;
        F::from_u8(0).map(|f| (x, f))
    }
    fn legendre(&self) -> LegendreSymbol {
        if self.is_zero() {
            return LegendreSymbol::Zero;
        }
        // The quadratic character of F_{q^6} factors through the norm.
        u32_to_q(self.conjugates_and_norm().1).legendre()
    }
    #[inline]
    fn square(&self) -> Self {
        *self * *self
    }
    #[inline]
    fn square_in_place(&mut self) -> &mut Self {
        *self = *self * *self;
        self
    }
    fn inverse(&self) -> Option<Self> {
        if self.is_zero() {
            return None;
        }
        let (conjugates, norm) = self.conjugates_and_norm();
        let inv = q_to_u32(u32_to_q(norm).inverse()?);
        Some(conjugates.mul_base(inv))
    }
    fn inverse_in_place(&mut self) -> Option<&mut Self> {
        *self = self.inverse()?;
        Some(self)
    }
    fn frobenius_map_in_place(&mut self, power: usize) {
        *self = self.frobenius(power % 6);
    }
    #[inline]
    fn mul_by_base_prime_field(&self, elem: &Q) -> Self {
        self.mul_base(q_to_u32(*elem))
    }
}

/// 48 squeezed bytes: eight per coefficient, reduced modulo q.
pub struct Q6Squeeze([u8; 48]);
impl Default for Q6Squeeze {
    fn default() -> Self {
        Self([0; 48])
    }
}
impl AsMut<[u8]> for Q6Squeeze {
    fn as_mut(&mut self) -> &mut [u8] {
        &mut self.0
    }
}
impl Encoding<[u8]> for Q6 {
    fn encode(&self) -> impl AsRef<[u8]> {
        let mut b = [0u8; 18];
        for (i, c) in self.0.iter().enumerate() {
            b[3 * i..3 * i + 3].copy_from_slice(&c.to_le_bytes()[..3]);
        }
        b
    }
}
impl Decoding<[u8]> for Q6 {
    type Repr = Q6Squeeze;
    fn decode(buf: Self::Repr) -> Self {
        Self(core::array::from_fn(|i| {
            (u64::from_le_bytes(buf.0[8 * i..8 * i + 8].try_into().unwrap()) % P64) as u32
        }))
    }
}
impl NargDeserialize for Q6 {
    fn deserialize_from_narg(buf: &mut &[u8]) -> VerificationResult<Self> {
        if buf.len() < 18 {
            return Err(spongefish::VerificationError);
        }
        let (head, tail) = buf.split_at(18);
        let x = read_coords(head.try_into().unwrap()).ok_or(spongefish::VerificationError)?;
        *buf = tail;
        Ok(x)
    }
}

/// Reinterpret a slice of a generic field as `Q6` when the types coincide.
#[inline(always)]
pub fn as_q6<F: 'static>(x: &[F]) -> Option<&[Q6]> {
    (core::any::TypeId::of::<F>() == core::any::TypeId::of::<Q6>())
        // SAFETY: `F` is exactly `Q6`.
        .then(|| unsafe { core::slice::from_raw_parts(x.as_ptr().cast::<Q6>(), x.len()) })
}
#[inline(always)]
pub fn as_q6_mut<F: 'static>(x: &mut [F]) -> Option<&mut [Q6]> {
    (core::any::TypeId::of::<F>() == core::any::TypeId::of::<Q6>())
        // SAFETY: `F` is exactly `Q6`.
        .then(|| unsafe { core::slice::from_raw_parts_mut(x.as_mut_ptr().cast::<Q6>(), x.len()) })
}
#[inline(always)]
pub fn q6_into<F: Copy + 'static>(x: Q6) -> F {
    assert!(core::any::TypeId::of::<F>() == core::any::TypeId::of::<Q6>());
    // SAFETY: `F` is exactly `Q6`.
    unsafe { core::mem::transmute_copy(&x) }
}

/// Unreduced product accumulator: sums of schoolbook partial products.
/// Each added product contributes below 6 * 2^46 per limb, so 2^13 products
/// fit in 64 bits between flushes.
#[derive(Clone, Copy, Default)]
pub struct Lazy {
    m: [u64; 11],
    wide: [u64; 11],
    pending: u32,
}
impl Lazy {
    const FLUSH: u32 = 1 << 13;
    #[inline(always)]
    pub fn add_product(&mut self, a: &Q6, b: &Q6) {
        for i in 0..6 {
            for j in 0..6 {
                self.m[i + j] += u64::from(a.0[i]) * u64::from(b.0[j]);
            }
        }
        self.pending += 1;
        if self.pending == Self::FLUSH {
            self.flush();
        }
    }
    fn flush(&mut self) {
        for k in 0..11 {
            self.wide[k] += u64::from(red(self.m[k] % (1 << 63)));
            self.m[k] = 0;
        }
        self.pending = 0;
    }
    pub fn finish(mut self) -> Q6 {
        self.flush();
        let w = self.wide.map(|x| u64::from(red(x)));
        Q6([
            red(w[0] + 7 * w[6]),
            red(w[1] + 7 * w[7]),
            red(w[2] + 7 * w[8]),
            red(w[3] + 7 * w[9]),
            red(w[4] + 7 * w[10]),
            red(w[5]),
        ])
    }
}
/// `sum_i a[i] * b[i]`.
pub fn dot_q6(a: &[Q6], b: &[Q6]) -> Q6 {
    let mut acc = Lazy::default();
    for (x, y) in a.iter().zip(b) {
        acc.add_product(x, y);
    }
    acc.finish()
}
/// `(sum a0*b0, sum (a1-a0)*(b1-b0))` over equal-length halves.
pub fn sumcheck_pair_q6(a0: &[Q6], a1: &[Q6], b0: &[Q6], b1: &[Q6]) -> (Q6, Q6) {
    let (mut c0, mut c2) = (Lazy::default(), Lazy::default());
    for i in 0..a0.len() {
        c0.add_product(&a0[i], &b0[i]);
        c2.add_product(&(a1[i] - a0[i]), &(b1[i] - b0[i]));
    }
    (c0.finish(), c2.finish())
}
/// `sum_i a[i] * b[i]` for canonical base-field `b`.
pub fn dot_base(a: &[Q6], b: &[u32]) -> Q6 {
    let mut out = [0u64; 6];
    for (xs, ys) in a.chunks(1 << 15).zip(b.chunks(1 << 15)) {
        let mut m = [0u64; 6];
        for (x, &y) in xs.iter().zip(ys) {
            for k in 0..6 {
                m[k] += u64::from(x.0[k]) * u64::from(y);
            }
        }
        for k in 0..6 {
            out[k] += u64::from(red(m[k]));
        }
    }
    Q6(out.map(red))
}
/// `acc[i] += sum_j scalars[j] * points[j]^i` for base-field points; on return
/// `scalars[j]` has been multiplied by `points[j]^acc.len()`, as in the generic routine.
pub fn geometric_accumulate_base(acc: &mut [Q6], scalars: &mut [Q6], points: &[u32]) {
    let t = points.len();
    assert!(t < 1 << 16 && scalars.len() == t);
    let coords: [Vec<u32>; 6] = core::array::from_fn(|k| scalars.iter().map(|s| s.0[k]).collect());
    let mut power = vec![1u32; t];
    for entry in acc.iter_mut() {
        for k in 0..6 {
            let mut sum = 0u64;
            for (c, p) in coords[k].iter().zip(&power) {
                sum += u64::from(*c) * u64::from(*p);
            }
            entry.0[k] = addm(entry.0[k], red(sum));
        }
        for (p, x) in power.iter_mut().zip(points) {
            *p = red(u64::from(*p) * u64::from(*x));
        }
    }
    for (s, p) in scalars.iter_mut().zip(&power) {
        *s = s.mul_base(*p);
    }
}

pub fn coordinates(x: Q6) -> [Q; 6] {
    x.0.map(u32_to_q)
}
pub fn from_coordinates(a: [Q; 6]) -> Q6 {
    Q6(a.map(q_to_u32))
}
/// Strict 18-byte little-endian decoding (three bytes per coefficient).
pub fn decode(b: &[u8]) -> Option<Q6> {
    read_coords(b.try_into().ok()?)
}
pub fn encode(x: Q6) -> Vec<u8> {
    x.encode().as_ref().to_vec()
}
pub fn base_engine() -> NttEngine<Q> {
    NttEngine::new(8_380_416, Q::from(10u64))
}
pub fn extension_engine() -> NttEngine<Q6> {
    let order = 50_282_496u64;
    let exponent = [14_132_246_885_917_765_633u64, 373_471_292_602_275u64];
    for i in 1..1000u32 {
        let a = Q6(core::array::from_fn(|j| i + j as u32));
        let r = a.pow(exponent);
        if r.pow([order]) == Q6::ONE && [2, 3, 11, 31].iter().all(|p| r.pow([order / p]) != Q6::ONE)
        {
            return NttEngine::new(order as usize, r);
        }
    }
    panic!("Q6 root search");
}

#[cfg(test)]
mod tests {
    use super::*;
    use ark_ff::UniformRand;
    use ark_std::rand::{rngs::StdRng, SeedableRng};
    #[test]
    fn arithmetic_matches_schoolbook_and_field_laws() {
        let mut rng = StdRng::seed_from_u64(7);
        let x = Q6([0, 1, 0, 0, 0, 0]);
        assert_eq!(x.pow([6u64]), Q6::from(7u64));
        for _ in 0..200 {
            let (a, b, c) = (Q6::rand(&mut rng), Q6::rand(&mut rng), Q6::rand(&mut rng));
            let mut product = [0u64; 6];
            for j in 0..6 {
                for k in 0..6 {
                    let t = u64::from(a.0[j]) * u64::from(b.0[k]) % P64;
                    let t = if j + k >= 6 { t * 7 % P64 } else { t };
                    product[(j + k) % 6] = (product[(j + k) % 6] + t) % P64;
                }
            }
            assert_eq!((a * b).0.map(u64::from), product);
            assert_eq!(a * b, b * a);
            assert_eq!((a + b) * c, a * c + b * c);
            assert_eq!(a - b + b, a);
            assert_eq!(a + (-a), Q6::ZERO);
            assert_eq!(a * a.inverse().unwrap(), Q6::ONE);
            assert_eq!(decode(&encode(a)), Some(a));
            assert_eq!(from_coordinates(coordinates(a)), a);
            let s = Q::rand(&mut rng);
            assert_eq!(a.mul_by_base_prime_field(&s), a * Q6::from_base_prime_field(s));
            // Frobenius is x -> x^q and is multiplicative.
            let mut f = a;
            for p in 0..=6 {
                assert_eq!(a.frobenius_map(p), f);
                f = f.pow([P64]);
            }
            assert_eq!((a * b).frobenius_map(1), a.frobenius_map(1) * b.frobenius_map(1));
            let mut bytes = Vec::new();
            a.serialize_compressed(&mut bytes).unwrap();
            assert_eq!(bytes.len(), 18);
            assert_eq!(Q6::deserialize_compressed(&bytes[..]).unwrap(), a);
        }
        let xs: Vec<Q6> = (0..20000).map(|_| Q6::rand(&mut rng)).collect();
        let ys: Vec<Q6> = (0..20000).map(|_| Q6::rand(&mut rng)).collect();
        let slow: Q6 = xs.iter().zip(&ys).map(|(a, b)| *a * *b).sum();
        assert_eq!(dot_q6(&xs, &ys), slow);
        let (c0, c2) = sumcheck_pair_q6(&xs[..10000], &xs[10000..], &ys[..10000], &ys[10000..]);
        let e0: Q6 = (0..10000).map(|i| xs[i] * ys[i]).sum();
        let e2: Q6 = (0..10000).map(|i| (xs[i + 10000] - xs[i]) * (ys[i + 10000] - ys[i])).sum();
        assert_eq!((c0, c2), (e0, e2));
        let bs: Vec<u32> = (0..20000u32).map(|i| (i * 2_654_435 + 17) % P).collect();
        let slow: Q6 = xs.iter().zip(&bs).map(|(a, b)| a.mul_base(*b)).sum();
        assert_eq!(dot_base(&xs, &bs), slow);
        let points: Vec<u32> = (0..37u32).map(|i| (i * 7919 + 3) % P).collect();
        let mut scalars: Vec<Q6> = xs[..37].to_vec();
        let mut expected = ys[..500].to_vec();
        let mut running = scalars.clone();
        for e in expected.iter_mut() {
            for (s, p) in running.iter_mut().zip(&points) {
                *e += *s;
                *s = s.mul_base(*p);
            }
        }
        let mut acc = ys[..500].to_vec();
        geometric_accumulate_base(&mut acc, &mut scalars, &points);
        assert_eq!(acc, expected);
        assert_eq!(scalars, running);
        assert!(decode(&[255; 18]).is_none());
        assert!(Q6::ZERO.inverse().is_none());
        assert_eq!(Q6::from(-1i64), Q6::NEG_ONE);
        let _ = base_engine();
        let _ = extension_engine();
    }
}

#[cfg(test)]
mod encoder_tests {
    use super::*;
    use crate::{
        algebra::ntt::{PolynomialSegment, Polynomials, ReedSolomon},
        buffer::{Buffer, BufferOps},
    };
    #[test]
    fn mixed_radix_matches_horner() {
        let e = base_engine();
        for n in [11, 31, 22, 33, 62, 341, 682, 1023, 2046] {
            let k = (n / 2).max(2);
            let c: Vec<Q> = (0..k).map(|i| Q::from((i * i + 7) as u64)).collect();
            let b: Buffer<Q> = c.clone().into();
            let bs = [&b];
            let seg = [PolynomialSegment::from_rows(&bs, 1)];
            let actual = e.interleaved_encode(Polynomials::from_segments(&seg), n);
            let ids = (0..n).collect::<Vec<_>>();
            for (y, x) in actual
                .to_slice()
                .iter()
                .zip(e.evaluation_points(k, n, &ids))
            {
                assert_eq!(*y, c.iter().rev().fold(Q::ZERO, |a, c| a * x + c));
            }
        }
    }
}
