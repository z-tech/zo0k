//! Native ML-DSA field and an octic challenge extension, X^8-7.
//! Experimental benchmark types; validated by the accompanying harness.
use ark_ff::{AdditiveGroup, Field, Fp64, MontBackend, MontConfig, MontFp,
             QuadExtConfig, QuadExtField};
use whir::{algebra::ntt::{NttEngine, ReedSolomon, Polynomials, PolynomialSegment}, buffer::{Buffer, BufferOps}};

#[derive(MontConfig)]
#[modulus = "8380417"]
#[generator = "10"]
pub struct QConfig;
pub type Q = Fp64<MontBackend<QConfig, 1>>;
pub struct C2;
pub type Q2 = QuadExtField<C2>;
impl QuadExtConfig for C2 {
    type BasePrimeField = Q;
    type BaseField = Q;
    type FrobCoeff = Q;
    const DEGREE_OVER_BASE_PRIME_FIELD: usize = 2;
    const NONRESIDUE: Q = MontFp!("7");
    const FROBENIUS_COEFF_C1: &[Q] = &[MontFp!("1"), MontFp!("8380416")];
    fn mul_base_field_by_frob_coeff(v: &mut Q, p: usize) { *v *= Self::FROBENIUS_COEFF_C1[p%2]; }
}
pub struct C4;
pub type Q4 = QuadExtField<C4>;
impl QuadExtConfig for C4 {
    type BasePrimeField = Q;
    type BaseField = Q2;
    type FrobCoeff = Q;
    const DEGREE_OVER_BASE_PRIME_FIELD: usize = 4;
    const NONRESIDUE: Q2 = Q2::new(MontFp!("0"), MontFp!("1"));
    const FROBENIUS_COEFF_C1: &[Q] = &[
        MontFp!("1"), MontFp!("3572223"), MontFp!("8380416"), MontFp!("4808194")];
    fn mul_base_field_by_frob_coeff(v: &mut Q2, p: usize) {
        v.c0 *= Self::FROBENIUS_COEFF_C1[p%4]; v.c1 *= Self::FROBENIUS_COEFF_C1[p%4];
    }
    fn mul_base_field_by_nonresidue_in_place(v: &mut Q2) -> &mut Q2 {
        let a=v.c0; v.c0=v.c1*Q::from(7u64); v.c1=a; v
    }
}
pub struct C8;
pub type Q8 = QuadExtField<C8>;
impl QuadExtConfig for C8 {
    type BasePrimeField = Q;
    type BaseField = Q4;
    type FrobCoeff = Q;
    const DEGREE_OVER_BASE_PRIME_FIELD: usize = 8;
    const NONRESIDUE: Q4 = Q4::new(Q2::new(MontFp!("0"), MontFp!("0")), Q2::new(MontFp!("1"), MontFp!("0")));
    const FROBENIUS_COEFF_C1: &[Q] = &[
        MontFp!("1"), MontFp!("4618904"), MontFp!("3572223"), MontFp!("4614810"),
        MontFp!("8380416"), MontFp!("3761513"), MontFp!("4808194"), MontFp!("3765607")];
    fn mul_base_field_by_frob_coeff(v: &mut Q4, p: usize) {
        let s=Self::FROBENIUS_COEFF_C1[p%8];
        v.c0.c0*=s; v.c0.c1*=s; v.c1.c0*=s; v.c1.c1*=s;
    }
    fn mul_base_field_by_nonresidue_in_place(v: &mut Q4) -> &mut Q4 {
        let a=v.c0; v.c0=v.c1; C4::mul_base_field_by_nonresidue_in_place(&mut v.c0); v.c1=a; v
    }
}

pub fn sample(i: u64) -> Q8 {
    Q8::new(Q4::new(Q2::new(Q::from(i+1),Q::from(i+2)),Q2::new(Q::from(i+3),Q::from(i+4))),
            Q4::new(Q2::new(Q::from(i+5),Q::from(i+6)),Q2::new(Q::from(i+7),Q::from(i+8))))
}
pub fn base_engine() -> NttEngine<Q> {
    NttEngine::new(24576, Q::from(10u64).pow([341u64]))
}
pub fn extension_engine() -> NttEngine<Q8> {
    let order=196608u64;
    let exponent=[2552487551892640085u64,14426188547377139515u64,363650679155u64];
    for i in 0..1000 {
        let root=sample(i).pow(exponent);
        if root.pow([order])==Q8::ONE && root.pow([order/2])!=Q8::ONE && root.pow([order/3])!=Q8::ONE {
            return NttEngine::new(order as usize,root);
        }
    }
    panic!("primitive root search failed")
}
pub fn validate() {
    // X is the top tower generator; X^8=7. Each quadratic step is checked.
    let x=Q8::new(Q4::ZERO,Q4::ONE);
    assert_eq!(x.pow([8]),Q8::from(7u64));
    assert_eq!(Q::from(7u64).pow([4190208]),-Q::ONE);
    assert_eq!(C4::NONRESIDUE.pow([35115694546944]),-Q2::ONE);
    // Compare Frobenius against explicit q-th powers, including all coordinates.
    for i in 0..16 {
        let a=sample(i); let mut b=a;
        assert_eq!(a*a.inverse().unwrap(),Q8::ONE);
        for power in 0..=8 {
            let mut c=a; c.frobenius_map_in_place(power);
            assert_eq!(b,c); b=b.pow([8380417u64]);
        }
    }
    let _=base_engine(); let _=extension_engine();
    println!("native_field_validated=true degree=8 characteristic=8380417");
}

fn coordinates(v: Q8) -> [Q;8] { [v.c0.c0.c0,v.c0.c0.c1,v.c0.c1.c0,v.c0.c1.c1,v.c1.c0.c0,v.c1.c0.c1,v.c1.c1.c0,v.c1.c1.c1] }
// A coefficientwise implementation of the SAME extension-field RS code.
// There are no retained private values and no changed domains, roots, or security parameters.
#[derive(Debug)]
pub struct Coefficientwise {
    reference: NttEngine<Q8>,
    base: NttEngine<Q>,
}
impl Coefficientwise {
    pub fn new() -> Self {
        Self {
            base: NttEngine::new(24576, extension_engine().generator(24576).c0.c0.c0),
            reference: extension_engine(),
        }
    }
    fn usable(&self, n: usize) -> bool {
        if self.base.next_order(n) != Some(n) {
            return false;
        }
        let r = self.reference.generator(n);
        r == Q8::from_base_prime_field(self.base.generator(n))
    }
}
impl ReedSolomon<Q8> for Coefficientwise {
    fn next_order(&self, n: usize) -> Option<usize> {
        self.reference.next_order(n)
    }
    fn generator(&self, n: usize) -> Q8 {
        self.reference.generator(n)
    }
    fn evaluation_points(&self, k: usize, n: usize, ids: &[usize]) -> Vec<Q8> {
        self.reference.evaluation_points(k, n, ids)
    }
    fn interleaved_encode(&self, p: Polynomials<'_, Q8>, n: usize) -> Buffer<Q8> {
        if !self.usable(n) {
            return self.reference.interleaved_encode(p, n);
        }
        let count = p.len();
        let converted: Vec<Vec<Buffer<Q>>> = p
            .segments()
            .iter()
            .map(|s| {
                (0..s.buffer_count())
                    .map(|i| {
                        let v = s.buffer(i).to_slice();
                        let mut out = Vec::with_capacity(8 * v.len());
                        // Keep each logical polynomial's three coordinate-polynomials together.
                        for row in v.chunks(s.row_width().max(1)) {
                            for j in 0..8 {
                                out.extend(row.iter().map(|v| coordinates(*v)[j]));
                            }
                        }
                        out.into()
                    })
                    .collect()
            })
            .collect();
        let refs: Vec<Vec<&Buffer<Q>>> =
            converted.iter().map(|v| v.iter().collect()).collect();
        let segments: Vec<_> = p
            .segments()
            .iter()
            .zip(refs.iter())
            .map(|(s, r)| PolynomialSegment::new(r, s.rows_per_buffer() * 8, s.row_width()))
            .collect();
        let encoded = self
            .base
            .interleaved_encode(Polynomials::from_segments(&segments), n);
        assert_eq!(encoded.len(), count * 8 * n);
        encoded
            .to_slice()
            .chunks_exact(8)
            .map(|c| Q8::from_base_prime_field_elems(c.iter().copied()).unwrap())
            .collect::<Vec<_>>()
            .into()
    }
}

pub fn validate_encoder() {
    let engine=Coefficientwise::new();
    let reference=extension_engine();
    let mut count=0;
    for k in [7usize,137,2011,8001] {
        for rows in [1usize,2,8] {
            let a:Buffer<Q8>=(0..rows*k).map(|i|sample(i as u64)).collect::<Vec<_>>().into();
            let b:Buffer<Q8>=(0..rows*3).map(|i|sample((i+100) as u64)).collect::<Vec<_>>().into();
            let ar=[&a];let br=[&b];
            let segments=[PolynomialSegment::from_rows(&ar,rows),PolynomialSegment::from_rows(&br,rows)];
            let n=reference.next_order((k+3)*4).unwrap();
            let x=engine.interleaved_encode(Polynomials::from_segments(&segments),n);
            let y=reference.interleaved_encode(Polynomials::from_segments(&segments),n);
            assert_eq!(x.to_slice(),y.to_slice());
            assert_eq!(engine.evaluation_points(k+3,n,&[0,n/2,n-1]),reference.evaluation_points(k+3,n,&[0,n/2,n-1]));
            count+=1;
        }
    }
    println!("native_encoder_equivalence_cases={count} includes_extension_root_fallback=true");
}
