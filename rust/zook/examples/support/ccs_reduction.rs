//! Experimental degree-four CCS reduction. Algebraic checks are implemented;
//! a zero-knowledge/extraction/composition theorem for these masks is NOT claimed.
use std::{str::FromStr, time::Instant};

use ark_ff::{AdditiveGroup, Field};
use serde_json::Value;
use sha2::{Digest, Sha256};
use whir::{
    algebra::{fields::P256, linear_form::Covector},
    transcript::{
        ProverState, VerificationError, VerificationResult, VerifierMessage, VerifierState,
    },
};

pub type F = P256;
pub type Sponge = spongefish::instantiations::Hash<sha2::Sha256>;
pub const VARIABLES: usize = 14;
pub const TABLE_SIZE: usize = 1 << VARIABLES;
pub const WITNESS_SIZE: usize = 2048;
const INNER: usize = 4 * VARIABLES * 2;
const ROW_VARIABLES: usize = 11;
pub const PROTOCOL: &str = "experimental-ccs-degree4-v2;geometric-rs;generator=2;limit=1048576;term-order=row-slot;variables=14;lsb-first;mu-before-u-epsilon;epsilon-nonzero;terminal-alpha-not-0-1;round-messages=monomial-coefficients";

/// Wide336 is the original design and remains the default. Terminal92 is an
/// explicit research variant: the four inner masks use only the last variable.
/// Its honest-verifier masking lemma does not establish full protocol ZK.
#[derive(Clone, Copy, Debug)]
pub enum MaskLayout {
    Wide336,
    Terminal92,
}
impl MaskLayout {
    pub fn size(self) -> usize {
        match self {
            Self::Wide336 => 336,
            Self::Terminal92 => 92,
        }
    }
    pub fn description(self) -> &'static str {
        match self {
        Self::Wide336=>"wide336;eta=X(X-1)(a+bX);eta-order=h-j-ab;xi-counts=16x14;xi-order=j-degree",
        Self::Terminal92=>"terminal92;eta_h=a_h*X_last*(X_last-1);eta-order=h;xi-counts=6x13+10;xi-order=j-degree",
    }
    }
    fn xi_count(self, j: usize) -> usize {
        match self {
            Self::Wide336 => 16,
            Self::Terminal92 => {
                if j + 1 == VARIABLES {
                    10
                } else {
                    6
                }
            }
        }
    }
    fn xi_start(self, j: usize) -> usize {
        match self {
            Self::Wide336 => INNER + j * 16,
            Self::Terminal92 => 4 + j * 6,
        }
    }
    fn factor_degree(self, j: usize) -> usize {
        match self {
            Self::Wide336 => 3,
            Self::Terminal92 => {
                if j + 1 == VARIABLES {
                    2
                } else {
                    1
                }
            }
        }
    }
    fn eta_coeff(self, aux: &[F], h: usize, j: usize) -> [F; 4] {
        match self {
            Self::Wide336 => {
                let at = 2 * (h * VARIABLES + j);
                let a = aux[at];
                let b = aux[at + 1];
                [F::ZERO, -a, a - b, b]
            }
            Self::Terminal92 => {
                if j + 1 == VARIABLES {
                    [F::ZERO, -aux[h], aux[h], F::ZERO]
                } else {
                    [F::ZERO; 4]
                }
            }
        }
    }
    pub fn round_fields(self) -> usize {
        (0..VARIABLES).map(|j| self.xi_count(j)).sum()
    }
}

#[derive(Clone)]
pub struct Product {
    pub row: usize,
    pub coefficient: F,
    pub factors: [Vec<(usize, F)>; 4],
}

/// Public sparse coefficients are classified once. Unit coefficients need no
/// multiplication in either matrix-vector or transposed-matrix evaluation.
#[derive(Clone, Default)]
struct SparseLinearMap {
    positive: [Vec<(usize, usize)>; 3],
    negative: [Vec<(usize, usize)>; 3],
    general: Vec<(usize, usize, F)>,
}
impl SparseLinearMap {
    fn insert(&mut self, row: usize, column: usize, coefficient: F) {
        if coefficient == F::ZERO {
            return;
        }
        for i in 0..3 {
            let small = F::from(i as u64 + 1);
            if coefficient == small {
                self.positive[i].push((row, column));
                return;
            }
            if coefficient == -small {
                self.negative[i].push((row, column));
                return;
            }
        }
        self.general.push((row, column, coefficient));
    }
    fn apply(&self, source: &[F], target: &mut [F]) {
        for &(row, column) in &self.positive[0] {
            target[row] += source[column];
        }
        for &(row, column) in &self.negative[0] {
            target[row] -= source[column];
        }
        for &(row, column) in &self.positive[1] {
            target[row] += source[column].double();
        }
        for &(row, column) in &self.negative[1] {
            target[row] -= source[column].double();
        }
        for &(row, column) in &self.positive[2] {
            target[row] += source[column].double() + source[column];
        }
        for &(row, column) in &self.negative[2] {
            target[row] -= source[column].double() + source[column];
        }
        for &(row, column, coefficient) in &self.general {
            target[row] += coefficient * source[column];
        }
    }
    fn transpose_apply(&self, source: &[F], target: &mut [F]) {
        for &(row, column) in &self.positive[0] {
            target[column] += source[row];
        }
        for &(row, column) in &self.negative[0] {
            target[column] -= source[row];
        }
        for &(row, column) in &self.positive[1] {
            target[column] += source[row].double();
        }
        for &(row, column) in &self.negative[1] {
            target[column] -= source[row].double();
        }
        for &(row, column) in &self.positive[2] {
            target[column] += source[row].double() + source[row];
        }
        for &(row, column) in &self.negative[2] {
            target[column] -= source[row].double() + source[row];
        }
        for &(row, column, coefficient) in &self.general {
            target[column] += coefficient * source[row];
        }
    }
}

#[derive(Clone)]
struct FactorPlan {
    /// Public constant coefficients only; no witness or instance values cached.
    constants: Vec<F>,
    constant_form: SparseLinearMap,
    public: SparseLinearMap,
    private: SparseLinearMap,
}
impl FactorPlan {
    fn new() -> Self {
        Self {
            constants: vec![F::ZERO; TABLE_SIZE],
            constant_form: SparseLinearMap::default(),
            public: SparseLinearMap::default(),
            private: SparseLinearMap::default(),
        }
    }
}

#[derive(Clone)]
pub struct Circuit {
    pub digest: String,
    pub circuit_id: String,
    pub columns: usize,
    pub rows: usize,
    pub source_columns: usize,
    pub column_sources: Vec<usize>,
    pub products: Vec<Product>,
    execution: [FactorPlan; 4],
}

pub fn scalar(value: &Value) -> F {
    let text = value
        .as_str()
        .expect("field elements must be decimal strings");
    let f = F::from_str(text).expect("invalid field element");
    assert_eq!(f.to_string(), text, "noncanonical field element");
    f
}
fn integer(value: &Value) -> usize {
    usize::try_from(value.as_u64().expect("unsigned integer")).unwrap()
}
impl Circuit {
    /// The separately checked canonical CCS artifact is the input, not a second
    /// unchecked factorization. Dropping a product with a zero row is exact.
    pub fn load(bytes: &[u8]) -> Self {
        let mut json: Value = serde_json::from_slice(bytes).expect("public CCS JSON");
        assert_eq!(json["format"], "zkgolf-ccs-v1");
        assert_eq!(
            json["field_prime"],
            "115792089210356248762697446949407573530086143415290314195533631308867097853951"
        );
        assert_eq!(json["constant_column"], 0);
        assert_eq!(json["public_columns"], serde_json::json!([1, 2, 3]));
        assert_eq!(json["max_degree"], 4);
        let circuit_id = json["circuit_id"].as_str().unwrap().to_owned();
        json.as_object_mut().unwrap().remove("circuit_id");
        assert_eq!(
            hex::encode(Sha256::digest(serde_json::to_vec(&json).unwrap())),
            circuit_id,
            "public circuit identity mismatch"
        );
        let columns = integer(&json["columns"]);
        let rows = integer(&json["rows"]);
        assert!(columns >= 4 && columns - 4 <= WITNESS_SIZE && rows <= 1 << ROW_VARIABLES);
        let private: Vec<usize> = json["private_columns"]
            .as_array()
            .unwrap()
            .iter()
            .map(integer)
            .collect();
        assert_eq!(private, (4..columns).collect::<Vec<_>>());
        let column_sources: Vec<usize> = json["column_sources"]
            .as_array()
            .unwrap()
            .iter()
            .map(integer)
            .collect();
        assert_eq!(column_sources.len(), columns);
        let matrices: Vec<Vec<Vec<(usize, F)>>> = json["matrices"]
            .as_array()
            .unwrap()
            .iter()
            .map(|matrix| {
                let mut sparse = vec![Vec::new(); rows];
                let mut previous = None;
                for entry in matrix.as_array().unwrap() {
                    let row = integer(&entry[0]);
                    let col = integer(&entry[1]);
                    let coeff = scalar(&entry[2]);
                    assert!(row < rows && col < columns && coeff != F::ZERO);
                    assert!(previous.is_none_or(|p| p < (row, col)));
                    previous = Some((row, col));
                    sparse[row].push((col, coeff));
                }
                sparse
            })
            .collect();
        let mut products = Vec::new();
        for term in json["terms"].as_array().unwrap() {
            let coefficient = scalar(&term["coefficient"]);
            let ids: Vec<usize> = term["matrices"]
                .as_array()
                .unwrap()
                .iter()
                .map(integer)
                .collect();
            assert!(ids.len() <= 4 && ids.iter().all(|&id| id < matrices.len()));
            for row in 0..rows {
                if ids.iter().any(|&id| matrices[id][row].is_empty()) {
                    continue;
                }
                let factors = std::array::from_fn(|h| {
                    if h < ids.len() {
                        matrices[ids[h]][row].clone()
                    } else {
                        vec![(0, F::ONE)]
                    }
                });
                products.push(Product {
                    row,
                    coefficient,
                    factors,
                });
            }
        }
        assert!(products.len() <= TABLE_SIZE);
        // The canonical CCS importer visits slots, then rows. Permute whole
        // products into row/slot order: adjacent terms of the same equation
        // have the same public weight. No factor, coefficient or equation is
        // changed, and no extra padded term is introduced between equations.
        let product_count = products.len();
        let mut indexed: Vec<_> = products.into_iter().enumerate().collect();
        indexed.sort_unstable_by_key(|(original, product)| (product.row, *original));
        let mut permutation: Vec<_> = indexed.iter().map(|(original, _)| *original).collect();
        permutation.sort_unstable();
        assert!(
            permutation.iter().copied().eq(0..product_count),
            "term layout must be an exact permutation"
        );
        let products: Vec<_> = indexed.into_iter().map(|(_, product)| product).collect();
        let mut execution = std::array::from_fn(|_| FactorPlan::new());
        for (row, product) in products.iter().enumerate() {
            for h in 0..4 {
                for &(column, coefficient) in &product.factors[h] {
                    match column {
                        0 => {
                            execution[h].constants[row] += coefficient;
                            execution[h].constant_form.insert(row, 0, coefficient);
                        }
                        1..=3 => execution[h].public.insert(row, column - 1, coefficient),
                        _ => execution[h].private.insert(row, column - 4, coefficient),
                    }
                }
            }
        }
        Self {
            digest: hex::encode(Sha256::digest(bytes)),
            circuit_id,
            columns,
            rows,
            source_columns: integer(&json["source_columns"]),
            column_sources,
            products,
            execution,
        }
    }

    pub fn sample(&self, bytes: &[u8]) -> ([F; 3], Vec<F>) {
        let json: Vec<Value> = serde_json::from_slice(bytes).expect("separate source witness JSON");
        assert_eq!(json.len(), self.source_columns);
        let source: Vec<F> = json.iter().map(scalar).collect();
        assert_eq!(source[0], F::ONE);
        let z: Vec<F> = self.column_sources.iter().map(|&i| source[i]).collect();
        let public = [z[1], z[2], z[3]];
        let mut witness = z[4..].to_vec();
        witness.resize(WITNESS_SIZE, F::ZERO);
        self.check_sparse_execution(&public, &witness);
        self.check_witness(&public, &witness);
        (public, witness)
    }
    fn coordinate(public: &[F; 3], witness: &[F], column: usize) -> F {
        match column {
            0 => F::ONE,
            1..=3 => public[column - 1],
            _ => witness[column - 4],
        }
    }
    pub fn tables(&self, public: &[F; 3], witness: &[F]) -> [Vec<F>; 4] {
        assert_eq!(witness.len(), WITNESS_SIZE);
        let mut tables = std::array::from_fn(|h| self.execution[h].constants.clone());
        for h in 0..4 {
            self.execution[h].public.apply(public, &mut tables[h]);
            self.execution[h].private.apply(witness, &mut tables[h]);
        }
        tables
    }

    /// Independent multiplication-only reference for the complete actual circuit.
    /// This is an import-time check; it is never reused as private proving work.
    fn check_sparse_execution(&self, public: &[F; 3], witness: &[F]) {
        let tables = self.tables(public, witness);
        let eq = eq_table(
            &(0..VARIABLES)
                .map(|i| F::from(i as u64 + 2))
                .collect::<Vec<_>>(),
        );
        for h in 0..4 {
            let mut reference = vec![F::ZERO; self.columns];
            for (t, product) in self.products.iter().enumerate() {
                let direct: F = product.factors[h]
                    .iter()
                    .map(|&(column, coefficient)| {
                        coefficient * Self::coordinate(public, witness, column)
                    })
                    .sum();
                assert_eq!(
                    tables[h][t], direct,
                    "compiled factor table differs from public sparse matrix"
                );
                for &(column, coefficient) in &product.factors[h] {
                    reference[column] += eq[t] * coefficient;
                }
            }
            assert!(tables[h][self.products.len()..]
                .iter()
                .all(|&x| x == F::ZERO));
            let mut actual = vec![F::ZERO; self.columns];
            self.execution[h]
                .constant_form
                .transpose_apply(&eq, &mut actual[..1]);
            self.execution[h]
                .public
                .transpose_apply(&eq, &mut actual[1..4]);
            self.execution[h]
                .private
                .transpose_apply(&eq, &mut actual[4..]);
            assert_eq!(
                actual, reference,
                "compiled transposed factor matrix differs"
            );
        }
    }
    pub fn check_witness(&self, public: &[F; 3], witness: &[F]) {
        let tables = self.tables(public, witness);
        let mut residual = vec![F::ZERO; self.rows];
        for (t, product) in self.products.iter().enumerate() {
            residual[product.row] +=
                product.coefficient * (0..4).map(|h| tables[h][t]).product::<F>();
        }
        assert!(
            residual.iter().all(|x| *x == F::ZERO),
            "sample does not satisfy CCS"
        );
    }
    fn weight_table(&self, u: &[F]) -> Vec<F> {
        let rows = eq_table(u);
        let mut w = vec![F::ZERO; TABLE_SIZE];
        for (i, t) in self.products.iter().enumerate() {
            w[i] = if t.coefficient == F::ONE {
                rows[t.row]
            } else {
                t.coefficient * rows[t.row]
            };
        }
        w
    }
}

pub struct Claims {
    pub witness: Vec<Covector<F>>,
    pub auxiliary: Vec<Covector<F>>,
    pub values: Vec<F>,
}
impl Claims {
    pub fn assert_values(&self, witness: &[F], aux: &[F]) {
        for ((w, a), v) in self.witness.iter().zip(&self.auxiliary).zip(&self.values) {
            let actual: F = w
                .vector
                .iter()
                .zip(witness)
                .map(|(a, b)| *a * b)
                .chain(a.vector.iter().zip(aux).map(|(a, b)| *a * b))
                .sum();
            assert_eq!(actual, *v, "mixed terminal claim inconsistent");
        }
    }
}
pub struct Timings {
    pub tables_ms: f64,
    pub sumcheck_ms: f64,
    pub covectors_ms: f64,
}
fn elapsed(start: Instant) -> f64 {
    start.elapsed().as_secs_f64() * 1000.0
}
fn eq_table(point: &[F]) -> Vec<F> {
    let mut out = vec![F::ONE];
    for &r in point {
        let len = out.len();
        out.resize(len * 2, F::ZERO);
        for i in 0..len {
            let right = out[i] * r;
            out[i + len] = right;
            out[i] -= right;
        }
    }
    out
}
fn evaluate(coeff: &[F], x: F) -> F {
    coeff.iter().rev().fold(F::ZERO, |v, c| v * x + c)
}
fn eta(layout: MaskLayout, aux: &[F], h: usize, j: usize, x: F) -> F {
    evaluate(&layout.eta_coeff(aux, h, j), x)
}
fn xi(layout: MaskLayout, aux: &[F], j: usize) -> &[F] {
    let at = layout.xi_start(j);
    &aux[at..at + layout.xi_count(j)]
}
fn mu(layout: MaskLayout, aux: &[F]) -> F {
    F::from(1u64 << (VARIABLES - 1))
        * (0..VARIABLES)
            .map(|j| xi(layout, aux, j)[0] + xi(layout, aux, j).iter().sum::<F>())
            .sum::<F>()
}
fn challenge<T: VerifierMessage<U = u8>>(state: &mut T, non_boolean: bool) -> F {
    loop {
        let x: F = state.verifier_message();
        if !non_boolean || (x != F::ZERO && x != F::ONE) {
            return x;
        }
    }
}
fn nonzero<T: VerifierMessage<U = u8>>(state: &mut T) -> F {
    loop {
        let x: F = state.verifier_message();
        if x != F::ZERO {
            return x;
        }
    }
}
fn fold(table: &mut Vec<F>, x: F) {
    let half = table.len() / 2;
    for i in 0..half {
        table[i] = table[2 * i] + x * (table[2 * i + 1] - table[2 * i]);
    }
    table.truncate(half);
}

/// Exact degree-four product using 12 field multiplications.
#[inline]
fn four_linear_product(f: &[[F; 2]; 4]) -> [F; 5] {
    #[inline]
    fn pair(a: &[F; 2], b: &[F; 2]) -> [F; 3] {
        let x = a[0] * b[0];
        let z = a[1] * b[1];
        [x, (a[0] + a[1]) * (b[0] + b[1]) - x - z, z]
    }
    let a = pair(&f[0], &f[1]);
    let b = pair(&f[2], &f[3]);
    let z0 = a[0] * b[0];
    let z1 = a[1] * b[1];
    let z2 = a[2] * b[2];
    [
        z0,
        (a[0] + a[1]) * (b[0] + b[1]) - z0 - z1,
        (a[0] + a[2]) * (b[0] + b[2]) - z0 - z2 + z1,
        (a[1] + a[2]) * (b[1] + b[2]) - z1 - z2,
        z2,
    ]
}

/// Exact degree-five product using 20 field multiplications instead of the
/// generic convolution's 28. Only the arithmetic schedule changes.
#[inline]
fn five_linear_product(f: &[[F; 2]; 5]) -> [F; 6] {
    let c = four_linear_product(&[f[0], f[1], f[2], f[3]]);
    let r = f[4];
    let s = r[0] + r[1];
    let u0 = c[0] * r[0];
    let v0 = c[1] * r[1];
    let m0 = (c[0] + c[1]) * s - u0 - v0;
    let u1 = c[2] * r[0];
    let v1 = c[3] * r[1];
    let m1 = (c[2] + c[3]) * s - u1 - v1;
    let u2 = c[4] * r[0];
    let v2 = c[4] * r[1];
    [u0, m0, v0 + u1, m1, v1 + u2, v2]
}

/// A constant public weight reduces the product to 12+5=17 multiplies.
#[inline]
fn constant_weight_product(weight: F, factors: &[[F; 2]; 4]) -> [F; 6] {
    let c = four_linear_product(factors);
    [
        c[0] * weight,
        c[1] * weight,
        c[2] * weight,
        c[3] * weight,
        c[4] * weight,
        F::ZERO,
    ]
}

/// Configured monomial coefficients per round. Future eta terms vanish on Boolean
/// suffixes; fixed previous eta evaluations are added to each factor constant.
fn round_polynomial(
    layout: MaskLayout,
    tables: &[Vec<F>; 4],
    w: &[F],
    aux: &[F],
    j: usize,
    prior_eta: &[F; 4],
    prior_xi: F,
    epsilon: F,
) -> Vec<F> {
    let mut result = vec![F::ZERO; layout.xi_count(j)];
    let factor_degree = layout.factor_degree(j);
    if factor_degree == 1 {
        for i in 0..w.len() / 2 {
            // The weight table and its folds depend only on the circuit and
            // public verifier challenges. No branch examines a private factor.
            let weight = w[2 * i];
            let delta = w[2 * i + 1] - weight;
            if weight == F::ZERO && delta == F::ZERO {
                continue;
            }
            let factors: [[F; 2]; 4] = std::array::from_fn(|h| {
                [
                    tables[h][2 * i] + prior_eta[h],
                    tables[h][2 * i + 1] - tables[h][2 * i],
                ]
            });
            let polynomial = if delta == F::ZERO {
                constant_weight_product(weight, &factors)
            } else {
                five_linear_product(&[
                    [weight, delta],
                    factors[0],
                    factors[1],
                    factors[2],
                    factors[3],
                ])
            };
            for d in 0..6 {
                result[d] += polynomial[d];
            }
        }
    } else {
        for i in 0..w.len() / 2 {
            let mut polynomial = [F::ZERO; 14];
            polynomial[0] = w[2 * i];
            polynomial[1] = w[2 * i + 1] - w[2 * i];
            let mut degree = 1;
            for h in 0..4 {
                let mut factor = layout.eta_coeff(aux, h, j);
                factor[0] += tables[h][2 * i] + prior_eta[h];
                factor[1] += tables[h][2 * i + 1] - tables[h][2 * i];
                let mut next = [F::ZERO; 14];
                for d in 0..=degree {
                    for e in 0..=factor_degree {
                        next[d + e] += polynomial[d] * factor[e];
                    }
                }
                polynomial = next;
                degree += factor_degree;
            }
            for d in 0..=degree {
                result[d] += polynomial[d];
            }
        }
    }
    let suffix = F::from((1usize << (VARIABLES - j - 1)) as u64);
    for d in 0..result.len() {
        result[d] = epsilon * result[d] + suffix * xi(layout, aux, j)[d];
    }
    result[0] += suffix * prior_xi;
    if j + 1 < VARIABLES {
        result[0] += F::from((1usize << (VARIABLES - j - 2)) as u64)
            * (j + 1..VARIABLES)
                .map(|l| xi(layout, aux, l)[0] + xi(layout, aux, l).iter().sum::<F>())
                .sum::<F>();
    }
    result
}

fn derive_claims(
    layout: MaskLayout,
    circuit: &Circuit,
    public: &[F; 3],
    alpha: &[F],
    masked: &[F; 4],
    outer: &[F],
    mu_value: F,
) -> Claims {
    let eq = eq_table(alpha);
    let mut witness: Vec<_> = (0..19)
        .map(|i| {
            Covector::new(if i < 4 {
                vec![F::ZERO; WITNESS_SIZE]
            } else {
                Vec::new()
            })
        })
        .collect();
    let mut auxiliary = vec![Covector::new(vec![F::ZERO; layout.size()]); 19];
    let mut values = vec![F::ZERO; 19];
    for h in 0..4 {
        let plan = &circuit.execution[h];
        plan.private.transpose_apply(&eq, &mut witness[h].vector);
        let mut constant = [F::ZERO];
        let mut public_coefficients = [F::ZERO; 3];
        plan.constant_form.transpose_apply(&eq, &mut constant);
        plan.public.transpose_apply(&eq, &mut public_coefficients);
        let public_part = constant[0]
            + public_coefficients
                .iter()
                .zip(public)
                .map(|(coefficient, value)| *coefficient * value)
                .sum::<F>();
        match layout {
            MaskLayout::Wide336 => {
                for j in 0..VARIABLES {
                    let x = alpha[j];
                    let s = x * (x - F::ONE);
                    let at = 2 * (h * VARIABLES + j);
                    auxiliary[h].vector[at] = s;
                    auxiliary[h].vector[at + 1] = s * x;
                }
            }
            MaskLayout::Terminal92 => {
                let x = alpha[VARIABLES - 1];
                auxiliary[h].vector[h] = x * (x - F::ONE);
            }
        }
        values[h] = masked[h] - public_part;
    }
    for j in 0..VARIABLES {
        let mut power = F::ONE;
        for d in 0..layout.xi_count(j) {
            auxiliary[4 + j].vector[layout.xi_start(j) + d] = power;
            power *= alpha[j];
        }
        values[4 + j] = outer[j];
    }
    let s = F::from(1u64 << (VARIABLES - 1));
    for j in 0..VARIABLES {
        for d in 0..layout.xi_count(j) {
            auxiliary[18].vector[layout.xi_start(j) + d] = if d == 0 { s + s } else { s };
        }
    }
    values[18] = mu_value;
    Claims {
        witness,
        auxiliary,
        values,
    }
}

pub fn prove(
    layout: MaskLayout,
    ps: &mut ProverState<Sponge>,
    circuit: &Circuit,
    public: &[F; 3],
    witness: &[F],
    aux: &[F],
) -> (Claims, Timings) {
    assert_eq!(aux.len(), layout.size());
    let start = Instant::now();
    let mut tables = circuit.tables(public, witness);
    let tables_ms = elapsed(start);
    let start = Instant::now();
    let mu_value = mu(layout, aux);
    ps.prover_message(&mu_value);
    let u: Vec<F> = ps.verifier_message_vec(ROW_VARIABLES);
    let epsilon = nonzero(ps);
    let mut w = circuit.weight_table(&u);
    let mut expected = mu_value;
    let mut prior_eta = [F::ZERO; 4];
    let mut prior_xi = F::ZERO;
    let mut alpha = Vec::new();
    for j in 0..VARIABLES {
        let polynomial =
            round_polynomial(layout, &tables, &w, aux, j, &prior_eta, prior_xi, epsilon);
        assert_eq!(
            polynomial[0] + polynomial.iter().sum::<F>(),
            expected,
            "sumcheck invariant"
        );
        ps.prover_messages(&polynomial);
        let x = challenge(ps, j + 1 == VARIABLES);
        expected = evaluate(&polynomial, x);
        alpha.push(x);
        for h in 0..4 {
            fold(&mut tables[h], x);
            prior_eta[h] += eta(layout, aux, h, j, x);
        }
        fold(&mut w, x);
        prior_xi += evaluate(xi(layout, aux, j), x);
    }
    let masked = std::array::from_fn(|h| tables[h][0] + prior_eta[h]);
    let outer: Vec<F> = (0..VARIABLES)
        .map(|j| evaluate(xi(layout, aux, j), alpha[j]))
        .collect();
    assert_eq!(
        expected,
        epsilon * w[0] * masked.iter().product::<F>() + outer.iter().sum::<F>()
    );
    ps.prover_messages(&masked);
    ps.prover_messages(&outer);
    let sumcheck_ms = elapsed(start);
    let start = Instant::now();
    let claims = derive_claims(layout, circuit, public, &alpha, &masked, &outer, mu_value);
    let covectors_ms = elapsed(start);
    (
        claims,
        Timings {
            tables_ms,
            sumcheck_ms,
            covectors_ms,
        },
    )
}

/// This verifier has no witness argument or access to private sample values.
pub fn verify(
    layout: MaskLayout,
    vs: &mut VerifierState<Sponge>,
    circuit: &Circuit,
    public: &[F; 3],
    alter_claim: bool,
) -> VerificationResult<Claims> {
    let mu_value: F = vs.prover_message()?;
    let u: Vec<F> = vs.verifier_message_vec(ROW_VARIABLES);
    let epsilon = nonzero(vs);
    let mut expected = mu_value;
    let mut alpha = Vec::new();
    for j in 0..VARIABLES {
        let polynomial: Vec<F> = vs.prover_messages_vec(layout.xi_count(j))?;
        if polynomial[0] + polynomial.iter().sum::<F>() != expected {
            return Err(VerificationError);
        }
        let x = challenge(vs, j + 1 == VARIABLES);
        alpha.push(x);
        expected = evaluate(&polynomial, x);
    }
    let mut masked = [F::ZERO; 4];
    for x in &mut masked {
        *x = vs.prover_message()?;
    }
    if alter_claim {
        masked[0] += F::ONE;
    }
    let outer: Vec<F> = vs.prover_messages_vec(VARIABLES)?;
    let eq = eq_table(&alpha);
    let rows = eq_table(&u);
    let w: F = circuit
        .products
        .iter()
        .enumerate()
        .map(|(t, product)| {
            let weight = eq[t] * rows[product.row];
            if product.coefficient == F::ONE {
                weight
            } else {
                weight * product.coefficient
            }
        })
        .sum();
    if expected != epsilon * w * masked.iter().product::<F>() + outer.iter().sum::<F>() {
        return Err(VerificationError);
    }
    Ok(derive_claims(
        layout, circuit, public, &alpha, &masked, &outer, mu_value,
    ))
}

/// Independent polynomial-evaluation and mixed-claim checks, run outside timing.
pub fn check_reduction() {
    fn slow_product(factors: &[[F; 2]]) -> Vec<F> {
        let mut reference = vec![F::ONE];
        for factor in factors {
            let mut next = vec![F::ZERO; reference.len() + 1];
            for (i, a) in reference.iter().enumerate() {
                for (j, b) in factor.iter().enumerate() {
                    next[i + j] += *a * b;
                }
            }
            reference = next;
        }
        reference
    }
    // Independent exact coefficient multiplication for synthetic full-field,
    // small, zero, and highest-monomial factors. Outside all proof timing.
    let mut seed = F::from(0x53554d434845434bu64);
    for case in 0..1024 {
        let factors: [[F; 2]; 5] = std::array::from_fn(|h| {
            std::array::from_fn(|k| {
                seed = seed.square() + F::from((case + 7 * h + 13 * k + 1) as u64);
                match case {
                    0 => F::ZERO,
                    1 => F::ONE,
                    2 => {
                        if k == 0 {
                            F::ZERO
                        } else {
                            F::ONE
                        }
                    }
                    3 => F::from((h + k) as u64),
                    _ => seed,
                }
            })
        });
        let reference = slow_product(&factors);
        let actual = five_linear_product(&factors);
        assert_eq!(actual.as_slice(), reference.as_slice());
        for x in [F::ZERO, F::ONE, -F::ONE, seed] {
            let direct: F = factors.iter().map(|f| f[0] + f[1] * x).product();
            assert_eq!(evaluate(&actual, x), direct);
        }
        let private = [factors[1], factors[2], factors[3], factors[4]];
        for weight in [F::ZERO, F::ONE, F::from(7), seed] {
            let full = [
                [weight, F::ZERO],
                private[0],
                private[1],
                private[2],
                private[3],
            ];
            let expected = slow_product(&full);
            assert_eq!(
                constant_weight_product(weight, &private).as_slice(),
                expected.as_slice()
            );
        }
    }
    // Exercise dispatch with zero, equal, unequal and mixed public weights.
    // Inner/outer masks are zero so direct polynomial accumulation is independent
    // of the optimized round's mask handling.
    let tables: [Vec<F>; 4] = std::array::from_fn(|h| {
        (0..8)
            .map(|i| F::from((h * 19 + i * 7 + 1) as u64))
            .collect()
    });
    for weights in [
        [0u64; 8],
        [7u64; 8],
        [0, 0, 3, 3, 0, 4, 5, 0],
        [1, 2, 3, 4, 5, 6, 7, 8],
    ] {
        let w: Vec<F> = weights.into_iter().map(F::from).collect();
        let actual = round_polynomial(
            MaskLayout::Terminal92,
            &tables,
            &w,
            &vec![F::ZERO; 92],
            11,
            &[F::ZERO; 4],
            F::ZERO,
            F::ONE,
        );
        let mut expected = vec![F::ZERO; 6];
        for i in 0..4 {
            let factors: [[F; 2]; 5] = std::array::from_fn(|h| {
                let t = if h == 0 { &w } else { &tables[h - 1] };
                [t[2 * i], t[2 * i + 1] - t[2 * i]]
            });
            for (a, b) in expected.iter_mut().zip(slow_product(&factors)) {
                *a += b;
            }
        }
        assert_eq!(
            actual, expected,
            "public weight branch changed round coefficients"
        );
    }
    for layout in [MaskLayout::Wide336, MaskLayout::Terminal92] {
        let aux: Vec<F> = (0..layout.size()).map(|i| F::from(i as u64 + 3)).collect();
        let tables: [Vec<F>; 4] =
            std::array::from_fn(|h| (0..8).map(|i| F::from((17 * h + i + 1) as u64)).collect());
        let w: Vec<F> = (0..8).map(|i| F::from(i as u64 + 29)).collect();
        let j = 11;
        let prior = [F::from(2), F::from(3), F::from(5), F::from(7)];
        let prior_xi = F::from(13);
        let epsilon = F::from(19);
        let poly = round_polynomial(layout, &tables, &w, &aux, j, &prior, prior_xi, epsilon);
        for x in [F::ZERO, F::ONE, F::from(2), F::from(31)] {
            let direct: F = (0..4)
                .map(|i| {
                    let weight = w[2 * i] + x * (w[2 * i + 1] - w[2 * i]);
                    epsilon
                        * weight
                        * (0..4)
                            .map(|h| {
                                tables[h][2 * i]
                                    + x * (tables[h][2 * i + 1] - tables[h][2 * i])
                                    + prior[h]
                                    + eta(layout, &aux, h, j, x)
                            })
                            .product::<F>()
                })
                .sum();
            let outer = F::from(4) * (prior_xi + evaluate(xi(layout, &aux, j), x))
                + F::from(2)
                    * (j + 1..VARIABLES)
                        .map(|l| xi(layout, &aux, l)[0] + xi(layout, &aux, l).iter().sum::<F>())
                        .sum::<F>();
            assert_eq!(evaluate(&poly, x), direct + outer);
        }
        let point = [F::from(2), F::from(3), F::from(7)];
        let mut folded = w.clone();
        for &x in &point {
            fold(&mut folded, x);
        }
        assert_eq!(
            folded[0],
            eq_table(&point)
                .iter()
                .zip(&w)
                .map(|(a, b)| *a * b)
                .sum::<F>()
        );
    }
}
