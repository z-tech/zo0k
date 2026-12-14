//! qverify: the Reed-Solomon code of Design Q, in the form the verifier needs (novel polynomial basis on an affine domain).
//! UNPROVED prototype (see `qverify_fold.rs` for the status of the whole verifier).
//!
//! Convention (SPEC section 3.1, and the vendored additive NTT with its standard basis beta_j = x^j, i.e. the integer 2^j):
//!   point of ambient index a of dimension-d domain:  L_d(a) = [affine] beta_d + sum_j bit_j(a) beta_j
//!   normalised subspace polynomials:  What_j(y) = W_j(y) / W_j(beta_j),  W_0(y) = y,  W_{j+1}(y) = W_j(y) (W_j(y) + W_j(beta_j))
//!   novel basis:  X_i(y) = prod_{j : bit_j(i) = 1} What_j(y)
//!   Enc_{d,K}(c)[x] = sum_{i<K} c_i X_i(L_d(x)),   Bas_{d,K}(x) = (X_i(L_d(x)))_{i<K}.
use flock_core::field::F128;

pub type F = F128;

/// Cheap named wall-clock spans for profiling the verifier (thread-local; `prof_take` drains). Costs ~40 ns per span.
pub mod prof {
    use std::cell::RefCell;
    use std::collections::BTreeMap;
    use std::time::Instant;
    thread_local! { static P: RefCell<BTreeMap<&'static str, (f64, u64)>> = RefCell::new(BTreeMap::new()); }
    pub struct Span(&'static str, Instant);
    pub fn span(name: &'static str) -> Span { Span(name, Instant::now()) }
    impl Drop for Span {
        fn drop(&mut self) {
            let d = self.1.elapsed().as_secs_f64();
            P.with(|p| { let mut p = p.borrow_mut(); let e = p.entry(self.0).or_insert((0.0, 0)); e.0 += d; e.1 += 1; });
        }
    }
    pub fn take() -> Vec<(&'static str, f64, u64)> { P.with(|p| std::mem::take(&mut *p.borrow_mut()).into_iter().map(|(k, (t, n))| (k, t, n)).collect()) }
}

/// beta_j: the j-th standard basis vector of F_{2^128} over F_2.
pub fn beta(j: usize) -> F {
    assert!(j < 128);
    if j < 64 { F { lo: 1u64 << j, hi: 0 } } else { F { lo: 0, hi: 1u64 << (j - 64) } }
}

pub fn dot(a: &[F], b: &[F]) -> F {
    assert_eq!(a.len(), b.len());
    // deferred reduction: sum of unreduced products, one reduction at the end
    let mut s = flock_core::field::F256Unreduced::ZERO;
    for (x, y) in a.iter().zip(b) {
        s ^= x.mul_unreduced(*y);
    }
    s.reduce()
}

/// Normalisers of the novel basis up to dimension `dim`.
#[derive(Clone, Debug)]
pub struct BasisCtx {
    pub dim: usize,
    w_beta: Vec<F>,
    inv_norm: Vec<F>,
}

impl BasisCtx {
    pub fn new(dim: usize) -> Self {
        let mut w_beta: Vec<F> = Vec::with_capacity(dim);
        for j in 0..dim {
            let mut t = beta(j);
            for i in 0..j {
                t = t * (t + w_beta[i]);
            }
            assert!(!t.is_zero(), "normaliser W_j(beta_j) vanishes");
            w_beta.push(t);
        }
        let inv_norm = w_beta.iter().map(|w| w.inv()).collect();
        Self { dim, w_beta, inv_norm }
    }

    /// What_j(y) for j < `bits`.
    pub fn xhat(&self, y: F, bits: usize) -> Vec<F> {
        assert!(bits <= self.dim);
        let mut out = Vec::with_capacity(bits);
        let mut w = y;
        for i in 0..bits {
            out.push(w * self.inv_norm[i]);
            w = w * (w + self.w_beta[i]);
        }
        out
    }

    /// `sum_{i<len} coeffs_i X_i(y)` by folding the coefficient vector over its bits from the top: `len` multiplications in all
    /// (against `2 len` for building `Bas` and taking a dot product).
    pub fn eval(&self, coeffs: &[F], y: F) -> F {
        let len = coeffs.len();
        if len == 1 {
            return coeffs[0];
        }
        let bits = (usize::BITS - (len - 1).leading_zeros()) as usize;
        let xh = self.xhat(y, bits);
        let mut c = coeffs.to_vec();
        for j in (0..bits).rev() {
            let half = 1usize << j;
            let n = c.len();
            for i in 0..half.min(n) {
                if i + half < n {
                    c[i] = c[i] + xh[j] * c[i + half];
                }
            }
            c.truncate(half.min(n));
        }
        c[0]
    }

    /// The vector (X_i(y))_{i<k}.
    pub fn bas(&self, k: usize, y: F) -> Vec<F> {
        assert!(k >= 1);
        let bits = (usize::BITS - (k - 1).leading_zeros()) as usize; // ceil(log2 k)
        let xh = self.xhat(y, bits);
        let mut v = Vec::with_capacity(1 << bits);
        v.push(F::ONE);
        for x in xh.iter().take(bits) {
            let len = v.len();
            for i in 0..len {
                let t = v[i] * *x;
                v.push(t);
            }
        }
        v.truncate(k);
        v
    }
}

/// An evaluation domain: a forest of perfect Merkle trees, tree `t` covering the ambient indices `[start_t, start_t + len_t)` of the
/// dimension-`d` ambient domain (`len_t` a power of two). Positions `0..n` are numbered tree after tree, ascending in the ambient index.
/// Design Q's level 0 at rate 0.6 is `d = 21`, trees `[(6*2^17, 2^18), (8*2^17, 2^20)]` (sixteenths 6..7 and 8..15).
#[derive(Clone, Debug)]
pub struct Domain {
    pub d: usize,
    pub trees: Vec<(usize, usize)>,
    pub affine: bool,
}

impl Domain {
    pub fn single(d: usize, affine: bool) -> Self {
        Self { d, trees: vec![(0, 1usize << d)], affine }
    }
    pub fn n(&self) -> usize {
        self.trees.iter().map(|t| t.1).sum()
    }
    pub fn validate(&self) -> Result<(), String> {
        let mut end = 0usize;
        for &(s, l) in &self.trees {
            if !l.is_power_of_two() || s < end || s + l > (1usize << self.d) {
                return Err(format!("bad tree ({s},{l}) in dimension {}", self.d));
            }
            end = s + l;
        }
        Ok(())
    }
    /// (tree index, leaf index inside the tree) of a position.
    pub fn locate(&self, pos: usize) -> (usize, usize) {
        let mut p = pos;
        for (t, &(_, l)) in self.trees.iter().enumerate() {
            if p < l {
                return (t, p);
            }
            p -= l;
        }
        panic!("position {pos} out of range (n = {})", self.n());
    }
    pub fn ambient(&self, pos: usize) -> usize {
        let (t, i) = self.locate(pos);
        self.trees[t].0 + i
    }
    /// First position of each tree.
    pub fn tree_offsets(&self) -> Vec<usize> {
        let mut o = 0;
        self.trees.iter().map(|t| { let r = o; o += t.1; r }).collect()
    }
    pub fn point(&self, pos: usize) -> F {
        let a = self.ambient(pos);
        let mut p = if self.affine { beta(self.d) } else { F::ZERO };
        for j in 0..self.d {
            if (a >> j) & 1 == 1 {
                p += beta(j);
            }
        }
        p
    }
}

/// Column-wise encoding: `cols[c]` is the K-coefficient message of column c. Returns the row-major `n x m` oracle.
pub fn encode_columns(ctx: &BasisCtx, dom: &Domain, cols: &[Vec<F>]) -> Vec<F> {
    let k = cols[0].len();
    let m = cols.len();
    let n = dom.n();
    let mut out = vec![F::ZERO; n * m];
    for pos in 0..n {
        let b = ctx.bas(k, dom.point(pos));
        for c in 0..m {
            out[pos * m + c] = dot(&cols[c], &b);
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use flock_core::ntt::AdditiveNttF128;

    fn rnd(s: &mut u64) -> F {
        let mut n = || { *s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407); *s };
        F { lo: n(), hi: n() }
    }

    /// Our novel basis on the linear domain equals the vendored additive NTT (the code the real commitment uses).
    #[test]
    fn basis_matches_vendored_ntt() {
        for d in [3usize, 5, 7] {
            let ctx = BasisCtx::new(d + 1);
            let dom = Domain::single(d, false);
            let mut s = 99u64;
            let coeffs: Vec<F> = (0..1usize << d).map(|_| rnd(&mut s)).collect();
            let mut v = coeffs.clone();
            AdditiveNttF128::standard(d).forward_transform(&mut v);
            for x in 0..1usize << d {
                let b = ctx.bas(1 << d, dom.point(x));
                assert_eq!(dot(&coeffs, &b), v[x], "d={d} x={x}");
            }
        }
    }

    #[test]
    fn eval_equals_dot_with_bas() {
        let ctx = BasisCtx::new(9);
        let mut s = 4u64;
        for len in [1usize, 2, 3, 5, 64, 100, 371, 512] {
            let c: Vec<F> = (0..len).map(|_| rnd(&mut s)).collect();
            let y = rnd(&mut s);
            assert_eq!(ctx.eval(&c, y), dot(&c, &ctx.bas(len, y)), "len {len}");
        }
    }

    #[test]
    fn bas_prefix_is_consistent() {
        let ctx = BasisCtx::new(8);
        let y = F { lo: 0x1234_5678_9abc, hi: 77 };
        let full = ctx.bas(256, y);
        for k in [1usize, 2, 3, 17, 100, 255, 256] {
            assert_eq!(ctx.bas(k, y), full[..k].to_vec());
        }
    }

    #[test]
    fn domain_forest_positions() {
        let d = Domain { d: 5, trees: vec![(8, 8), (16, 16)], affine: true };
        d.validate().unwrap();
        assert_eq!(d.n(), 24);
        assert_eq!(d.locate(7), (0, 7));
        assert_eq!(d.locate(8), (1, 0));
        assert_eq!(d.ambient(8), 16);
        assert_eq!(d.ambient(23), 31);
    }
}
