//! Experimental nonlinear bridge using the independent native hiding PCS.
//!
//! For each product `a * b = c`, commit fresh `r` and `s = r * b` before
//! sampling `t`, then send `z = r + t * a`. The verifier checks the two
//! linear equations `r + t * a = z` and `s + t * c + z * b = 0`.
//! Squarings use characteristic two: `(r + t * sum(mu_i * a_i))^2` equals
//! `r^2 + t^2 * sum(mu_i^2 * b_i)` when every `a_i^2 = b_i`.
//! Fresh aggregation challenges, sampled after the responses, reduce these
//! equations and the caller's linear claim to one native hiding opening.
//!
//! This component alone is not a complete zero-knowledge Flock circuit proof.
//! It inherits the experimental security limitations documented in HIDING.md.
use super::hiding;
use crate::{
    challenger::{Challenger, FsChallenger},
    field::F128 as F,
    hash::HashKind,
};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::io::Read;

#[derive(Clone, Copy, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub struct Product {
    pub a: usize,
    pub b: usize,
    pub c: usize,
}

#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub struct Proof {
    pub responses: Vec<F>,
    pub opening: hiding::Proof,
}

/// Contains secret auxiliary witnesses. Opening consumes the state.
pub struct Committed {
    inner: hiding::Committed,
    w: Vec<F>,
    n: usize,
    products: Vec<Product>,
    squares: Vec<(usize, usize)>,
}

/// Reject unsupported sizes before entropy, allocations, or index arithmetic.
fn payload_len(n: usize, products: usize, squares: usize) -> Result<usize, String> {
    let len = products
        .checked_mul(2)
        .and_then(|aux| aux.checked_add(2))
        .and_then(|aux| n.checked_add(aux))
        .ok_or("relation payload length overflow")?;
    if n == 0 || len > hiding::MAX_PAYLOAD || squares > hiding::MAX_PAYLOAD {
        return Err("relation payload length out of bounds".into());
    }
    Ok(len)
}

fn validate(n: usize, p: &[Product], s: &[(usize, usize)]) -> Result<usize, String> {
    let len = payload_len(n, p.len(), s.len())?;
    if p.iter().any(|v| v.a >= n || v.b >= n || v.c >= n)
        || s.iter().any(|&(a, b)| a >= n || b >= n)
    {
        return Err("relation indices out of bounds".into());
    }
    Ok(len)
}

fn random(n: usize) -> Result<Vec<F>, String> {
    let byte_len = n
        .checked_mul(16)
        .ok_or("relation entropy length overflow")?;
    let mut bytes = vec![0; byte_len];
    std::fs::File::open("/dev/urandom")
        .and_then(|mut f| f.read_exact(&mut bytes))
        .map_err(|e| format!("relation entropy: {e}"))?;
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

/// Commit values and auxiliary masks for a fixed list of nonlinear relations.
/// At most the native hiding PCS's payload capacity and that many squarings
/// are supported. An invalid relation or out-of-bounds index returns an error.
pub fn commit(
    w: &[F],
    products: &[Product],
    squares: &[(usize, usize)],
) -> Result<Committed, String> {
    validate(w.len(), products, squares)?;
    if products.iter().any(|p| w[p.a] * w[p.b] != w[p.c])
        || squares.iter().any(|&(a, b)| w[a] * w[a] != w[b])
    {
        return Err("false relation".into());
    }
    commit_inner(w, products, squares)
}

fn commit_inner(
    w: &[F],
    products: &[Product],
    squares: &[(usize, usize)],
) -> Result<Committed, String> {
    let len = validate(w.len(), products, squares)?;
    let mut extended = Vec::with_capacity(len);
    extended.extend_from_slice(w);
    let coins = random(products.len() + 1)?;
    for (p, r) in products.iter().zip(&coins) {
        extended.extend([*r, *r * w[p.b]]);
    }
    let r = coins[products.len()];
    extended.extend([r, r * r]);
    let inner = hiding::commit(&extended)?;
    Ok(Committed {
        inner,
        w: extended,
        n: w.len(),
        products: products.to_vec(),
        squares: squares.to_vec(),
    })
}

fn bytes(f: F) -> [u8; 16] {
    let mut b = [0; 16];
    b[..8].copy_from_slice(&f.lo.to_le_bytes());
    b[8..].copy_from_slice(&f.hi.to_le_bytes());
    b
}

fn transcript(
    c: &hiding::Commitment,
    n: usize,
    p: &[Product],
    s: &[(usize, usize)],
    a: &[F],
    b: F,
    ctx: &[u8],
) -> FsChallenger {
    let mut tr = FsChallenger::with_hash(b"flock-zk-relations-v1", HashKind::Blake3);
    tr.observe_bytes(&c.root);
    tr.observe_bytes(&(c.payload_len as u64).to_le_bytes());
    tr.observe_bytes(&(n as u64).to_le_bytes());
    tr.observe_bytes(&(p.len() as u64).to_le_bytes());
    for p in p {
        for i in [p.a, p.b, p.c] {
            tr.observe_bytes(&(i as u64).to_le_bytes());
        }
    }
    tr.observe_bytes(&(s.len() as u64).to_le_bytes());
    for &(x, y) in s {
        tr.observe_bytes(&(x as u64).to_le_bytes());
        tr.observe_bytes(&(y as u64).to_le_bytes());
    }
    let mut h = Sha256::new();
    for &f in a {
        h.update(bytes(f));
    }
    tr.observe_bytes(&h.finalize());
    tr.observe_f128(b);
    tr.observe_bytes(&Sha256::digest(ctx));
    tr
}

#[allow(clippy::too_many_arguments)]
fn form(
    n: usize,
    products: &[Product],
    squares: &[(usize, usize)],
    a: &[F],
    b: F,
    t: F,
    mu: &[F],
    z: &[F],
    tr: &mut FsChallenger,
) -> (Vec<F>, F) {
    // All callers validate this shape and response lengths first.
    let mut out = vec![F::ZERO; n + 2 * products.len() + 2];
    let eta = tr.sample_f128();
    for (i, &v) in a.iter().enumerate() {
        out[i] = eta * v;
    }
    let mut target = eta * b;
    for (i, p) in products.iter().enumerate() {
        let e = tr.sample_f128();
        let f = tr.sample_f128();
        out[n + 2 * i] += e;
        out[p.a] += e * t;
        target += e * z[i];
        out[n + 2 * i + 1] += f;
        out[p.c] += f * t;
        out[p.b] += f * z[i];
    }
    let idx = n + 2 * products.len();
    let e = tr.sample_f128();
    let f = tr.sample_f128();
    out[idx] += e;
    out[idx + 1] += f;
    let zs = z[products.len()];
    target += e * zs + f * zs * zs;
    for (&(x, y), &m) in squares.iter().zip(mu) {
        out[x] += e * t * m;
        out[y] += f * t * t * m * m;
    }
    (out, target)
}

impl Committed {
    pub fn commitment(&self) -> hiding::Commitment {
        self.inner.commitment()
    }

    /// Prove the committed nonlinear relations and `<a, w> = b` together.
    /// The caller's context binds this proof to the surrounding protocol.
    pub fn open(self, a: &[F], b: F, ctx: &[u8]) -> Result<Proof, String> {
        if a.len() != self.n {
            return Err("relation form length".into());
        }
        let c = self.commitment();
        let mut tr = transcript(&c, self.n, &self.products, &self.squares, a, b, ctx);
        let t = tr.sample_f128();
        let mu = tr.sample_f128_vec(self.squares.len());
        let mut z: Vec<_> = self
            .products
            .iter()
            .enumerate()
            .map(|(i, p)| self.w[self.n + 2 * i] + t * self.w[p.a])
            .collect();
        let q = self
            .squares
            .iter()
            .zip(&mu)
            .fold(F::ZERO, |v, (&(i, _), &m)| v + m * self.w[i]);
        z.push(self.w[self.n + 2 * self.products.len()] + t * q);
        tr.observe_f128_slice(&z);
        let (form, target) = form(
            self.n,
            &self.products,
            &self.squares,
            a,
            b,
            t,
            &mu,
            &z,
            &mut tr,
        );
        let challenge = tr.sample_f128();
        let opening = self.inner.open(&form, target, &bytes(challenge))?;
        Ok(Proof {
            responses: z,
            opening,
        })
    }
}

#[allow(clippy::too_many_arguments)]
pub fn verify(
    c: &hiding::Commitment,
    n: usize,
    products: &[Product],
    squares: &[(usize, usize)],
    a: &[F],
    b: F,
    ctx: &[u8],
    proof: &Proof,
) -> bool {
    let Ok(len) = validate(n, products, squares) else {
        return false;
    };
    if a.len() != n || c.payload_len != len || proof.responses.len() != products.len() + 1 {
        return false;
    }
    let mut tr = transcript(c, n, products, squares, a, b, ctx);
    let t = tr.sample_f128();
    let mu = tr.sample_f128_vec(squares.len());
    tr.observe_f128_slice(&proof.responses);
    let (form, target) = form(
        n,
        products,
        squares,
        a,
        b,
        t,
        &mu,
        &proof.responses,
        &mut tr,
    );
    let challenge = tr.sample_f128();
    hiding::verify(c, &form, target, &bytes(challenge), &proof.opening)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn layout_rejects_overflow_and_excessive_shapes() {
        assert!(payload_len(usize::MAX, 0, 0).is_err());
        assert!(payload_len(1, usize::MAX, 0).is_err());
        assert!(payload_len(1, usize::MAX / 2, 0).is_err());
        assert!(payload_len(0, 0, 0).is_err());
        assert!(payload_len(hiding::MAX_PAYLOAD, 0, 0).is_err());
        assert!(payload_len(1, 0, hiding::MAX_PAYLOAD + 1).is_err());
        assert_eq!(
            payload_len(hiding::MAX_PAYLOAD - 2, 0, 0),
            Ok(hiding::MAX_PAYLOAD)
        );
    }

    #[test]
    fn false_relations_fail_the_opening_even_without_honest_prechecks() {
        let zero_form = [F::ZERO; 3];
        let products = [Product { a: 0, b: 1, c: 2 }];
        let bad_product = [F::ONE, F::ONE, F::ZERO];
        let state = commit_inner(&bad_product, &products, &[]).unwrap();
        assert!(state.open(&zero_form, F::ZERO, b"bad-product").is_err());
        let bad_square = [F::ONE, F::ZERO, F::ZERO];
        let state = commit_inner(&bad_square, &[], &[(0, 1)]).unwrap();
        assert!(state.open(&zero_form, F::ZERO, b"bad-square").is_err());
    }
}
