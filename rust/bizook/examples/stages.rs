//! Stage timings of the full-size commitment and opening kernels (diagnostic).
use bizook3::code::{accumulate_basis, accumulate_points, encode, point};
use bizook3::field::{dot, F128};
use bizook3::merkle::{hash_rows, Tree};
use bizook3::sha::{sha256, Rng};
use std::time::Instant;
fn main() {
    let (l0, p0, d0, t0) = (10240usize, 150usize, 16usize, 141usize);
    let m0 = l0 + p0;
    let rows = 1usize << d0;
    let time = |name: &str, f: &mut dyn FnMut()| {
        let mut best = f64::MAX;
        for _ in 0..7 {
            let s = Instant::now();
            f();
            best = best.min(s.elapsed().as_secs_f64() * 1e3);
        }
        println!("{name:<44} {best:8.3} ms (best of 7)");
    };
    let mut rng = Rng::from_seed([1; 32]);
    time("randomness: 8*(m0+p0)+19 field elements", &mut || {
        std::hint::black_box(rng.fields(8 * (m0 + p0) + 19));
    });
    let coeffs = rng.fields(16 * m0);
    let mut code = vec![F128::ZERO; 16 * rows];
    time("allocate + zero 16 x 2^16 matrix", &mut || {
        std::hint::black_box(vec![F128::ONE; 16 * rows]);
    });
    time("encode 16 columns (10,390 -> 65,536)", &mut || {
        for (c, out) in code.chunks_exact_mut(rows).enumerate() {
            encode(&[&coeffs[c * m0..(c + 1) * m0]], d0, out);
        }
    });
    let mut leaves = Vec::new();
    time("hash 65,536 rows of 16 values", &mut || {
        leaves = hash_rows(0, d0, 16, &code)
    });
    time("Merkle tree above the leaves", &mut || {
        std::hint::black_box(Tree::build(leaves.clone()));
    });
    let form = rng.fields(80724);
    time("hash the public form (1.29 MB)", &mut || {
        std::hint::black_box(sha256(&[bizook3::field::as_bytes(&form)]));
    });
    let mut kernel = vec![F128::ZERO; m0];
    let mut scratch = Vec::new();
    time("basis values point by point, 141 x 10,390", &mut || {
        for q in 0..t0 {
            accumulate_basis(
                &mut kernel,
                point(q * 331),
                F128(q as u128 + 5),
                &mut scratch,
            );
        }
    });
    let points: Vec<_> = (0..t0).map(|q| (q * 331, F128(q as u128 + 5))).collect();
    time("same sum by the transposed transform", &mut || {
        accumulate_points(&mut kernel, d0, &points);
    });
    let v = rng.fields(8 * m0);
    time("dot product, 83,120 terms", &mut || {
        std::hint::black_box(dot(&v, &coeffs[..8 * m0]));
    });
    let (l1, d1) = (650usize, 13usize);
    let mut code1 = vec![F128::ZERO; 16 << d1];
    time("stage-1 encode 16 columns (650 -> 8,192)", &mut || {
        for (c, out) in code1.chunks_exact_mut(1 << d1).enumerate() {
            encode(&[&coeffs[c * l1..(c + 1) * l1]], d1, out);
        }
    });
    time("stage-1 rows + tree", &mut || {
        std::hint::black_box(Tree::build(hash_rows(1, d1, 16, &code1)));
    });
}
