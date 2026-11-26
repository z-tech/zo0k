//! Unit-cost micro-benchmark with the Apple tree's NEON constant-multiplier kernel: a[i] = a[i]*s + b[i] over 2^25 cells.
use flock_core::field::F128;
use flock_core::field::gf2_128::aarch64::ghash_mul_const_vec2_neon;
use std::time::Instant;
fn med(mut v: Vec<f64>) -> f64 { v.sort_by(f64::total_cmp); v[v.len() / 2] }
fn main() {
    let n = 1usize << 25;
    let mut s = 1u64;
    let mut mk = |n: usize| -> Vec<F128> { (0..n).map(|_| { s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407); let lo = s; s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407); F128 { lo, hi: s } }).collect() };
    let mut a = mk(n); let b = mk(n);
    let c = F128 { lo: 0x1234567, hi: 0x89abcdef };
    let mut t_plain = vec![]; let mut t_neon = vec![];
    for rep in 0..8 {
        let t = Instant::now();
        for i in 0..n { a[i] = a[i] * c + b[i]; }
        std::hint::black_box(&a); if rep > 0 { t_plain.push(t.elapsed().as_secs_f64()); }
        let t = Instant::now();
        for i in (0..n).step_by(2) {
            let r = unsafe { ghash_mul_const_vec2_neon(c, [a[i], a[i + 1]]) };
            a[i] = r[0] + b[i]; a[i + 1] = r[1] + b[i + 1];
        }
        std::hint::black_box(&a); if rep > 0 { t_neon.push(t.elapsed().as_secs_f64()); }
    }
    println!("MULADD 2^25 cells: operator* {:.3} ns/cell | ghash_mul_const_vec2_neon {:.3} ns/cell (medians of 7)", med(t_plain) * 1e9 / n as f64, med(t_neon) * 1e9 / n as f64);
}
