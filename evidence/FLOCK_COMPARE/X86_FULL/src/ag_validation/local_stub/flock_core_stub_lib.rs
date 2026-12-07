//! Local stub of flock_core: only F128 (GHASH basis, x^128+x^7+x^2+x+1) and zook_add_scaled, for a local check.
pub mod field {
    #[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
    pub struct F128 { pub lo: u64, pub hi: u64 }
    impl F128 {
        pub const ZERO: F128 = F128 { lo: 0, hi: 0 };
        pub const ONE: F128 = F128 { lo: 1, hi: 0 };
        pub fn is_zero(self) -> bool { self.lo == 0 && self.hi == 0 }
        pub fn square(self) -> F128 { self * self }
        pub fn inv(self) -> F128 { // a^(2^128 - 2)
            let mut r = F128::ONE; let mut b = self;
            for i in 0..128 { if i > 0 { r = r * b; } b = b * b; }
            r
        }
    }
    fn u(a: F128) -> u128 { ((a.hi as u128) << 64) | a.lo as u128 }
    impl std::ops::Add for F128 { type Output = F128; fn add(self, o: F128) -> F128 { F128 { lo: self.lo ^ o.lo, hi: self.hi ^ o.hi } } }
    impl std::ops::AddAssign for F128 { fn add_assign(&mut self, o: F128) { *self = *self + o; } }
    impl std::ops::Mul for F128 { type Output = F128; fn mul(self, o: F128) -> F128 {
        let (a, b) = (u(self), u(o));
        let (mut lo, mut hi) = (0u128, 0u128);
        for i in 0..128 { if (b >> i) & 1 == 1 { lo ^= a << i; if i > 0 { hi ^= a >> (128 - i); } } }
        // reduce hi * x^128 = hi * (x^7 + x^2 + x + 1)
        for _ in 0..2 {
            let h = hi; hi = 0;
            for s in [0u32, 1, 2, 7] { lo ^= h << s; if s > 0 { hi ^= h >> (128 - s); } }
        }
        F128 { lo: lo as u64, hi: (lo >> 64) as u64 }
    } }
    impl std::ops::MulAssign for F128 { fn mul_assign(&mut self, o: F128) { *self = *self * o; } }
}
pub mod ntt {
    use crate::field::F128;
    pub struct AdditiveNttF128;
    impl AdditiveNttF128 { pub fn zook_add_scaled(dst: &mut [F128], addend: &[F128], scale: F128) { for (d, a) in dst.iter_mut().zip(addend) { *d = *d + *a * scale; } } }
}
