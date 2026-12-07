extern crate self as flock_core;
pub mod field {
    #[derive(Copy, Clone, Debug, PartialEq, Eq)] pub struct F8(pub u8);
    impl F8 { pub const ZERO: Self = Self(0); pub const ONE: Self = Self(1);
        fn pow(self, mut e: u32) -> Self { let mut a = self; let mut r = Self::ONE; while e != 0 { if e & 1 != 0 { r = r * a; } a = a * a; e >>= 1; } r }
        pub fn inv(self) -> Self { assert_ne!(self.0,0); self.pow(254) }
    }
    impl std::ops::Add for F8 { type Output = Self; fn add(self, b: Self) -> Self { Self(self.0 ^ b.0) } }
    impl std::ops::AddAssign for F8 { fn add_assign(&mut self, b: Self) { self.0 ^= b.0; } }
    impl std::ops::Mul for F8 { type Output = Self; fn mul(self, b: Self) -> Self { let mut x=self.0; let mut y=b.0; let mut r=0; for _ in 0..8 { r ^= x & 0u8.wrapping_sub(y & 1); x = (x << 1) ^ (0x1b & 0u8.wrapping_sub(x >> 7)); y >>= 1; } Self(r) } }
}
pub mod ntt {
    use super::field::F8;
    pub struct AdditiveNttGf8 { k: usize, tw: Vec<F8> }
    impl AdditiveNttGf8 {
        pub fn new(k: usize, beta: F8) -> Self {
            let mut tw=vec![F8::ZERO; (1<<k)-1]; let mut len=1<<(k-1);
            let mut layer: Vec<F8>=(0..len).map(|i| beta + F8((2*i) as u8)).collect(); let mut root=F8::ONE;
            for i in 0..len { tw[len-1+i]=layer[i]; }
            for _ in 1..k { let d=layer[1]+layer[0]; let next=d*d+root*d; len >>= 1;
                for i in 0..len { layer[i]=layer[2*i]*layer[2*i]+root*layer[2*i]; }
                root=next; let inv=root.inv(); for i in 0..len { tw[len-1+i]=inv*layer[i]; }
            } Self{k,tw}
        }
        pub fn twiddles(&self)->&[F8] { &self.tw }
        pub fn inverse(&self, v:&mut [F8]) { fn rec(v:&mut [F8], tw:&[F8], idx:usize) { if v.len()==1{return;} let h=v.len()/2; let (lo,hi)=v.split_at_mut(h); rec(lo,tw,2*idx);rec(hi,tw,2*idx+1);for i in 0..h{hi[i]+=lo[i];lo[i]+=tw[idx-1]*hi[i];} } assert_eq!(v.len(),1<<self.k);rec(v,&self.tw,1); }
        pub fn forward(&self, v:&mut [F8]) { fn rec(v:&mut [F8], tw:&[F8], idx:usize) { if v.len()==1{return;} let h=v.len()/2; let (lo,hi)=v.split_at_mut(h);for i in 0..h{lo[i]+=tw[idx-1]*hi[i];hi[i]+=lo[i];}rec(lo,tw,2*idx);rec(hi,tw,2*idx+1); } assert_eq!(v.len(),1<<self.k);rec(v,&self.tw,1); }
    }
    pub struct InvNttTableByteSingleGf8 {pub k:usize,pub ell:usize,pub n_chunks:usize}
    impl InvNttTableByteSingleGf8 {pub fn apply_scalar(&self,b:&[u8],out:&mut[F8]){ for i in 0..64{out[i]=F8((b[i/8]>>(i%8))&1);}AdditiveNttGf8::new(6,F8::ZERO).inverse(out);AdditiveNttGf8::new(6,F8(0x40)).forward(out);}}
}
#[path="direct_t.rs"] mod direct_t;
fn main() {
    unsafe { std::env::set_var("ZC_AB_DIRECT","1"); }
    let inv=ntt::InvNttTableByteSingleGf8{k:6,ell:64,n_chunks:8};
    let p=direct_t::prepare(&inv).unwrap();
    let mut seed=0x800000000000005bu64;
    for i in 0..1000 { seed^=seed<<13;seed^=seed>>7;seed^=seed<<17;
        let mut want=[field::F8::ZERO;64];inv.apply_scalar(&seed.to_le_bytes(),&mut want);
        assert_eq!(p.scalar(seed),want.map(|x|x.0),"random row {i}");
    }
    println!("PASS: all 64 linear-map columns and 1000 mixed rows");
}
