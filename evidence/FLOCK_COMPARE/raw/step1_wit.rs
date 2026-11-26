// SCRATCH, STEP 1 (c): witness generation cost.  (1) Flock's own standalone generator on this host;
// (2) a straight scalar generator for the tight 11,249-slot block (z, a, b rows) ; (3) cross-check of its carry bits vs Flock's witness.
use flock_prover::r1cs_hashes::blake3::{generate_witness_with_ab_packed_and_lincheck, Blake3Setup, Compression, BLAKE3_IV, MSG_PERMUTATION};
use std::hint::black_box;
use std::time::Instant;
unsafe extern "C" { fn clock_gettime(clk: i32, ts: *mut [i64;2]) -> i32; }
fn cpu_s() -> f64 { let mut t=[0i64;2]; unsafe{clock_gettime(12,&mut t);} t[0] as f64 + t[1] as f64*1e-9 }
fn med(mut v: Vec<f64>) -> f64 { v.sort_by(f64::total_cmp); v[v.len()/2] }
struct Rng(u64);
impl Rng { fn n(&mut self) -> u32 { self.0 = self.0.wrapping_add(0x9E3779B97F4A7C15); let mut z=self.0; z=(z^(z>>30)).wrapping_mul(0xBF58476D1CE4E5B9); z=(z^(z>>27)).wrapping_mul(0x94D049BB133111EB); (z^(z>>31)) as u32 } }
fn blocks(seed: u64, n: usize) -> Vec<Compression> { let mut r=Rng(seed); (0..n).map(|_| { let cv: [u32;8]=std::array::from_fn(|_| r.n()); let m: [u32;16]=std::array::from_fn(|_| r.n()); (cv,m,r.n() as u64,64u32,11u32) }).collect() }

// 3 bit writers (z, a, b), 64-bit words, LSB-first
struct BW<'a> { out: &'a mut [u64], pos: usize }
impl<'a> BW<'a> {
    #[inline(always)] fn push(&mut self, v: u64, n: u32) { // n <= 32
        let w = self.pos >> 6; let s = (self.pos & 63) as u32; let v = v & ((1u64 << n) - 1);
        self.out[w] |= v << s;
        if s + n > 64 { self.out[w + 1] |= v >> (64 - s); }
        self.pos += n as usize;
    }
}
#[inline(always)] fn add(w: &mut [BW;3], x: u32, y: u32) -> u32 {
    let s = x.wrapping_add(y); let cin = x ^ y ^ s; let a = x ^ cin; let b = y ^ cin; let aux = a & b & 0x7fff_ffff;
    w[0].push(aux as u64, 31); w[1].push(a as u64, 31); w[2].push(b as u64, 31); s
}
fn compress_tight(blk: &Compression, zr: &mut [u64], ar: &mut [u64], br: &mut [u64]) -> [u32;16] {
    let (cv, m, ctr, blen, flags) = *blk;
    let mut w = [BW{out: zr, pos: 0}, BW{out: ar, pos: 0}, BW{out: br, pos: 0}];
    // const row: z=1, a=1, b=1 ; input rows: z=bit, a=bit, b=1
    w[0].push(1,1); w[1].push(1,1); w[2].push(1,1);
    for i in 0..8 { w[0].push(cv[i] as u64,32); w[1].push(cv[i] as u64,32); w[2].push(0xffff_ffff,32); }
    for i in 0..16 { w[0].push(m[i] as u64,32); w[1].push(m[i] as u64,32); w[2].push(0xffff_ffff,32); }
    for v in [ctr as u32, (ctr >> 32) as u32] { w[0].push(v as u64,32); w[1].push(v as u64,32); w[2].push(0xffff_ffff,32); }
    let mut s = [cv[0],cv[1],cv[2],cv[3],cv[4],cv[5],cv[6],cv[7],BLAKE3_IV[0],BLAKE3_IV[1],BLAKE3_IV[2],BLAKE3_IV[3],ctr as u32,(ctr>>32) as u32,blen,flags];
    let mut msg = m;
    for round in 0..7 {
        for g in 0..8 {
            let (ia,ib,ic,id) = if g<4 {(g,g+4,g+8,g+12)} else {(g-4,(g-4+1)%4+4,(g-4+2)%4+8,(g-4+3)%4+12)};
            let (mx,my) = (msg[2*g], msg[2*g+1]);
            let (mut a, mut b, mut c, mut d) = (s[ia], s[ib], s[ic], s[id]);
            let t0 = add(&mut w, a, b); let a1 = add(&mut w, t0, mx);
            let d1 = (d ^ a1).rotate_right(16);
            let c1 = add(&mut w, c, d1); let b1 = (b ^ c1).rotate_right(12);
            let t1 = add(&mut w, a1, b1); let a2 = add(&mut w, t1, my);
            let d2 = (d1 ^ a2).rotate_right(8);
            let c2 = add(&mut w, c1, d2); let b2 = (b1 ^ c2).rotate_right(7);
            a = a2; b = b2; c = c2; d = d2;
            s[ia]=a; s[ib]=b; s[ic]=c; s[id]=d;
        }
        if round < 6 { let mut p=[0u32;16]; for i in 0..16 { p[i]=msg[MSG_PERMUTATION[i]]; } msg=p; }
    }
    for i in 0..8 { s[i] ^= s[i+8]; s[i+8] ^= cv[i]; }
    s
}
fn main() {
    let _ = flock_prover::init_perf_thread_pool();
    let reps: usize = std::env::args().nth(1).map(|x| x.parse().unwrap()).unwrap_or(5);
    // --- cross-check: my carry bits vs Flock's generate_witness on 8 blocks
    let bl = blocks(7, 8); let setup = Blake3Setup::new(8);
    let fw = setup.generate_witness(&bl);
    let mut ok = true; let mut checked = 0usize;
    for (bi, blk) in bl.iter().enumerate() {
        let mut z = vec![0u64; 176]; let mut a = vec![0u64; 176]; let mut b = vec![0u64; 176];
        let _out = compress_tight(blk, &mut z, &mut a, &mut b);
        let bit = |v: &Vec<u64>, i: usize| (v[i>>6] >> (i&63)) & 1 == 1;
        // my layout: 0 const, 1..257 cv, 257..769 m, 769..833 counter, then 56 G x 186 carries.
        // Flock layout in force (blake3.rs consts): cv 0.., out_lo 256.., const 512, m 513.., t_lo 1025, t_hi 1057, GS_BASE 1153 + 250 g (+31 add + b)
        let fl = |i: usize| fw[bi*16384 + i];
        if bit(&z,0) != fl(512) { ok = false; } checked += 1;
        for i in 0..256 { if bit(&z,1+i) != fl(i) { ok = false; } checked += 1; }
        for i in 0..512 { if bit(&z,257+i) != fl(513+i) { ok = false; } checked += 1; }
        for i in 0..64 { if bit(&z,769+i) != fl(1025+i) { ok = false; } checked += 1; }
        for g in 0..56 { for j in 0..186 {
            let mine = bit(&z, 833 + g*186 + j); let f = fl(1153 + g*250 + j);
            if mine != f { ok = false; } checked += 1; } }
        // a,b rows for carries must satisfy a&b == z on the carry slots
        for i in 833..(833+56*186) { if (bit(&a,i) & bit(&b,i)) != bit(&z,i) { ok = false; } }
    }
    println!("CROSSCHECK vs Flock witness (8 blocks, {checked} bits incl. inputs + 10,416 carries/block): {}", if ok { "MATCH" } else { "MISMATCH" });
    // --- timing
    let n_log = 18; let n = 1usize << n_log; let bs = blocks(0xC0FFEE, n);
    let timeit = |f: &mut dyn FnMut()| -> (f64, f64) { f(); let mut w=vec![]; let mut c=vec![]; for _ in 0..reps { let c0=cpu_s(); let t=Instant::now(); f(); w.push(t.elapsed().as_secs_f64()); c.push(cpu_s()-c0);} (med(w),med(c)) };
    let (w1, c1) = timeit(&mut || { let r = generate_witness_with_ab_packed_and_lincheck(&bs, n_log); black_box(&r); });
    println!("FLOCK standalone generator (z,a,b packed 2^25 cells each + lincheck stripe), 2^18 blocks: median wall {w1:.4} s cpu {c1:.4} s");
    let mut zb = vec![0u64; n * 176]; let mut ab = vec![0u64; n * 176]; let mut bb = vec![0u64; n * 176];
    let (w2, c2) = timeit(&mut || {
        for v in [&mut zb, &mut ab, &mut bb] { for x in v.iter_mut() { *x = 0; } }
        for (i, blk) in bs.iter().enumerate() {
            let o = i * 176;
            let out = compress_tight(blk, &mut zb[o..o+176], &mut ab[o..o+176], &mut bb[o..o+176]);
            black_box(out[0]);
        }
        black_box((&zb, &ab, &bb));
    });
    println!("TIGHT scalar generator (11,249 slots -> 88 cells/block; z,a,b rows), 2^18 blocks: median wall {w2:.4} s cpu {c2:.4} s  (includes zeroing the 3 output buffers)");
    let bytes_flock = 3.0 * (1u64<<25) as f64 * 16.0; let bytes_tight = 3.0 * (n * 176 * 8) as f64;
    println!("OUTPUT BYTES z,a,b: Flock {:.0} MiB ; tight {:.0} MiB ; ratio {:.3}", bytes_flock/1048576.0, bytes_tight/1048576.0, bytes_tight/bytes_flock);
}
