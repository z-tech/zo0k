//! Stage-only KS5/6/7 screen. NOT a prover, NOT a whole-pipeline speed claim.
//! Copy into flock-prover/examples and compile with target-cpu=native on x86.
//! Args: input-byte-log2 (default26), measured repetitions(default7).
//! The weighted projection is exactly sum_{k=0}^7 alpha^k M(A_k)M(B_k).
//! It uses two collapsed table images and comparable register kernels at all
//! three sizes. The optional `fold` mode times the existing GENERIC packed
//! fold, which writes full F128 tables and is not the current nomat ZC path.
use flock_core::field::{F8, F128};
use flock_core::ntt::{AdditiveNttGf8, InvNttTableByteSingleGf8};
use flock_core::zerocheck::{PaddingSpec, univariate_skip_optimized as uso};
use rayon::prelude::*;
use std::{hint::black_box, time::Instant};

struct Tables { ell: usize, data: Vec<u8>, inv: InvNttTableByteSingleGf8 }
impl Tables {
    fn new(ks: usize) -> Self {
        let ell = 1usize << ks;
        let s = AdditiveNttGf8::new(ks, F8::ZERO);
        let l = AdditiveNttGf8::new(ks, F8(ell as u8));
        let inv = InvNttTableByteSingleGf8::new(&s, &l);
        let mut basis = vec![vec![F8::ZERO; ell]; 8];
        for j in 0..8 { basis[j][j] = F8::ONE; s.inverse(&mut basis[j]); l.forward(&mut basis[j]); }
        let mut data = vec![0u8; 2 * 256 * ell];
        for byte in 0..256 { for i in 0..ell {
            let mut v = 0;
            for j in 0..8 { if byte & (1 << j) != 0 { v ^= basis[j][i].0; } }
            data[byte * ell + i] = v;
            data[256 * ell + byte * ell + (i ^ 8)] = v;
        } }
        Self { ell, data, inv }
    }
}

#[cfg(target_arch="x86_64")]
mod native {
    use core::arch::x86_64::*;
    // Callers supply valid table rows and ELL/8 readable input bytes.
    #[inline(always)]
    unsafe fn apply32(t: *const u8, p: *const u8) -> __m256i { unsafe {
        let row = |image: usize, b: usize| _mm256_loadu_si256(t.add(image * 256 * 32 + (*p.add(b) as usize) * 32).cast());
        let u0 = _mm256_xor_si256(row(0,0), row(1,1));
        let u1 = _mm256_xor_si256(row(0,2), row(1,3));
        _mm256_xor_si256(u0, _mm256_permute4x64_epi64::<0x4e>(u1))
    } }
    #[inline(always)]
    unsafe fn apply64part<const E: usize>(t: *const u8, p: *const u8, chunk: usize) -> __m512i { unsafe {
        let row = |image: usize, b: usize| _mm512_loadu_si512(t.add(image * 256 * E + (*p.add(b) as usize) * E + chunk * 64).cast());
        let u0 = _mm512_xor_si512(row(0,0), row(1,1));
        let u1 = _mm512_xor_si512(row(0,2), row(1,3));
        let u2 = _mm512_xor_si512(row(0,4), row(1,5));
        let u3 = _mm512_xor_si512(row(0,6), row(1,7));
        let even = _mm512_xor_si512(u0, _mm512_shuffle_i64x2::<0x4e>(u2,u2));
        let odd = _mm512_xor_si512(u1, _mm512_shuffle_i64x2::<0x4e>(u3,u3));
        _mm512_xor_si512(even, _mm512_shuffle_i64x2::<0xb1>(odd,odd))
    } }
    #[inline(always)]
    unsafe fn apply64<const E: usize>(t: *const u8, p: *const u8, chunk: usize) -> __m512i { unsafe {
        let first = apply64part::<E>(t,p,chunk);
        if E == 64 { first } else { _mm512_xor_si512(first,apply64part::<E>(t,p.add(8),chunk ^ 1)) }
    } }
    #[inline(always)]
    pub unsafe fn window<const E: usize>(t: *const u8, a: *const u8, b: *const u8, out: *mut u8) { unsafe {
        if E == 32 {
            let mut acc = _mm256_setzero_si256();
            for k in (0..8).rev() {
                let p = _mm256_gf2p8mul_epi8(apply32(t,a.add(k*4)),apply32(t,b.add(k*4)));
                if k == 7 { acc = p; }
                else { acc = _mm256_xor_si256(_mm256_gf2p8mul_epi8(acc,_mm256_set1_epi8(2)),p); }
            }
            _mm256_storeu_si256(out.cast(),acc);
        } else {
            for chunk in 0..E/64 {
                let mut acc = _mm512_setzero_si512();
                for k in (0..8).rev() {
                    let p = _mm512_gf2p8mul_epi8(apply64::<E>(t,a.add(k*(E/8)),chunk),apply64::<E>(t,b.add(k*(E/8)),chunk));
                    if k == 7 { acc = p; }
                    else { acc = _mm512_xor_si512(_mm512_gf2p8mul_epi8(acc,_mm512_set1_epi8(2)),p); }
                }
                _mm512_storeu_si512(out.add(chunk*64).cast(),acc);
            }
        }
    } }
}

fn project<const E: usize>(t: &Tables, a: &[u8], b: &[u8], out: &mut [u8]) {
    assert_eq!(t.ell,E); assert_eq!(a.len(),b.len()); assert_eq!(a.len(),out.len());
    assert_eq!(a.len()%E,0);
    out.par_chunks_mut(1<<16).zip(a.par_chunks(1<<16)).zip(b.par_chunks(1<<16))
        .for_each(|((o,a),b)| {
            for w in 0..o.len()/E {
                #[cfg(target_arch="x86_64")]
                unsafe { native::window::<E>(t.data.as_ptr(),a.as_ptr().add(w*E),b.as_ptr().add(w*E),o.as_mut_ptr().add(w*E)); }
                #[cfg(not(target_arch="x86_64"))]
                { let r=reference(t,&a[w*E..(w+1)*E],&b[w*E..(w+1)*E]); o[w*E..(w+1)*E].copy_from_slice(&r); }
            }
        });
}
fn dispatch(ks: usize,t: &Tables,a: &[u8],b: &[u8],out: &mut[u8]) {
    match ks {5=>project::<32>(t,a,b,out),6=>project::<64>(t,a,b,out),7=>project::<128>(t,a,b,out),_=>unreachable!()}
}
fn reference(t: &Tables,a: &[u8],b: &[u8]) -> Vec<u8> {
    let e=t.ell; let n=e/8;
    let mut aa=vec![F8::ZERO;e]; let mut bb=aa.clone(); let mut out=aa.clone();
    let mut power=F8::ONE;
    for k in 0..8 {
        t.inv.apply_scalar(&a[k*n..(k+1)*n],&mut aa);
        t.inv.apply_scalar(&b[k*n..(k+1)*n],&mut bb);
        for i in 0..e {out[i]+=power*aa[i]*bb[i];}
        power*=F8(2);
    }
    out.iter().map(|v|v.0).collect()
}
fn random_bytes(n: usize, seed: u64) -> Vec<u8> {
    let mut s=seed;
    (0..n).map(|_| {s^=s<<13;s^=s>>7;s^=s<<17;s as u8}).collect()
}
fn median(v: &mut[f64])->f64 {v.sort_by(f64::total_cmp);v[v.len()/2]}
fn check(ks: usize,t: &Tables) {
    let e=t.ell; let a=random_bytes(1<<16,71); let b=random_bytes(1<<16,83);let mut out=vec![0;1<<16];
    dispatch(ks,t,&a,&b,&mut out);
    for w in 0..64 {assert_eq!(&out[w*e..(w+1)*e],reference(t,&a[w*e..(w+1)*e],&b[w*e..(w+1)*e]));}
    // Independent direct inverse/forward NTT, all unit rows, checks the
    // single-table collapse as well as GFNI versus scalar arithmetic.
    let s=AdditiveNttGf8::new(ks,F8::ZERO);let l=AdditiveNttGf8::new(ks,F8(e as u8));
    for bit in 0..e {
        let mut row=vec![F8::ZERO;e];row[bit]=F8::ONE;s.inverse(&mut row);l.forward(&mut row);
        let mut x=vec![0u8;e];x[bit/8]=1<<(bit%8);
        let mut y=vec![0u8;e];y[..e/8].fill(255);let mut z=vec![0u8;e];dispatch(ks,t,&x,&y,&mut z);
        assert_eq!(z,row.iter().map(|x|x.0).collect::<Vec<_>>());
    }
    if ks==6 {
        let mut p=uso::precompute_round1_ab_inner_packed_padded_reference(&a,&b,19,6,&t.inv,&PaddingSpec::dense(19));
        assert_eq!(out,p.as_bytes_mut());
    }
    println!("KS{ks} checks PASS: weighted AB scalar oracle, {e} direct NTT unit rows{}",if ks==6 {", production precompute"} else {""});
}
fn fold_screen(ks:usize,a:&[u8],runs:usize) {
    use flock_core::zerocheck::multilinear::{UniSkipFoldTable,fold_packed_witness_at_z};
    let table=UniSkipFoldTable::new(ks,F128{lo:0x123456789abcdef,hi:0xfedcba987654321});
    let m=a.len().trailing_zeros() as usize+3;let mut times=vec![];
    for trial in 0..runs+2 {
        let start=Instant::now();let out=fold_packed_witness_at_z(a,m,ks,&table);
        black_box(&out);let elapsed=start.elapsed().as_secs_f64();drop(out);
        if trial>=2 {times.push(elapsed);}
    }
    println!("KS{ks} GENERIC MATERIALIZED ONE-ARM FOLD median_ms={:.4} input_bytes={} output_bytes={} samples={:?}; not production nomat ZC",1000.*median(&mut times),a.len(),(a.len()*8/(1<<ks))*16,times);
}
fn main() {
    #[cfg(target_arch="x86_64")]
    assert!(std::arch::is_x86_feature_detected!("avx512f")&&std::arch::is_x86_feature_detected!("gfni"));
    let args:Vec<_>=std::env::args().collect();let log=args.get(1).map(|x|x.parse::<usize>().unwrap()).unwrap_or(26);
    let runs=args.get(2).map(|x|x.parse::<usize>().unwrap()).unwrap_or(7);assert!((16..=29).contains(&log)&&runs>0);
    let a=random_bytes(1<<log,0x123456789abcdef);let b=random_bytes(1<<log,0xfedcba987654321);let mut out=vec![0u8;1<<log];
    println!("STAGE SCREEN ONLY input_bytes_per_arm={} threads={} measured_runs={runs}",a.len(),rayon::current_num_threads());
    for ks in [6usize,5,7] {
        let t=Tables::new(ks);check(ks,&t);let mut times=vec![];
        for trial in 0..runs+2 {
            let start=Instant::now();dispatch(ks,&t,&a,&b,&mut out);black_box(&out);
            let elapsed=start.elapsed().as_secs_f64();if trial>=2 {times.push(elapsed);}
        }
        println!("KS{ks} AB_PROJECTION median_ms={:.4} two_image_table_bytes={} digest={:x} samples={:?}",1000.*median(&mut times),t.data.len(),out.iter().fold(0u64,|s,&x|s.wrapping_mul(131).wrapping_add(x as u64)),times);
        if args.get(3).map(String::as_str)==Some("fold") {fold_screen(ks,&a,runs);}
    }
}
