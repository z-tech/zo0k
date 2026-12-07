use std::arch::x86_64::*;
include!("copy_out_impl.rs");

#[repr(align(64))]
struct Aligned([u64; 320]);

fn main() {
    assert!(is_x86_feature_detected!("avx512f"));
    let mut src = Aligned([0; 320]);
    for (i, x) in src.0.iter_mut().enumerate() { *x = (i as u64).wrapping_mul(0x9e3779b97f4a7c15) ^ 0x123456789abcdef0; }
    let sentinel = 0xbabedeadfeedcafeu64;
    let mut cases = 0;
    for offset in 0..8 {
        for source_offset in 0..2 {
            for n in [0, 8, 16, 256] {
                let mut dst = Aligned([sentinel; 320]);
                unsafe {
                    copy_out(src.0.as_ptr().add(source_offset), dst.0.as_mut_ptr().add(offset), n);
                    _mm_sfence();
                }
                assert_eq!(&dst.0[offset..offset + n], &src.0[source_offset..source_offset + n]);
                assert!(dst.0[..offset].iter().all(|&x| x == sentinel));
                assert!(dst.0[offset+n..].iter().all(|&x| x == sentinel));
                cases += 1;
            }
        }
    }
    println!("copy_out correctness: {cases} cases PASS (all 8-byte offsets modulo 64, aligned/unaligned source, empty/short/full block, guard regions)");
}
