import sys
p = sys.argv[1]
s = open(p).read()
needle = """        butterfly_fused_4layer_row_impl::<true, true, H, 0, 0>(
            ptr, sixteenth, num_ntts, lanes, r, t, pf_r, p,
        )
    }
}
"""
assert s.count(needle) == 1, s.count(needle)
add = """        // Zook x86: the fixed-register kernel at 32 lanes (the Zook level-0 code has 32 interleaved codewords).
        if super::super::ntt_shaped_enabled() && num_ntts == 32 {
            macro_rules! z32 { ($($s:literal),*) => { match sixteenth { $( $s => {
                return butterfly_fused_4layer_row_impl::<true, true, H, $s, 32>(ptr, sixteenth, num_ntts, lanes, r, t, pf_r, p);
            } )* _ => {} } } }
            z32!(1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536);
        }
"""
s = s.replace(needle, add + needle)
open(p, "w").write(s)
print("patched")
