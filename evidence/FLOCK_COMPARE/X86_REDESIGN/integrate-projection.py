from pathlib import Path
import shutil
import sys

dst = Path(sys.argv[1])
q4 = dst / "q4_triple.rs"
s = q4.read_text()
assert 'mod direct_t;' not in s
i = s.index('\nuse ')
s = s[:i] + '\n#[path = "direct_t.rs"]\nmod direct_t;\n' + s[i:]
needle = '    let inv = flock_core::zerocheck::shared_urm_inv_table();\n    let residual = canonical_brand_enabled();'
assert s.count(needle) == 1
s = s.replace(needle, '    let inv = flock_core::zerocheck::shared_urm_inv_table();\n    let direct_ab = direct_t::prepare(inv);\n    let residual = canonical_brand_enabled();')
needle = '                    flock_core::zerocheck::univariate_skip_optimized::round1_ab_inner_window_with_images(aw, bw, dst, win, inv, plans[win - 2], (*images).expect("compact images"));'
assert s.count(needle) == 1
s = s.replace(needle, '                    if let Some(p) = direct_ab { p.project(aw, bw, dst); } else {\n' + needle + '\n                    }')
needle = '''                    flock_core::zerocheck::univariate_skip_optimized::round1_ab_inner_window_with_images(
                        aw, bw, dst, win, inv, plans[win - 2], (*images).expect("compact images"));'''
assert s.count(needle) == 1
s = s.replace(needle, '                    if let Some(p) = direct_ab { p.project(aw, bw, dst); } else {\n' + needle + '\n                    }')
q4.write_text(s)
src = Path(__file__).with_name("direct_t.rs")
if src.resolve() != (dst / "direct_t.rs").resolve():
    shutil.copyfile(src, dst / "direct_t.rs")
print(f"Added ZC_AB_DIRECT=1 gate to {q4}; default lookup unchanged")
