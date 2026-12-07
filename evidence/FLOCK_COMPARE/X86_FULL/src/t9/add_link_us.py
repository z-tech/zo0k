#!/usr/bin/env python3
"""Output-only patch (after add_link_col.py): print the link-step median in microseconds after the stage medians."""
import sys
p = sys.argv[1]; s = open(p).read()
if "T9 link step median" in s: sys.exit(0)
a = '    println!("  MEDIAN verifier (parse + front end + opening, factored kernel)'
assert s.count(a) == 1
b = '    { let l = &cols[names.len() - 1]; println!("  T9 link step median {:.1} us (min {:.1}, max {:.1}) over {} runs", med(l.clone()) * 1e6, mn(l) * 1e6, mx(l) * 1e6, l.len()); }\n' + a
s = s.replace(a, b, 1); open(p, "w").write(s)
