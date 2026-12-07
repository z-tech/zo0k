#!/usr/bin/env python3
"""Output-only patch for T9 copies: report the front-end link step (t_link minus the W2 commitment inside it) as an extra
median line of `run.sh time`. No effect on proofs.  Usage: python3 -I -B add_link_col.py <copy>/qe2e_x86.rs"""
import sys
p = sys.argv[1]; s = open(p).read()
if "f_link" in s:
    sys.exit(0)
reps = [
 ("f_tail: f64, w2: f64,", "f_tail: f64, f_link: f64, w2: f64,"),
 ("    tm.f_zc = ro.t_lock - ro.t_ab - ro.t_zf;\n", "    tm.f_zc = ro.t_lock - ro.t_ab - ro.t_zf;\n    tm.f_link = ro.out.t_link - t_w2; // T9: link step without the W2 commitment it contains\n"),
 ('"opening", "  claims + carried kernel", "serialisation"];', '"opening", "  claims + carried kernel", "serialisation", "  link step of the tail (excl. W2 commit)"];'),
 ("tm.open, tm.o_kernel, tm.ser].into_iter()", "tm.open, tm.o_kernel, tm.ser, tm.f_link].into_iter()"),
]
for a, b in reps:
    assert s.count(a) == 1, a
    s = s.replace(a, b)
open(p, "w").write(s)
