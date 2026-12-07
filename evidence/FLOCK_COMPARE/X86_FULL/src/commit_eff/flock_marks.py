#!/usr/bin/env python3
"""Medians of the gap-timing marks of a Flock worker log (FLOCK_GAP_TIMING=1). Usage: python3 -I -B flock_marks.py <w1.err> [mark substring ...]
The first proof of a worker (cold) is skipped."""
import sys, re, statistics as st
want = sys.argv[2:] or ["ntt: seed+top fused pass done", "ntt: deep pass done", "zerocheck: work done", "lincheck: done", "open: returned", "proof assembled"]
proofs, cur = [], None
for ln in open(sys.argv[1]):
    if "======== blake3 prove_fast" in ln:
        cur = {}; proofs.append(cur); continue
    m = re.match(r"\[gap\] \+\s*([\d.]+) ms\s+@\s*([\d.]+) ms\s+(.*)", ln)
    if m and cur is not None: cur[m.group(3).strip()] = (float(m.group(1)), float(m.group(2)))
proofs = proofs[1:]
print(f"{len(proofs)} proofs (first skipped)")
for w in want:
    d = [p[w][0] for p in proofs if w in p]; a = [p[w][1] for p in proofs if w in p]
    if d: print(f"  {w:34s} delta median {st.median(d):7.2f} ms (min {min(d):.2f}, max {max(d):.2f})   at median {st.median(a):7.2f} ms   n={len(d)}")
tot = [max(v[1] for v in p.values()) for p in proofs]
print(f"  last mark at median {st.median(tot):.2f} ms (min {min(tot):.2f}, max {max(tot):.2f})")
