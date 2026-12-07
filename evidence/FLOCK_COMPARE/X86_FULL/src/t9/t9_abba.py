#!/usr/bin/env python3
"""Paired A/B/B/A statistics over T9 sessions (measured per-log harness medians; per-session difference = mean of the two B
logs minus mean of the two A logs).  Usage: python3 -I -B t9_abba.py <B label> <session dir>...  (A label is 'A')."""
import sys, pathlib, statistics as st
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from t9_summary import parse
lab = sys.argv[1]
cols = ["TOTAL", "witness", "L0 commit", "transform", "leaves+trees", "front", "zc", "tail", "opening", "grind", "verifier", "vfront"]
diffs = {c: [] for c in cols}
ok = True; sizes = {"A": [], lab: []}; dist = []
for d in map(pathlib.Path, sys.argv[2:]):
    logs = sorted(d.glob("*-*.log"), key=lambda p: int(p.name.split("-")[0]))
    rows = [(p.stem.split("-", 1)[1], parse(p)) for p in logs]
    A = [r for l, r in rows if l == "A"]; B = [r for l, r in rows if l == lab]
    assert len(A) == 2 and len(B) == 2, d
    for l, r in rows:
        ok &= r["ok"]; dist.append(r["disturbed"]); sizes[l] += list(r["bytes"])
    line = f"{d.name:10s}"
    for c in cols:
        if all(r.get(c) is not None for r in A + B):
            x = st.mean(r[c] for r in B) - st.mean(r[c] for r in A)
            diffs[c].append(x)
            if c in ("TOTAL", "grind", "opening", "L0 commit", "tail"):
                line += f"  {c} A {st.mean(r[c] for r in A):.2f} B {st.mean(r[c] for r in B):.2f} d {x:+.2f}"
    print(line)
print(f"sessions {len(diffs['TOTAL'])}; every timed proof verified: {ok}; disturbed runs per log: {dist}")
print(f"proof bytes A {min(sizes['A'])}-{max(sizes['A'])}  {lab} {min(sizes[lab])}-{max(sizes[lab])}")
for c in cols:
    v = diffs[c]
    if len(v) >= 2:
        print(f"  {c:13s} mean diff {st.mean(v):+.3f} ms  sd {st.stdev(v):.3f}  se {st.stdev(v)/len(v)**0.5:.3f}  range [{min(v):+.2f}, {max(v):+.2f}]")
