#!/usr/bin/env python3
"""Medians of the P2PROF lines of a timing log (T11). Usage: python3 -I -B p2prof.py <log> [skip_first=5]
Each line: thread-milliseconds per sub-step summed over the 16 pinned workers, then per-worker busy / step1 / hash time."""
import sys, statistics as st
skip = int(sys.argv[2]) if len(sys.argv) > 2 else 5
rows = []
for ln in open(sys.argv[1]):
    if not ln.startswith("P2PROF"): continue
    head, *rest = ln.split("|")
    t = head.split()
    d = {"wall": float(t[2]), "threads": int(t[5])}
    i = 6
    while i + 1 < len(t): d[t[i]] = float(t[i + 1]); i += 2
    d["per_thread"] = [float(x) for x in rest[0].split()]
    d["step1_thread"] = [float(x) for x in rest[1].split()[1:]]
    d["hash_thread"] = [float(x) for x in rest[2].split()[1:]]
    rows.append(d)
rows = rows[skip:]
n = len(rows)
med = lambda k: st.median(r[k] for r in rows)
T = rows[0]["threads"]
print(f"{n} proofs after {skip} warm-ups; pass-2 wall median {med('wall'):.2f} ms (min {min(r['wall'] for r in rows):.2f}, max {max(r['wall'] for r in rows):.2f}); {T} workers")
tot = med("wall") * T
print(f"thread-ms (median of sums over workers), share of wall x {T} = {tot:.1f} thread-ms:")
for k in ["step1", "step2", "step3", "leaves", "parents", "wait", "salt16", "busy"]:
    print(f"  {k:8s} {med(k):8.2f} thread-ms  {100 * med(k) / tot:5.1f}%   = {med(k) / T:6.2f} ms of wall at {T} workers")
print(f"  idle/other {tot - med('busy'):8.2f} thread-ms  {100 * (tot - med('busy')) / tot:5.1f}%")
for key, name in [("per_thread", "busy"), ("step1_thread", "step1"), ("hash_thread", "hash")]:
    m = [st.median(r[key][i] for r in rows) for i in range(T)]
    print(f"per-worker {name} ms (worker i pinned to cpu i; i and i+8 share a core): " + " ".join(f"{x:.1f}" for x in m))
    print(f"   first siblings (0-7) mean {sum(m[:8]) / 8:.2f}, second siblings (8-15) mean {sum(m[8:]) / 8:.2f}, min {min(m):.1f}, max {max(m):.1f}")
