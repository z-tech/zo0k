#!/usr/bin/env python3
"""Per-round query-grinding medians and (min, max) per log (opening detail, measured), pooled over the A/G sessions.
Usage: python3 -I -B t9_grind_spread.py <session dir>..."""
import re, sys, pathlib, statistics as st
pool = {}
for d in map(pathlib.Path, sys.argv[1:]):
    for p in sorted(d.glob("*-*.log")):
        lab = p.stem.split("-", 1)[1]
        for bits, q, med, lo, hi in re.findall(r"grind (\d+) bits before Q_(\d)\s+([\d.]+)\s+\(([\d.]+), ([\d.]+)\)", p.read_text()):
            pool.setdefault((lab, int(q), int(bits)), []).append((float(med) * 1e3, float(lo) * 1e3, float(hi) * 1e3))
for (lab, q, bits), v in sorted(pool.items()):
    print(f"{lab} Q_{q} {bits} bits: logs {len(v)}  median of log medians {st.median(x[0] for x in v):.2f} ms  "
          f"log-median range [{min(x[0] for x in v):.2f}, {max(x[0] for x in v):.2f}]  per-proof min {min(x[1] for x in v):.2f} max {max(x[2] for x in v):.2f} ms")
