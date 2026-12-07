#!/usr/bin/env python3
"""Median per-round zero-check times ([zc-timing] lines, FLOCK_ZC_TIMING=1) per log, over the timed runs (last 21 records).
Usage: python3 -I -B t9b_zc_rounds.py <session dir>"""
import re, sys, pathlib, statistics as st
for p in sorted(pathlib.Path(sys.argv[1]).glob("*-*.log"), key=lambda p: int(p.name.split("-")[0])):
    t = p.read_text(errors="replace")
    r1 = [float(x) for x in re.findall(r"round1 AB ([\d.]+) ms", t)][-21:]
    r1w = [float(x) for x in re.findall(r"round1 AB [\d.]+ ms \|\| identity-C fold [\d.]+ ms -> ([\d.]+) ms", t)][-21:]
    r2 = [float(x) for x in re.findall(r"round2 fused fold: ([\d.]+) ms", t)][-21:]
    r3 = [float(x) for x in re.findall(r"rounds 3\+ tail: ([\d.]+) ms", t)][-21:]
    zc = re.search(r"MEDIAN   zero-check.*?([\d.]+) s\s+\(min", t)
    print(f"{p.name:22s} n={len(r2)}  r1 AB {st.median(r1):6.2f}  r1 wall {st.median(r1w):6.2f}  r2 {st.median(r2):6.2f}  r3+ {st.median(r3):6.2f}  zc(lockstep+adapter) {float(zc.group(1))*1e3:.1f} ms")
