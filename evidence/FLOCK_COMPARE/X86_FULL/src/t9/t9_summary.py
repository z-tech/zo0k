#!/usr/bin/env python3
"""Summarise T9 timing sessions: per-log harness medians of selected stages (measured).
Usage: python3 -I -B t9_summary.py <session dir>...   (logs named <i>-<label>.log, from t9_session.sh)"""
import re, sys, pathlib, statistics as st
KEYS = [("TOTAL", "MEDIAN TOTAL"), ("witness", "MEDIAN witness "), ("L0 commit", "MEDIAN level-0 commitment"),
        ("transform", "MEDIAN   transform"), ("leaves+trees", "MEDIAN   salted leaves + trees"),
        ("front", "MEDIAN front end (without W2)"), ("zc", "MEDIAN   zero-check"), ("tail", "MEDIAN   tail"),
        ("link", "MEDIAN   link step"), ("opening", "MEDIAN opening"), ("verifier", "MEDIAN verifier")]
def parse(p):
    t = p.read_text(errors="replace")
    r = {}
    for k, pat in KEYS:
        m = re.search(re.escape(pat) + r".*?([\d.]+) s\s+\(min", t)
        if m: r[k] = float(m.group(1)) * 1e3
    r["ok"] = "all proofs verified, all self-checks true: true" in t
    r["disturbed"] = (re.search(r"disturbed \(.*?\) (\d+)", t) or [None, "?"])[1]
    sizes = [int(x) for x in re.findall(r"proof (\d+) B", t)]
    r["bytes"] = (min(sizes), max(sizes)) if sizes else None
    grind = re.findall(r"grind (\d+) bits before Q_(\d)\s+([\d.]+)", t)
    r["grind"] = sum(float(g[2]) for g in grind) * 1e3 if grind else None
    vf = re.findall(r"verify Ok\(\(\)\) ([\d.]+) s \(parse [\d.]+ front ([\d.]+)", t)
    r["vfront"] = st.median(float(x[1]) for x in vf) * 1e3 if vf else None
    return r
def main():
  for d in sys.argv[1:]:
      d = pathlib.Path(d)
      print(f"== {d.name}")
      logs = sorted(d.glob("*-*.log"), key=lambda p: int(p.name.split("-")[0]))
      rows = [(p.stem.split("-", 1)[1], parse(p)) for p in logs]
      cols = [k for k, _ in KEYS] + ["grind", "vfront"]
      print("arm   " + " ".join(f"{c:>12s}" for c in cols) + "  ok dist bytes")
      for lab, r in rows:
          print(f"{lab:5s} " + " ".join(f"{r.get(c):12.3f}" if r.get(c) is not None else f"{'-':>12s}" for c in cols) + f"  {r['ok']} {r['disturbed']} {r['bytes']}")
      labs = sorted(set(l for l, _ in rows), key=lambda l: [x for x, _ in rows].index(l))
      print("mean per arm:")
      for lab in labs:
          rs = [r for l, r in rows if l == lab]
          print(f"{lab:5s} " + " ".join(f"{st.mean(r[c] for r in rs):12.3f}" if all(r.get(c) is not None for r in rs) else f"{'-':>12s}" for c in cols))

if __name__ == "__main__":
    main()
