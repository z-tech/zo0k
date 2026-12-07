#!/usr/bin/env python3
"""Sweep of the retained sizing model. UNPROVED MODEL ARITHMETIC, no prover was run.

The functions of ../../X86_REASSESS/parameter-model/model.py are executed unchanged
(everything above its `baseline = [` line is exec'd as is). This file only loops over
their arguments and over the module constant POW_BITS (grinding bits per query round).

Run: python3 -I -B sweep.py  > sweep-output.txt
"""
import itertools
import json
import pathlib
import sys

HERE = pathlib.Path(__file__).resolve().parent
MODEL = HERE.parents[1] / "X86_REASSESS" / "parameter-model" / "model.py"
M = {"__name__": "model_functions"}
exec(compile(MODEL.read_text().split("\nbaseline = [")[0], str(MODEL), "exec"), M)

CAP = 500_000
S16 = 131072          # one sixteenth of the 2^21 ambient domain, in rows (32 lanes)


def summarize(name, levels, w2, pow_bits):
    M["check_shape"](levels, w2)
    expected, maximum = M["proof_bytes"](levels, w2)
    return dict(
        name=name, pow=pow_bits, bits=M["ledger_bits"](levels, w2),
        expected=expected, maximum=maximum,
        l0_cells=levels[0].n * (1 << levels[0].mu),
        later_cells=sum(x.n * (1 << x.mu) for x in levels[1:]),
        l1_cells=levels[1].n * (1 << levels[1].mu) if len(levels) > 1 else 0,
        lanes=1 << levels[0].mu, rate0=levels[0].k / levels[0].n,
        queries=[x.t for x in levels] + [w2.t],
        domains=[x.n for x in levels], nlevels=len(levels),
    )


def run(name, fn, pow_bits):
    M["POW_BITS"] = pow_bits
    try:
        levels, w2 = fn()
        return summarize(name, levels, w2, pow_bits)
    except Exception as exc:          # a domain too small for its message, or no profile
        return dict(name=name, pow=pow_bits, error=f"{type(exc).__name__}: {exc}")
    finally:
        M["POW_BITS"] = 19


def fmt(r):
    if "error" in r:
        return f"{r['name']:<44} pow {r['pow']:>2}  infeasible ({r['error'][:40]})"
    flag = "fits" if r["maximum"] < CAP and r["bits"] >= 100 else "OVER"
    return (f"{r['name']:<44} pow {r['pow']:>2}  bits {r['bits']:8.3f}  exp {r['expected']:9.0f}  "
            f"max {r['maximum']:7d} {flag}  L0 cells {r['l0_cells']/1e6:6.2f}M  later {r['later_cells']/1e6:5.2f}M  "
            f"rate0 {r['rate0']:.3f}  q {r['queries']}")


rows = []
# Family 1: today's geometry (32 lanes, fold 16 at each later level, four levels, W2 domain 2048).
for six, n1, n2, n3, p in itertools.product(range(8, 13), (1 << 17, 1 << 18, 1 << 19),
                                            (1 << 13, 1 << 14, 1 << 15), (1 << 10, 1 << 11, 1 << 12),
                                            range(17, 23)):
    name = f"f1 six={six} n1=2^{n1.bit_length()-1} n2=2^{n2.bit_length()-1} n3=2^{n3.bit_length()-1}"
    rows.append(run(name, lambda: M["fixed_domains"]([six * S16, n1, n2, n3]), p))
# Family 2: other lane counts, later levels chosen by the model's own rule (domain at least 4x message).
for lanes, six, p in itertools.product((8, 16, 32, 64, 128), range(7, 13), range(17, 23)):
    rows.append(run(f"f2 lanes={lanes} six={six}", lambda: M["lane_profile"](lanes, six), p))

ok = [r for r in rows if "error" not in r]
fit = [r for r in ok if r["maximum"] < CAP and r["bits"] >= 100]
cur = next(r for r in ok if r["name"] == "f1 six=9 n1=2^18 n2=2^14 n3=2^11" and r["pow"] == 19)

print("UNPROVED MODEL ARITHMETIC. No prover run. Model functions unchanged; see sweep.py.")
print(f"combinations {len(rows)}; feasible {len(ok)}; at least 100 bits and maximum under {CAP}: {len(fit)}")
print("\ncurrent profile (as the model reproduces it):")
print(fmt(cur))

print("\n== fitting profiles with FEWER level-0 encoded cells than today ==")
less0 = sorted((r for r in fit if r["l0_cells"] < cur["l0_cells"]), key=lambda r: (r["l0_cells"], r["later_cells"], r["pow"]))
print("\n".join(fmt(r) for r in less0) or "none")

print("\n== fitting profiles with the SAME level-0 cells and fewer later-level cells ==")
same0 = sorted((r for r in fit if r["l0_cells"] == cur["l0_cells"] and r["later_cells"] < cur["later_cells"]),
               key=lambda r: (r["later_cells"], r["pow"]))
print("\n".join(fmt(r) for r in same0) or "none")

print("\n== smallest modeled maximum per (lanes, level-0 sixteenths), at 19-bit grinding ==")
best = {}
for r in ok:
    if r["pow"] != 19:
        continue
    key = (r["lanes"], round(r["l0_cells"] / 1e6, 2))
    if key not in best or r["maximum"] < best[key]["maximum"]:
        best[key] = r
for key in sorted(best):
    print(fmt(best[key]))

print("\n== effect of grinding bits on today's geometry ==")
for r in ok:
    if r["name"] == cur["name"]:
        print(fmt(r))

print("\n== closest misses: fewer level-0 cells, maximum within 40,000 bytes over the cap ==")
near = sorted((r for r in ok if r["l0_cells"] < cur["l0_cells"] and r["bits"] >= 100 and CAP <= r["maximum"] < CAP + 40_000),
              key=lambda r: r["maximum"])[:12]
print("\n".join(fmt(r) for r in near) or "none")

(HERE / "sweep-output.json").write_text(json.dumps(rows, indent=1))
