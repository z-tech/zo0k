#!/usr/bin/env python3
"""T3: arithmetic what-if. Level-0 per-query survival factor sqrt(rate) + eta in place of the model's
1 - floor((n-k)/2)/n (about (1 + rate)/2). Everything else, including the model's formulas for the other
levels, is executed unchanged from ../../X86_REASSESS/parameter-model/model.py.
No theorem has been matched to this; not a parameter proposal. Run: python3 -I -B t3_queries.py"""
import math, pathlib
from fractions import Fraction as Q
HERE = pathlib.Path(__file__).resolve().parent
MODEL = HERE.parents[1] / "X86_REASSESS" / "parameter-model" / "model.py"
M = {"__name__": "m"}
exec(compile(MODEL.read_text().split("\nbaseline = [")[0], str(MODEL), "exec"), M)
ud_min_queries = M["min_queries"]

def survival(n, k, eta):
    return None if eta is None else math.sqrt(k / n) + eta

def jq(n, k, lam, eta):
    s = survival(n, k, eta)
    return math.ceil(-lam / math.log2(s))

def level0(b, c, n, mu, lam, eta):
    """model.level() with the level-0 query count replaced (pad rule 1, as level 0 uses)."""
    kap = 1
    while True:
        k = b + c + kap
        t = jq(n, k, lam, eta)
        if t <= kap:
            return M["Level"](mu, b, c, kap, t, n, k)
        kap = t

def ledger(levels, w2, eta):
    # model.ledger_bits with level 0's (1 - delta) replaced by the same survival factor
    FIELD, POW = M["FIELD"], M["POW_BITS"]
    total = Q(M["FRONT"], FIELD)
    for i, x in enumerate(levels):
        for j in range(1, x.mu + 1):
            total += Q(((1 << x.mu) // (1 << j)) * x.n + 2, FIELD)
        s = survival(x.n, x.k, eta) if i == 0 else float(1 - Q((x.n - x.k) // 2, x.n))
        if i + 1 < len(levels):
            total += Q(s) ** x.t / 2**POW + Q(1, FIELD)
    last = levels[-1]
    d, d2 = Q((last.n - last.k) // 2, last.n), Q((w2.n - w2.k) // 2, w2.n)
    total += Q(last.n + w2.n + 1, FIELD)
    total += max((1 - d) ** last.t, (1 - d2) ** w2.t) / 2**POW
    return -math.log2(float(total))

def profile(n0, eta):
    for lam in range(80, 100):
        levels = [level0(786432, 6, n0, 5, lam, eta)]
        for i, n in enumerate([262144, 16384, 2048], start=1):
            c = math.ceil((levels[-1].k - levels[-1].b) / 16)
            levels.append(M["level"](786432 // 16**i, c, n, 4, lam, i == 3))
        w2 = M["w2_for"](levels, lam, 2048)
        if ledger(levels, w2, eta) > 100.5:
            return levels, w2, ledger(levels, w2, eta)
    raise ValueError("no profile")

print("ARITHMETIC WHAT-IF; no theorem has been matched to it; not a parameter proposal.")
print(f"{'level-0 domain':<22}{'factor':<26}{'L0 queries':>11}{'bits':>10}{'expected B':>12}{'max B':>9}")
for six, n0 in [(9, 9 * 131072), (8, 8 * 131072)]:
    lv, w2 = M["fixed_domains"]([n0, 262144, 16384, 2048])
    e, mx = M["proof_bytes"](lv, w2)
    print(f"{six} sixteenths (rate {lv[0].k/n0:.3f})  {'model: 1-floor((n-k)/2)/n':<26}{lv[0].t:>11}{M['ledger_bits'](lv, w2):>10.3f}{e:>12.0f}{mx:>9}")
    for eta in (0.0, 0.01, 0.02):
        lv, w2, bits = profile(n0, eta)
        e, mx = M["proof_bytes"](lv, w2)
        print(f"{'':<22}{f'sqrt(rate) + {eta}':<26}{lv[0].t:>11}{bits:>10.3f}{e:>12.0f}{mx:>9}")
