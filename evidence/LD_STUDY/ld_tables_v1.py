#!/usr/bin/env python3
"""LD_STUDY: markdown tables for RESULT.md from the points file written by ld_study.py.  Stdlib only, deterministic.
Run:  python3 -I evidence/LD_STUDY/ld_tables_v1.py evidence/LD_STUDY/ld_study_points.json > evidence/LD_STUDY/ld_tables_v1.md
"""
import json
import sys
from fractions import Fraction as Q
from math import log2

FAMS = ("L1", "L2", "L3")
CTRL = ("Urate", "U2")
SIZES = (2 ** 16, 2 ** 20, 2 ** 24)


def clog2(n):
    k = 0
    while (1 << k) < n:
        k += 1
    return k


def lgq(s):
    x = Q(s)
    return log2(x.numerator) - log2(x.denominator)


def cond23(r):
    rp, rv = Q(r["rp"]), Q(r["rv"])
    return rp <= 1 and rv <= 1 and min(rp, rv) <= Q(3, 4)


def cond2(r):
    return Q(r["rp"]) <= 1 and Q(r["rv"]) <= 1


def shape(r):
    lv = ", ".join("%s 2^%d t%d δ%.3f L%d" % (g[0], clog2(n), t, e / n, L)
                   for g, n, t, e, L in zip(r["reg"], r["n"], r["t"], r["e"], r["L"]))
    return "%s; W2 2^%d t%d L%d" % (lv, clog2(r["n2"]), r["t2"], r["L2"])


def row(r, base):
    proxy = Q(base["proxy"]) * Q(r["rv"])
    return "| `%s` | 2^%.2f | %d | %d | %.3f | %.3e | %.3f | %.3f | %s |" % (
        r["cfg"], r["total_log2"], r["reads"], r["proof"], r["rp_f"], float(proxy), r["rv_f"], r["rv_full"], shape(r))


def main():
    d = json.load(open(sys.argv[1]))
    base = {int(k): v for k, v in d["base"].items()}
    pts = d["points"]
    by = {}
    for r in pts:
        by.setdefault((r["N"], r["policy"], r["fam"]), []).append(r)
    hdr = ("| configuration | total error | reads | est. bytes | bytes ×U | prover proxy (bit-ops) | proxy ×U | "
           "full-B01 ×U | levels (regime, n, t, δ, list) |\n|---|---|---|---|---|---|---|---|---|")
    print("## Baseline U (SPEC v3.4)\n")
    print("| N | λ_q | total error (column union / factor 1) | reads | est. bytes | prover proxy (bit-ops) |\n|---|---|---|---|---|---|")
    for N in SIZES:
        b = base[N]
        print("| 2^%d | %d | 2^%.3f / 2^%.3f | %d | %d | %.3e |" % (log2(N), b["lam"], lgq(b["tot_cu"]), lgq(b["tot_f1"]),
                                                              b["reads"], b["proof"], float(Q(b["proxy"]))))
    for policy in ("f1", "cu"):
        print("\n## Best points, ledger policy `%s`\n" % policy)
        for fam in FAMS + CTRL:
            print("\n### %s\n" % fam)
            print(hdr)
            for N in SIZES:
                L = by.get((N, policy, fam), [])
                if not L:
                    print("| (none feasible at 2^%d) | | | | | | | | |" % log2(N))
                    continue
                bp = min(L, key=lambda r: (Q(r["rp"]), Q(r["rv"])))
                bv = min(L, key=lambda r: (Q(r["rv"]), Q(r["rp"])))
                g = [r for r in L if cond23(r)]
                print(row(bp, base[N]).replace("| `", "| 2^%d best bytes: `" % log2(N), 1))
                print(row(bv, base[N]).replace("| `", "| 2^%d best prover: `" % log2(N), 1))
                if g:
                    gb = min(g, key=lambda r: (min(Q(r["rp"]), Q(r["rv"])), Q(r["rp"]) + Q(r["rv"])))
                    print(row(gb, base[N]).replace("| `", "| 2^%d best meeting 2+3: `" % log2(N), 1))
    # YES configurations: same configuration at all three sizes
    print("\n## Configurations meeting the amended rule\n")
    for policy in ("f1", "cu"):
        cfgs = sorted(set(r["cfg"] for r in pts if r["policy"] == policy and r["fam"] in FAMS))
        yes = []
        for c in cfgs:
            p = {N: [r for r in pts if r["policy"] == policy and r["cfg"] == c and r["N"] == N] for N in SIZES}
            g20 = [r for r in p[2 ** 20] if cond23(r)]
            if g20 and any(cond2(r) for r in p[2 ** 16]) and any(cond2(r) for r in p[2 ** 24]):
                yes.append((c, p, g20))
        print("\n### policy `%s`: %d configurations\n" % (policy, len(yes)))
        fams = {}
        for c, p, g20 in yes:
            fams.setdefault(c.split("|")[0], []).append((c, p, g20))
        for fam in FAMS:
            Y = fams.get(fam, [])
            print("- %s: %d" % (fam, len(Y)))
        for fam in FAMS:
            Y = fams.get(fam, [])
            if not Y:
                continue
            Y.sort(key=lambda x: min((min(Q(r["rp"]), Q(r["rv"])), Q(r["rp"]) + Q(r["rv"])) for r in x[2]))
            print("\n%s, best three (by the better of the two ratios at 2^20):\n" % fam)
            print(hdr)
            for c, p, g20 in Y[:3]:
                for N in SIZES:
                    cand = [r for r in p[N] if (cond23(r) if N == 2 ** 20 else cond2(r))]
                    r = min(cand, key=lambda r: (min(Q(r["rp"]), Q(r["rv"])), Q(r["rp"]) + Q(r["rv"])))
                    print(row(r, base[N]).replace("| `", "| 2^%d: `" % log2(N), 1))


if __name__ == "__main__":
    main()
