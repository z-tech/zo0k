"""G03_proximity: effect of the proximity-term conventions on the SPEC v2 Profile E ledger over GF(2^128).
Exact rationals (fractions.Fraction); floats only for printed log2 values.  NOT a proof.

Run (repo root):  python3 -I evidence/G03_proximity/scripts/prox_ledger.py
Uses the SNAPSHOT of G03's latest parameter script (evidence/G03_proximity/snapshots/g03_params_latest.py,
sha256 in snapshots/SHA256SUMS) only to rebuild the SPEC's stage parameters (K_s, n_s, delta_s, t_s, mu_s) for
Profile E (superseded) and Profile E' (proposed: exact E-pow2 reshape); every ledger below is recomputed here.

Ledger variants (same stage parameters unless "re-optimised"):
  A  SPEC v2 section 8.5 as published: gamma (1+n0+n2)/q; fold (n_s+2)/q; switch 1/q+(1-d)^t; terminal max.
  B  per-prefix case split (this dossier, U-E3): gamma max(n0,n2,1)/q; fold max(n_s,2)/q;
     switch (A*/n)^t + (1-(A*/n)^t)/q with A* = ceil((1-d)n)-1; terminal max((A*/n)^t, (A2*/n2)^t2).
  C  column-union convention (Zook Lemma 3.15 / Flock Lemma 9): the interleaved line MCA term carries a
     factor = number of columns of the interleaved code: gamma (1+m0 n0+n2)/q; fold round j of stage s
     ((m_s/2^j) n_s + 2)/q.  (A valid but loose bound; ArkLib/Jo26 shows the factor is 1.)
  D  BCH+25 Cor. 1.4 / Flock Thm 7 style a = delta n + 1 per line (NOT available as an equal-radius MCA
     theorem at the pinned revisions, and its stated range ends at delta_min/2 - 3/(delta_min n), i.e. it
     does not reach the relUDR radius used here): illustration only.
  Z  route Z radius (z-lean MCA_unique_decoding_bound, 3 delta n < d, eps = (max(n delta,1)+1)/q) with the
     interleaving factor 1 taken from ArkLib (a cross-library bridge that does not exist yet); t re-optimised.
"""
import math
import os
import sys
from fractions import Fraction as Q

sys.dont_write_bytecode = True  # never write __pycache__ next to imported read-only sources
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "snapshots"))
import g03_params_latest as G  # noqa: E402  (snapshot of G03's script; stage builder only)

FIELD = G.FIELD
BUDGET = Q(1, 2 ** 100)


def lg(x):
    return math.log2(x) if x else float("-inf")


def stage_data(P, p, q):
    st = P["stages"]
    K2, n2, t2 = P["K2"], P["n2"], P["t2"]
    d2 = G.reludr_delta(n2, K2)
    return st, dict(K2=K2, n2=n2, t2=t2, d2=d2)


def astar(n, delta):
    k = delta * n
    assert k.denominator == 1
    return n - int(k) - 1


def ledger(P, variant, zl=False):
    st, aux = stage_data(P, None, None)
    lm = P["lm"]
    n0, m0 = st[0]["n"], st[0]["m"]
    n2, d2, t2 = aux["n2"], aux["d2"], aux["t2"]
    F = Q(1, FIELD)
    kap = [("tau", lm * F), ("eps", F)] + [("alpha", 3 * F)] * lm + [("lambda", 2 * F), ("eta", 2 * F)]

    def mca(n, delta):
        if variant == "D":
            return (delta * n + 1) * F
        if zl:
            return (max(delta * n, 1) + 1) * F
        return n * F

    if variant == "A" or (zl and variant == "A"):
        kap.append(("gamma", F + mca(n0, st[0]["delta"]) + mca(n2, d2)))
    elif variant == "B":
        kap.append(("gamma", max(mca(n0, st[0]["delta"]), mca(n2, d2), F)))
    elif variant == "C":
        kap.append(("gamma", F + m0 * mca(n0, st[0]["delta"]) + mca(n2, d2)))
    elif variant == "D":
        kap.append(("gamma", F + mca(n0, st[0]["delta"]) + mca(n2, d2)))
    S = len(st)
    for s, x in enumerate(st):
        for j in range(1, x["mu"] + 1):
            if variant == "B":
                kap.append(("fold", max(mca(x["n"], x["delta"]), 2 * F)))
            elif variant == "C":
                kap.append(("fold", (x["m"] >> j) * mca(x["n"], x["delta"]) + 2 * F))
            else:
                kap.append(("fold", mca(x["n"], x["delta"]) + 2 * F))
        if s < S - 1:
            if variant == "B":
                a = Q(astar(x["n"], x["delta"]), x["n"]) ** x["t"]
                kap.append(("switch", a + (1 - a) * F))
            else:
                kap.append(("switch", F + (1 - x["delta"]) ** x["t"]))
    last = st[-1]
    if variant == "B":
        kap.append(("terminal", max(Q(astar(last["n"], last["delta"]), last["n"]) ** last["t"],
                                    Q(astar(n2, d2), n2) ** t2)))
    else:
        kap.append(("terminal", max((1 - last["delta"]) ** last["t"], (1 - d2) ** t2)))
    assert len(kap) == P["rounds"]
    return kap


def total(k):
    return sum(e for _, e in k)


def reoptimise(p, q, variant, zl=False, **kw):
    for lam in range(101, 115):
        P = G.rcs_profile(p, q, 4, 4, 512, lam, **kw)
        if total(ledger(P, variant, zl)) <= BUDGET:
            return P, lam
    return None, None


def by_kind(k):
    out = {}
    for lab, e in k:
        out[lab] = out.get(lab, 0) + e
    return out


def main():
    ok = True
    for pname, kw in (("E (superseded; no E-pow2)", {}), ("E' (proposed; exact E-pow2)", dict(pow2=True, exact=True))):
        ok &= one_profile(pname, kw)
    e00_section()
    print("=" * 110)
    print("SUMMARY: variant A reproduces g03_params exactly for both profiles: %s" % ok)
    return 0 if ok else 1


def e00_section():
    """E00 Part C CS-route profiles (evidence/E00/e00_costs.py, read-only import): their ledger uses the
    interleaving factor 1 (line term (M0+n2+2)/q, fold (2+M_i)/q).  Recompute the sum under the
    column-union convention C (factor = post-fold width 2^(k-h) per fold round h, c0 at the line), and
    under E00's own index C_i^{=2^(k-h+1)} (pre-fold width) for completeness."""
    sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(HERE)), "E00"))
    import e00_costs as E  # noqa: E402
    print("#" * 110)
    print("E00 Part C CS-route profiles (k0 = k = 4, T <= 512): sum as published vs column-union convention")
    for e in (16, 20, 24):
        c = E.cs_budgeted(64, 2 ** e - 64, 4, 4, 512)
        L = c["levels"]
        dpost = (L[0]["c"] - 1) * L[0]["M"] + sum((2 ** (x["k"] - h) - 1) * x["M"]
                                                  for x in L for h in range(1, x["k"] + 1))
        dpre = (L[0]["c"] - 1) * L[0]["M"] + sum((2 ** (x["k"] - h + 1) - 1) * x["M"]
                                                 for x in L for h in range(1, x["k"] + 1))
        s_pub = c["sum"]
        s_post = s_pub + Q(dpost, FIELD)
        s_pre = s_pub + Q(dpre, FIELD)
        print("  N=2^%d: lam_q=%d published sum 2^%.4f | column-union (post-fold width) 2^%.4f (<=2^-100: %s) | "
              "(E00 pre-fold index) 2^%.4f (<=2^-100: %s)"
              % (e, c["lam_q"], lg(s_pub), lg(s_post), s_post <= BUDGET, lg(s_pre), s_pre <= BUDGET))


def one_profile(pname, kw):
    ok = True
    print("#" * 110)
    print("SPEC v2 Profile %s: m0 = m_s = 16, stop at K <= 512, rate <= 1/4, relUDR radii, GF(2^128)" % pname)
    for e in (16, 20, 24):
        p, q = 64, 2 ** e - 64
        P, lam = G.rcs_budgeted(p, q, 4, 4, 512, **kw)
        st = P["stages"]
        print("=" * 110)
        print("N = 2^%d: lam_q = %d, S = %d, reads = %d; stages (m, K, n, delta*n, t): %s; W2 (K2, n2, t2) = (%d, %d, %d)"
              % (e, lam, P["S"], P["reads"],
                 [(x["m"], x["K"], "2^%d" % G.clog2(x["n"]), int(x["delta"] * x["n"]), x["t"]) for x in st],
                 P["K2"], P["n2"], P["t2"]))
        A = ledger(P, "A")
        assert total(A) == P["total"], "variant A must reproduce g03_params' ledger exactly"
        ok &= total(A) == P["total"]
        for v in ("A", "B", "C", "D"):
            k = ledger(P, v)
            bk = by_kind(k)
            print("  %s: sum = 2^%.4f  (<= 2^-100: %s)   gamma 2^%.2f | folds(total) 2^%.2f | switches(total) 2^%.2f"
                  " | terminal 2^%.2f | front 2^%.2f"
                  % (v, lg(total(k)), total(k) <= BUDGET, lg(bk["gamma"]), lg(bk["fold"]),
                     lg(bk.get("switch", 0)), lg(bk["terminal"]),
                     lg(sum(bk[x] for x in ("tau", "eps", "alpha", "lambda", "eta")))))
        # proximity (MCA) share of the budget under A vs C
        mcaA = by_kind(ledger(P, "A"))
        mcaC = by_kind(ledger(P, "C"))
        print("  MCA-bearing terms (gamma + folds): A 2^%.3f, C 2^%.3f, ratio C/A = %.3f (%.2f bits)"
              % (lg(mcaA["gamma"] + mcaA["fold"]), lg(mcaC["gamma"] + mcaC["fold"]),
                 float((mcaC["gamma"] + mcaC["fold"]) / (mcaA["gamma"] + mcaA["fold"])),
                 lg((mcaC["gamma"] + mcaC["fold"]) / (mcaA["gamma"] + mcaA["fold"]))))
        dAC = total(ledger(P, "C")) - total(A)
        print("  discrepancy sum(C) - sum(A) = 2^%.3f ; sum(A) - sum(B) = 2^%.3f" % (lg(dAC), lg(total(A) - total(ledger(P, "B")))))
        for v in ("B", "C"):
            Pv, lv = reoptimise(p, q, v, **kw)
            print("  re-optimised under %s: lam_q = %s, reads = %s (SPEC %d), sum = 2^%.4f"
                  % (v, lv, Pv["reads"] if Pv else None, P["reads"], lg(total(ledger(Pv, v))) if Pv else float("nan")))
        # route Z radius illustration
        saved = G.reludr_delta
        try:
            G.reludr_delta = lambda n, K: Q((n - K) // 3, n)  # largest k with 3k < d = n-K+1
            Pz, lz = None, None
            for lam_ in range(101, 115):
                Pt = G.rcs_profile(p, q, 4, 4, 512, lam_, **kw)
                if total(ledger(Pt, "A", zl=True)) <= BUDGET:
                    Pz, lz = Pt, lam_
                    break
            print("  route Z radius (3 delta n < d; z-lean eps; interleaving via ArkLib): lam_q = %s, reads = %d "
                  "(x%.2f of SPEC), t_s = %s, sum = 2^%.4f"
                  % (lz, Pz["reads"], Pz["reads"] / P["reads"], [x["t"] for x in Pz["stages"]],
                     lg(total(ledger(Pz, "A", zl=True)))))
        finally:
            G.reludr_delta = saved
    return ok


if __name__ == "__main__":
    sys.exit(main())
