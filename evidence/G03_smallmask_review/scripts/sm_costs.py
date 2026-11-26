#!/usr/bin/env python3
"""Exact-rational cost and error recomputation for the small-mask design (DESIGN.md sect. 4-5), GF(2^128).

Run from the repo root:  python3 -I evidence/G03_smallmask_review/scripts/sm_costs.py
Stdlib only; every inequality decided with integers / fractions.Fraction (floats only for printed log2).
Written for this review; imports nothing from evidence/G03 or evidence/G03_smallmask.  [COMP], not a proof.

Profile rule (SPEC Q4 'E-prime rule shape', as DECISIONS.md Q4 recommends keeping it): p = 64, q = N - 64,
m_s = 16 (mu_s = 4) at every level, rate <= 1/4 (n = 2^clog2(4K)), relUDR delta = floor((n-K)/2)/n,
t_s least with (1-delta)^t <= 2^-lam_q, kap_s = t_s (fixed point), stop when K_s <= 512 (N_S = K_{S-1}),
lam_q least >= 101 with sum kappa <= 2^-100.

Variants
  E'   full-mask SPEC v2 Profile E' (exact E-pow2) re-implemented here: must reproduce SPEC sect. 13
  B0   base case (reads baseline for the >= 32x criterion), SPEC convention
  SM-D DESIGN sect. 5 illustration as printed (level-0 K taken as L0 = 65536, i.e. WITHOUT the kap_0 pads)
  SM-A small mask, DESIGN layout (pad-first, chunk reshape of the whole folded vector incl. pad images)
  SM-B small mask, exact-reshape + dense-pad layout (body-first, B_s = B_{s-1}/16 exact, aligned high pads,
       carried region for pad images and level-0 overflow): FC-7 compatible; same K_s as SM-A up to rounding
  SM-R SM-B with the level-0 domain sized by the BODY only (n_0 = 2^clog2(4 B_0)): the kap_0 pads push the level-0
       rate a hair above 1/4 instead of doubling n_0 (levels >= 1 as SM-B; a body-only rule at every level has no
       fixed point at the last level: the pads dominate there)
Ledgers: 'f1' = interleaving factor 1 (ArkLib mcaError_interleaved_eq; SPEC/DESIGN), 'col' = per-column union
bound (Zook L3.15 / Flock L9): fold round j of stage s costs (m_s/2^j) n_s + 2.  The small-mask gamma line is on
single-column codes (G_a vs folded O_{S-1}; G2 vs W2), so it carries no column factor in either ledger.
"""
import math
import sys
from fractions import Fraction as Fr

FIELD_BITS = 128
FIELD = 1 << FIELD_BITS
TMAX = 512


def clog2(x):
    k = 0
    while (1 << k) < x:
        k += 1
    return k


def relUDR(n, K):
    return ((n - K) // 2, n)                 # delta = a / n


def min_t(a, n, lam):
    """least t with ((n-a)/n)^t <= 2^-lam; n a power of two."""
    assert 0 < a < n, "delta must be positive (relUDR needs K <= n - 2)"
    d = n.bit_length() - 1
    assert 1 << d == n
    t, num = 1, n - a
    while True:
        # (n-a)^t <= 2^(d t - lam)
        if d * t - lam >= 0 and num <= (1 << (d * t - lam)):
            return t
        t += 1
        num *= (n - a)


def qterm(a, n, t):
    return Fr((n - a) ** t, n ** t)


# ============================================================================================ full mask (SPEC E')
def full_mask(N, lam, exact=True, mu0=4, mu=4, Tmax=TMAX):
    p, q = 64, N - 64
    l = clog2(p + q)
    N1 = q + 3 * l + 1
    m0 = 1 << mu0
    kap0 = 1
    while True:
        L0 = -(-N1 // m0)
        K0 = L0 + kap0
        if exact:
            K0 = (1 << mu) * (1 << clog2(-(-K0 // (1 << mu))))
        n0 = 1 << clog2(4 * K0)
        a0, _ = relUDR(n0, K0)
        t0 = min_t(a0, n0, lam)
        if t0 <= kap0:
            break
        kap0 = t0
    st = [dict(m=m0, mu=mu0, K=K0, n=n0, a=a0, t=t0)]
    while st[-1]["K"] > Tmax:
        K = -(-st[-1]["K"] // (1 << mu))
        K = 1 << clog2(K)
        n = 1 << clog2(4 * K)
        a, _ = relUDR(n, K)
        st.append(dict(m=1 << mu, mu=mu, K=K, n=n, a=a, t=min_t(a, n, lam)))
    kap2 = 1
    while True:
        K2 = kap2 + 4
        n2 = 1 << clog2(4 * K2)
        a2, _ = relUDR(n2, K2)
        t2 = min_t(a2, n2, lam)
        if t2 <= kap2:
            break
        kap2 = t2
    S = len(st)
    NS = st[-1]["K"]
    kap = [Fr(l, FIELD), Fr(1, FIELD)] + [Fr(3, FIELD)] * l + [Fr(2, FIELD), Fr(2, FIELD), Fr(1 + n0 + n2, FIELD)]
    for s, x in enumerate(st):
        kap += [Fr(x["n"] + 2, FIELD)] * x["mu"]
        if s < S - 1:
            kap.append(Fr(1, FIELD) + qterm(x["a"], x["n"], x["t"]))
    kap.append(max(qterm(st[-1]["a"], st[-1]["n"], st[-1]["t"]), qterm(a2, n2, t2)))
    smu = sum(x["mu"] for x in st)
    reads = 1 + 3 * l + 2 + 1 + K2 + 2 * smu + NS + 2 * m0 * t0 + sum(x["m"] * x["t"] for x in st[1:]) + 2 * t2
    explicit = 3 * l + 4 + 2 * smu + NS + K2
    oracle = 2 * m0 * n0 + 2 * n2 + sum(x["m"] * x["n"] for x in st[1:])
    return dict(S=S, l=l, st=st, K2=K2, n2=n2, t2=t2, NS=NS, total=sum(kap), reads=reads, explicit=explicit,
                oracle=oracle, length=oracle + explicit, rounds=l + 5 + sum(x["mu"] + 1 for x in st), pads_in_NS=0)


# ============================================================================================ small mask
def small_mask(N, lam, layout="A", ledger="f1", mu=4, Tmax=TMAX, design_bug=False):
    p, q = 64, N - 64
    l = clog2(p + q)
    N1 = q + 3 * l + 1
    m = 1 << mu
    L0 = -(-N1 // m)

    def level(incoming_len, B_prev, s):
        """returns (K, n, a, t, kap, B, C) at the kap fixed point."""
        kap = 1
        while True:
            if layout == "A":
                if s == 0:
                    body = L0 if not design_bug else L0
                    K = (0 if design_bug else kap) + L0
                else:
                    K = kap + -(-incoming_len // m)
                B, C = None, None
                nbase = K
            else:
                if s == 0:
                    B = 1 << (L0.bit_length() - 1)          # largest power of two <= L0 (overflow -> carried)
                    C = -(-(N1 - m * B) // m) if N1 > m * B else 0
                else:
                    assert B_prev % m == 0
                    B = B_prev // m
                    C = -(-(incoming_len - B_prev) // m)
                K = B + kap + C
                nbase = B if (layout == "R" and s == 0) else K      # SM-R: level-0 domain sized by the body
            n = 1 << clog2(4 * nbase)
            if n < K:
                n *= 2
            a, _ = relUDR(n, K)
            t = min_t(a, n, lam)
            if t <= kap:
                if layout in ("B", "R"):
                    assert kap <= B, "aligned high-pad block needs kap <= B"
                return dict(K=K, n=n, a=a, t=t, kap=kap, B=B, C=C)
            kap = t

    st = []
    x = level(N1, None, 0)
    st.append(x)
    while st[-1]["K"] > Tmax:
        x = level(st[-1]["K"], st[-1]["B"], len(st))
        st.append(x)
    S = len(st)
    smu = mu * S
    kap2 = 1
    while True:
        K2 = kap2 + 4 + 2 * smu
        n2 = 1 << clog2(4 * K2)
        a2, _ = relUDR(n2, K2)
        t2 = min_t(a2, n2, lam)
        if t2 <= kap2:
            break
        kap2 = t2
    NS = st[-1]["K"]
    kap = [Fr(l, FIELD), Fr(1, FIELD)] + [Fr(3, FIELD)] * l + [Fr(2, FIELD), Fr(2, FIELD)]
    for s, x in enumerate(st):
        for j in range(1, mu + 1):
            factor = 1 if ledger == "f1" else (m >> j)
            kap.append(Fr(factor * x["n"] + 2, FIELD))
        if s < S - 1:
            kap.append(Fr(1, FIELD) + qterm(x["a"], x["n"], x["t"]))
    kap.append(Fr(st[-1]["n"] + n2 + 1, FIELD))                       # moved gamma round (single-column lines)
    kap.append(max(qterm(st[-1]["a"], st[-1]["n"], st[-1]["t"]), qterm(a2, n2, t2)))
    rounds = l + 4 + smu + (S - 1) + 2
    assert rounds == len(kap)
    sum_mt = sum(m * x["t"] for x in st)
    reads = 3 * l + 3 + 2 * smu + sum_mt + 1 + NS + K2 + st[-1]["t"] + 2 * t2
    explicit = 3 * l + 3 + 2 * smu + 1 + NS + K2
    oracle = m * st[0]["n"] + n2 + sum(m * x["n"] for x in st[1:]) + st[-1]["n"] + n2
    coins = 3 * l + 3 + sum(m * x["kap"] + 2 * mu for x in st) + kap2 + NS + K2
    # proof-dependent verifier work (field mults, rough leading terms) for the FC-7 discussion
    if layout == "A":
        vpf = sum(x["t"] * x["K"] for x in st[:-1]) + (1 + sum(x["t"] for x in st)) * NS
    else:
        vpf = sum(x["t"] * (m + clog2(x["n"]) + mu + x["kap"] + (x["C"] or 0)) for x in st) + \
            (1 + sum(x["t"] for x in st)) * NS + t2 * K2
    pads_in_NS = st[-1]["kap"] + (st[-1]["C"] or 0 if layout in ("B", "R") else 0)
    return dict(S=S, l=l, st=st, K2=K2, n2=n2, t2=t2, kap2=kap2, NS=NS, total=sum(kap), reads=reads,
                explicit=explicit, oracle=oracle, length=oracle + explicit, rounds=rounds, coins=coins, vpf=vpf,
                pads_in_NS=pads_in_NS)


def budgeted(fn, N, **kw):
    for lam in range(101, 140):
        P = fn(N, lam, **kw)
        if P["total"] <= Fr(1, 1 << 100):
            P["lam"] = lam
            return P
    return None


def lg(x):
    return math.log2(x.numerator) - math.log2(x.denominator)


def show(tag, P, B0reads):
    if P is None:
        print("    %-26s INFEASIBLE (no lam_q <= 139 reaches 2^-100)" % tag)
        return None
    st = ", ".join("(%d,2^%d,%d)" % (x["K"], clog2(x["n"]), x["t"]) for x in P["st"])
    ratio = B0reads / P["reads"]
    print("    %-26s S=%d rounds=%d reads=%d explicit=%d N_S=%d oracle=%d |Pi|=%d sum=2^%.3f lam_q=%d ratio=%.1f"
          % (tag, P["S"], P["rounds"], P["reads"], P["explicit"], P["NS"], P["oracle"], P["length"], lg(P["total"]),
             P["lam"], ratio))
    print("    %-26s   stages (K,n,t)=%s ; W2: K2=%d n2=%d t2=%d" % ("", st, P["K2"], P["n2"], P["t2"]))
    return ratio


def b0_reads(N, lam):
    # B0 = Sigma_0 of the full-mask family (mu0 = 0, S = 1), SPEC sect. 12 convention
    P = full_mask(N, lam, exact=False, mu0=0, mu=0, Tmax=10 ** 12)
    return P


def main():
    ok_all = True
    print("=" * 110)
    print("PART 1: reproduce SPEC v2 sect. 13 Profile E' (full mask) and B0 with this script's own ledger code")
    spec_E = {16: (8119, 719, 1084111, -100.03, 101), 20: (10656, 740, 17337060, -100.78, 102),
              24: (13092, 760, 277383928, -100.11, 102)}
    spec_B0 = {16: 66353, 20: 1049417, 24: 16778054}
    B0 = {}
    for e in (16, 20, 24):
        N = 1 << e
        E = budgeted(full_mask, N)
        Bp = None
        for lam in range(101, 140):
            Bp = b0_reads(N, lam)
            if Bp["total"] <= Fr(1, 1 << 100):
                break
        B0[e] = Bp["reads"]
        r, x, L, s, lam = spec_E[e]
        same = (E["reads"], E["explicit"], E["length"], E["lam"]) == (r, x, L, lam) and abs(lg(E["total"]) - s) < 0.006
        ok_all &= same and Bp["reads"] == spec_B0[e]
        print("  N=2^%d: E' reads=%d explicit=%d |Pi|=%d sum=2^%.2f lam_q=%d  B0 reads=%d  -> matches SPEC: %s"
              % (e, E["reads"], E["explicit"], E["length"], lg(E["total"]), E["lam"], Bp["reads"],
                 same and Bp["reads"] == spec_B0[e]))
    print("=" * 110)
    print("PART 2: small-mask profiles (factor-1 ledger unless stated); FC-11: N_S<=512, E_tot<=1024, sum<=2^-100,")
    print("        reads ratio vs B0 >= 32 for N >= 2^20")
    fc = {}
    for e in (16, 20, 24):
        N = 1 << e
        print("  N = 2^%d   (B0 reads %d)" % (e, B0[e]))
        Efull = budgeted(full_mask, N)
        show("full mask E' (SPEC)", Efull, B0[e])
        Pd = budgeted(small_mask, N, layout="A", design_bug=True)
        show("SM-D (DESIGN table as is)", Pd, B0[e])
        for lay, name in (("A", "SM-A pad-first (DESIGN)"), ("B", "SM-B dense-pad, FC-7"),
                          ("R", "SM-R dense-pad, body rate L0")):
            for led in ("f1", "col"):
                P = budgeted(small_mask, N, layout=lay, ledger=led)
                tag = name + (" [col]" if led == "col" else "")
                r = show(tag, P, B0[e])
                if P is not None:
                    fc11 = P["NS"] <= 512 and P["explicit"] <= 1024 and P["total"] <= Fr(1, 1 << 100) and \
                        (e < 20 or r >= 32)
                    fc[(e, lay, led)] = fc11
                    print("    %-26s   FC-11: %s ; terminal N_S=%d of which %d are pad images (kap_{S-1}) ; "
                          "oracle/E' = %.3f ; V_pf ~ %d mults ; prover coins %d"
                          % ("", fc11, P["NS"], P["pads_in_NS"], P["oracle"] / Efull["oracle"], P["vpf"], P["coins"]))
                else:
                    fc[(e, lay, led)] = False
    ok_fc = all(fc[(e, lay, "f1")] for e in (16, 20, 24) for lay in ("A", "B", "R"))
    print("  FC-11 met numerically by SM-A/SM-B/SM-R under factor 1 at 2^16/2^20/2^24: %s" % ok_fc)
    ok_col = all(fc[(e, lay, "col")] for e in (16, 20, 24) for lay in ("A", "B"))
    print("  FC-11 met numerically by SM-A/SM-B under the per-column union bound at 2^16/2^20/2^24: %s" % ok_col)
    print("=" * 110)
    print("PART 3: DESIGN sect. 5 illustration check (N = 2^20)")
    P = budgeted(small_mask, 1 << 20, layout="A")
    Pd = budgeted(small_mask, 1 << 20, layout="A", design_bug=True)
    print("  DESIGN prints stages (65536,2^19,123),(4220,2^15,124),(402,2^11,138), reads ~7,200, oracle ~8,950,000")
    print("  as printed (K0 = L0, pads dropped): stages %s reads %d oracle %d"
          % ([(x["K"], x["t"]) for x in Pd["st"]], Pd["reads"], Pd["oracle"]))
    print("  with the DESIGN's own rule K0 = L0 + kap0:  stages %s reads %d oracle %d"
          % ([(x["K"], x["t"]) for x in P["st"]], P["reads"], P["oracle"]))
    print("  DESIGN's full-mask column quotes (65536,2^19,123) for E' stage 0; SPEC E' stage 0 is (131072,2^19,151)")
    print("=" * 110)
    print("PART 4: non-private reference (no pads, no masks, no blinders) -> ZK overhead of the level-0 oracle")
    for e in (16, 20, 24):
        N = 1 << e
        l = clog2(N)
        N1 = N - 64 + 3 * l + 1
        L0 = -(-N1 // 16)
        n_np = 1 << clog2(4 * L0)
        P = budgeted(small_mask, N, layout="B")
        R = budgeted(small_mask, N, layout="R")
        E = budgeted(full_mask, N)
        print("  N=2^%d: level-0 oracle cells: non-private 16*%d = %d ; small mask (rate<=1/4 incl. pads) %d (x%.2f) ;"
              " SM-R %d (x%.2f) ; full mask E' %d (x%.2f)"
              % (e, n_np, 16 * n_np, 16 * P["st"][0]["n"], P["st"][0]["n"] / n_np, 16 * R["st"][0]["n"],
                 R["st"][0]["n"] / n_np, 2 * 16 * E["st"][0]["n"], 2 * E["st"][0]["n"] / n_np))
    print("=" * 110)
    print("PART 5: admissible N range (smallest lam_q reaching 2^-100)")
    for e in range(24, 30):
        N = 1 << e
        for lay in ("A", "B"):
            for led in ("f1", "col"):
                try:
                    P = budgeted(small_mask, N, layout=lay, ledger=led)
                except AssertionError as ex:
                    print("  N=2^%d SM-%s %-4s: layout constraint fails (%s): the last level's body would be smaller "
                          "than kap; needs the pad block at a 2^r >= kap boundary or a larger terminal" % (e, lay, led, ex))
                    continue
                if P is None:
                    print("  N=2^%d SM-%s %-4s: infeasible" % (e, lay, led))
                else:
                    print("  N=2^%d SM-%s %-4s: feasible, lam_q=%d reads=%d N_S=%d sum=2^%.3f S=%d"
                          % (e, lay, led, P["lam"], P["reads"], P["NS"], lg(P["total"]), P["S"]))
    for e in range(25, 28):
        E = budgeted(full_mask, 1 << e)
        print("  N=2^%d full mask E' f1: %s" % (e, "infeasible" if E is None else
                                               "feasible lam_q=%d reads=%d" % (E["lam"], E["reads"])))
    print("SUMMARY: SPEC reproduction %s; FC-11 (factor 1) %s; FC-11 (column factor) %s"
          % ("OK" if ok_all else "MISMATCH", ok_fc, ok_col))
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
