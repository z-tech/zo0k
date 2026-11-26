"""G03 v3.3.1: admissible-N check for the Q4 profile rule (LAY-DP + SM-R) and amendment options.  [COMP]

BOUNDED (seconds; no full sweep).  Independent generator (pure integer arithmetic; shares no code with
g03_params.sm_profile, which is used only as a cross-check oracle).  It reproduces, on the grid p = 64,
N = 2^k (5 <= k <= 24), lambda_q in [101, 129]:
  * the reviewer's sweep (evidence/G06_review/scripts/smr_rule_sweep.out; existence at lambda_q = 101);
  * V04's kernel-checked grid (Bizook/Capstone/Work/V04.lean `grid`, `expectedAdm`; evidence/V04/CLOSURE.txt):
    admissible iff k in {16,20,24}, or k in {19,23} and lambda_q <= 104;
  * V04's cost table (lambda_q, S, rounds, reads, oracle, N_S, K2, sum kappa * 2^100) at 2^16/19/20/23/24 and the
    2^24 fallback shape;
and evaluates amendment options at the same sizes (indicative), and (v3.4) reproduces the SPEC v3.4 table: rule
'v34' (per-level mu_s <= log2(B_{s-1}/kappa_s), mu_0 = 4), lambda_q = least meeting 2^-100 under BOTH ledgers, at
N = 2^16..2^24, compared with g03_params.sm_budgeted_both as exact Fractions, plus an independent mirror of the
frozen interface predicates.  Every loop is bounded (lambda grid, mu in {4..1}, fixed points stop at n <= K or r = 0).
Rule (SPEC v3.3 section 2.2): m_s = 16, kappa_s = t_s (least fixed point from 1), relUDR r = floor((n-K)/2) (no shape if
r = 0), level-0 domain 4 B_0 (SM-R), levels >= 1 and W2 rate <= 1/4 incl. pads, stop at K_s <= 512, kappa_s <= B_s,
16 | B_{s-1}; lambda_q = least lambda in [101,129] with a shape and sum kappa <= 2^-100 under the mode's ledger.
Run:  python3 -I evidence/G03/checks/g03_admissible_sweep.py
"""
import math
import os
import random
import sys
from functools import lru_cache

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

FIELD_BITS = 128
LAM_MIN, LAM_MAX = 101, 129
TMAX = 512


def clog2(n):
    return (n - 1).bit_length() if n > 1 else 0


def ok_t(n, d, r, t, lam):
    """(1 - r/n)^t <= 2^-lam  <=>  (n-r)^t <= 2^(d t - lam)   (n = 2^d)."""
    e = d * t - lam
    return e >= 0 and pow(n - r, t) <= (1 << e)


@lru_cache(maxsize=None)
def min_t(d, r, lam):
    n = 1 << d
    if r <= 0:
        return None
    x = d - math.log2(n - r)
    t = max(1, math.ceil(lam / x)) if x > 0 else 1
    while not ok_t(n, d, r, t, lam):
        t += 1
    while t > 1 and ok_t(n, d, r, t - 1, lam):
        t -= 1
    return t


@lru_cache(maxsize=None)
def level(msg, nfixed_d, lam):
    """kappa fixed point for a code with `msg` non-pad coefficients; domain 2^nfixed_d if given, else rate <= 1/4
    including pads.  Returns (kappa, K, d, r, t) or None (no unique-decoding radius)."""
    kap = 1
    while True:
        K = msg + kap
        d = nfixed_d if nfixed_d is not None else clog2(4 * K)
        n = 1 << d
        if n <= K:
            return None
        r = (n - K) // 2
        t = min_t(d, r, lam)
        if t is None:
            return None
        if t <= kap:
            return (kap, K, d, r, t)
        kap = t


@lru_cache(maxsize=None)
def w2(summu, lam):
    kap = 1
    while True:
        K2 = kap + 4 + 2 * summu
        d2 = clog2(4 * K2)
        r2 = ((1 << d2) - K2) // 2
        t2 = min_t(d2, r2, lam)
        if t2 <= kap:
            return (kap, K2, d2, r2, t2)
        kap = t2


def shape(L, lam, rule="smr"):
    """rule: 'smr' (v3.3), 'v32' (archived level-0 rule), 'opt_mu' (per-level mu_s <= log2(B_{s-1}/kappa_s), incl.
    level 0 by fewer columns, level-0 message taken as 16 L cells, an upper bound on N1), 'opt_last' (mu_s = 4 except a
    reduced final level).  Returns list of levels (mu, B, kappa, C, K, d, r, t)."""
    m_full = 16
    stages = []
    if rule == "opt_mu":   # (level 0: fewer columns if needed; 'v34' keeps mu_0 = 4)
        for mu0 in (4, 3, 2, 1, 0):
            m0 = 1 << mu0
            Lm = -(-(16 * L) // m0)          # ceil(N1/m0) with N1 <= 16 L; conservative: use 16 L as N1 bound
            B0 = 1 << (Lm.bit_length() - 1)
            C0 = Lm - B0
            lv = level(B0 + C0, clog2(4 * B0), lam)
            if lv is not None and lv[0] <= B0:
                stages.append((mu0, B0, lv[0], C0, lv[1], lv[2], lv[3], lv[4]))
                break
        if not stages:
            return None
    else:
        B0 = 1 << (L.bit_length() - 1)
        C0 = L - B0
        lv = level(B0 + C0, clog2(4 * B0) if rule != "v32" else None, lam)
        if lv is None or lv[0] > B0:
            return None
        stages.append((4, B0, lv[0], C0, lv[1], lv[2], lv[3], lv[4]))
    while stages[-1][4] > TMAX:
        mu_p, Bp, kp, Cp, Kp = stages[-1][:5]
        if rule in ("opt_mu", "opt_last", "v34"):
            cand = []
            for mu in (4, 3, 2, 1):
                m = 1 << mu
                if Bp % m:
                    continue
                B = Bp // m
                C = -(-(Kp - Bp) // m)
                lv = level(B + C, None, lam)
                if lv is not None and lv[0] <= B:
                    cand.append((mu, B, lv[0], C, lv[1], lv[2], lv[3], lv[4]))
                if rule == "opt_last" and mu == 4 and cand:
                    break
            if not cand:
                return None
            if rule == "opt_last":
                # keep mu = 4 unless it fails; then the largest mu that works AND stops (final level)
                if cand[0][0] == 4:
                    stages.append(cand[0])
                    continue
                fin = [c for c in cand if c[4] <= TMAX]
                if not fin:
                    return None
                stages.append(fin[0])
                continue
            stages.append(cand[0])
            continue
        if Bp % m_full:
            return None
        B = Bp // m_full
        C = -(-(Kp - Bp) // m_full)
        lv = level(B + C, None, lam)
        if lv is None or lv[0] > B:
            return None
        stages.append((4, B, lv[0], C, lv[1], lv[2], lv[3], lv[4]))
    return stages


def budget_ok(stages, lam, ell, colfactor=False):
    """exact profile-ledger sum <= 2^-100; returns (ok, log2 total, extras)."""
    return budget_multi(stages, lam, (ell,), colfactor)[ell]


def budget_multi(stages, lam, ells, colfactor=False):
    """same, for several ell at once (only the front-end entries depend on ell); colfactor = G-4 fallback ledger."""
    summu = sum(s[0] for s in stages)
    kap2, K2, d2, r2, t2 = w2(summu, lam)
    S = len(stages)
    terms = []                                      # (numerator, exponent): numerator / 2^exponent
    for i, (mu, B, kap, C, K, d, r, t) in enumerate(stages):
        n = 1 << d
        for j in range(1, mu + 1):
            fac = ((1 << mu) >> j) if colfactor else 1
            terms.append((fac * n + 2, FIELD_BITS))
        if i < S - 1:
            terms.append((1, FIELD_BITS))
            terms.append((pow(n - r, t), d * t))
    last = stages[-1]
    terms.append(((1 << last[5]) + (1 << d2) + 1, FIELD_BITS))
    a = (pow((1 << last[5]) - last[6], last[7]), last[5] * last[7])
    b = (pow((1 << d2) - r2, t2), d2 * t2)
    terms.append(a if a[0] * (1 << b[1]) >= b[0] * (1 << a[1]) else b)
    E = max(max(e for _, e in terms), FIELD_BITS)
    base = sum(x << (E - e) for x, e in terms)
    out = {}
    for ell in ells:
        num = base + ((4 * ell + 5) << (E - FIELD_BITS))
        out[ell] = (num <= (1 << (E - 100)), math.log2(num) - E, (kap2, K2, d2, t2))
    return out


def exact_total(stages, lam, ell, colfactor=False):
    """the profile-ledger sum as an exact Fraction (for cross-checking g03_params)."""
    from fractions import Fraction
    summu = sum(s[0] for s in stages)
    kap2, K2, d2, r2, t2 = w2(summu, lam)
    S = len(stages)
    tot = Fraction(ell + 1 + 3 * ell + 2 + 2, 2 ** FIELD_BITS)
    for i, (mu, B, kap, C, K, d, r, t) in enumerate(stages):
        n = 1 << d
        for j in range(1, mu + 1):
            fac = ((1 << mu) >> j) if colfactor else 1
            tot += Fraction(fac * n + 2, 2 ** FIELD_BITS)
        if i < S - 1:
            tot += Fraction(1, 2 ** FIELD_BITS) + Fraction(pow(n - r, t), 2 ** (d * t))
    last = stages[-1]
    tot += Fraction((1 << last[5]) + (1 << d2) + 1, 2 ** FIELD_BITS)
    tot += max(Fraction(pow((1 << last[5]) - last[6], last[7]), 2 ** (last[5] * last[7])),
               Fraction(pow((1 << d2) - r2, t2), 2 ** (d2 * t2)))
    return tot


def mirror_ok(stages, w, N1, e=128):
    """independent mirror of the frozen interface's ShapeAdm + TerminalOK {} (reading (A), 512)."""
    kap2, K2, d2, t2 = w
    good = True
    for (mu, B, kap, C, K, d, r, t) in stages:
        good &= 1 <= d <= e - 1 and r > 0 and 2 * r + K <= (1 << d) and 1 <= t <= kap <= B and B & (B - 1) == 0
    good &= N1 <= (1 << stages[0][0]) * (stages[0][1] + stages[0][3])
    for a, b in zip(stages, stages[1:]):
        good &= (1 << b[0]) * b[1] == a[1] and a[2] + a[3] <= (1 << b[0]) * b[3]
    r2 = ((1 << d2) - K2) // 2
    good &= 1 <= d2 <= e - 1 and r2 > 0 and 2 * r2 + K2 <= (1 << d2) and 1 <= t2 <= kap2
    good &= stages[-1][4] <= 512
    return good


def profile(L, ell, rule="smr", colfactor=False):
    return profile_multi(L, (ell,), rule, colfactor)[0][ell]


def profile_multi(L, ells, rule="smr", colfactor=False):
    """least lambda in [101,129] with a shape and the budget met, per ell; also whether a shape exists at 101."""
    res = {e: None for e in ells}
    ex101 = False
    for lam in range(LAM_MIN, LAM_MAX + 1):
        st = shape(L, lam, rule)
        if st is None:
            continue
        if lam == LAM_MIN:
            ex101 = True
        bm = budget_multi(st, lam, [e for e in ells if res[e] is None], colfactor)
        for e, (ok, lg, w) in bm.items():
            if ok:
                res[e] = (lam, st, lg, w)
        if all(res[e] is not None for e in ells):
            break
    return res, ex101


def counts(st, w, ell):
    kap2, K2, d2, t2 = w
    summu = sum(s[0] for s in st)
    S = len(st)
    NS = st[-1][4]
    reads = 3 * ell + 3 + 2 * summu + sum((1 << s[0]) * s[7] for s in st) + 1 + NS + K2 + st[-1][7] + 2 * t2
    oracle = (1 << st[0][0]) * (1 << st[0][5]) + (1 << d2) + sum((1 << s[0]) * (1 << s[5]) for s in st[1:]) + \
        (1 << st[-1][5]) + (1 << d2)
    return dict(S=S, rounds=ell + 5 + summu + S, reads=reads, oracle=oracle, NS=NS, K2=K2)


def intervals(flags, lo):
    out, start = [], None
    for i, f in enumerate(flags):
        if f and start is None:
            start = i
        if not f and start is not None:
            out.append((lo + start, lo + i - 1))
            start = None
    if start is not None:
        out.append((lo + start, lo + len(flags) - 1))
    return out


def main():
    allok = True
    print("G03 v3.3.1 admissible-N sweep (LAY-DP + SM-R, Q4 rule of SPEC section 2.2).  [COMP] exact integers.")
    # ---- 1. cross-check against g03_params.sm_profile (the SPEC's generator) ----
    from g03_params import sm_profile, sm_budgeted
    rng = random.Random(20261120)
    samples = [(64, 2 ** e - 64) for e in (16, 17, 18, 19, 20, 21, 22, 23, 24)] + [(2 ** 24 - 2, 2), (1048575, 1)]
    samples += [(64, rng.randrange(2 ** 16, 2 ** 24 - 64)) for _ in range(8)]
    mism = 0
    for (p, q) in samples:
        ell = clog2(p + q)
        N1 = q + 3 * ell + 1
        L = -(-N1 // 16)
        for lam in (101, 102):
            a = sm_profile(p, q, 4, 512, lam, rule="dp", smr=True)
            b = shape(L, lam, "smr")
            if (a is None) != (b is None):
                mism += 1
                continue
            if a is not None:
                sa = [(s["mu"], s["B"], s["kappa"], s["C"], s["K"], s["n"], s["t"]) for s in a["stages"]]
                sb = [(s[0], s[1], s[2], s[3], s[4], 1 << s[5], s[7]) for s in b]
                ok, lg, _ = budget_ok(b, lam, ell)
                if sa != sb or ok != (a["total"] <= __import__("fractions").Fraction(1, 2 ** 100)):
                    mism += 1
        if ell in (16, 19, 20, 23, 24) and q == 2 ** ell - 64:
            P, lamP = sm_budgeted(p, q, 4, 512, rule="dp", smr=True)
            R = profile(L, ell, "smr")
            if (P is None) != (R is None) or (P is not None and (lamP != R[0] or P["reads"] != counts(R[1], R[3], ell)["reads"])):
                mism += 1
    print("  [%s] cross-check vs g03_params.sm_profile on %d circuits x lambda {101,102} (shapes and budget verdict) "
          "and sm_budgeted at the exhibited sizes: mismatches = %d" % ("PASS" if mism == 0 else "FAIL", len(samples), mism),
          flush=True)
    allok &= mism == 0

    # ---- 2. reviewer's sweep (G06_review/scripts/smr_rule_sweep.out): p = 64, N = 2^k, existence at lambda = 101 ----
    rev = {}
    rpath = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "G06_review", "scripts",
                         "smr_rule_sweep.out")
    try:
        for line in open(rpath, encoding="utf-8"):
            line = line.strip()
            if line.startswith("N=2^") and ("ok  S=" in line or "NO LAY-DP" in line):
                k = int(line[4:6])
                rev[k] = "ok  S=" in line
    except OSError:
        pass
    mine = {}
    for k in range(5, 25):
        p, q = 64, 2 ** k - 64
        ell = k
        L = -(-(q + 3 * ell + 1) // 16)
        mine[k] = shape(L, 101, "smr") is not None
    agree = rev and all(rev.get(k) == mine[k] for k in mine)
    print("  [%s] reviewer sweep reproduced (p = 64, N = 2^k, 5 <= k <= 24, shape exists at lambda = 101): "
          "admissible k = %s ; reviewer file parsed: %s" % ("PASS" if agree else "FAIL",
                                                           [k for k in mine if mine[k]], bool(rev)))
    allok &= bool(agree)

    # ---- 3. V04 grid (19 sizes x 29 lambda_q; plus k = 5): admissible iff expectedAdm ----
    def expected(k, lam):
        return k in (16, 20, 24) or (k in (19, 23) and lam <= 104)
    gmis = []
    for k in range(5, 25):
        L = -(-(2 ** k - 64 + 3 * k + 1) // 16)
        for lam in range(LAM_MIN, LAM_MAX + 1):
            ex = shape(L, lam, "smr") is not None
            if ex != expected(k, lam):
                gmis.append((k, lam))
    print("  [%s] V04 grid reproduced (p = 64, k = 5..24, lambda_q = 101..129, 580 cells): admissible iff k in "
          "{16,20,24} or (k in {19,23} and lambda_q <= 104); mismatches = %s" % ("PASS" if not gmis else "FAIL", gmis),
          flush=True)
    allok &= not gmis
    print("  (the same 19 x 29 grid through g03_params was cross-checked by V04: evidence/V04/smr_rule_crosscheck.out, "
          "crosscheck_diff.out empty; not rerun here, it is slow: O(t^2) Fraction powers at small N)", flush=True)

    # ---- 4. V04 cost table at the exhibited sizes (both modes) ----
    v04 = {  # (mode, k): (lam, S, rounds, reads, oracle, N_S, K2, (sum*2^100 bracket lo, hi) under the table's mode)
        ("f1", 16): (101, 2, 31, 5637, 299008, 403, 151), ("f1", 19): (102, 3, 39, 7312, 2396160, 262, 175),
        ("f1", 20): (102, 3, 40, 7678, 4755456, 403, 175), ("f1", 23): (102, 4, 48, 9288, 38047744, 262, 167),
        ("f1", 24): (102, 4, 49, 9654, 76058624, 403, 167), ("fb", 24): (103, 4, 49, 9757, 76058624, 405, 168)}
    vmis = []
    rows = []
    for k in (16, 19, 20, 23, 24):
        ell = k
        L = -(-(2 ** k - 64 + 3 * ell + 1) // 16)
        for mode, colf in (("f1", False), ("fb", True)):
            R = profile(L, ell, "smr", colf)
            c = counts(R[1], R[3], ell)
            got = (R[0], c["S"], c["rounds"], c["reads"], c["oracle"], c["NS"], c["K2"])
            if (mode, k) in v04 and got != v04[(mode, k)]:
                vmis.append((mode, k, got))
            # sum * 2^100 of this shape under both ledgers
            s1 = 2 ** (budget_ok(R[1], R[0], ell, False)[1] + 100)
            s2 = 2 ** (budget_ok(R[1], R[0], ell, True)[1] + 100)
            rows.append((k, mode, got, s1, s2))
    print("  [%s] V04 cost table reproduced (lambda_q, S, rounds, reads, oracle, N_S, K2): mismatches = %s"
          % ("PASS" if not vmis else "FAIL", vmis))
    allok &= not vmis
    for k, mode, got, s1, s2 in rows:
        lam, S, rounds, reads, oracle, NS, K2 = got
        print("      2^%d %-2s lambda_q=%d S=%d rounds=%d reads=%d oracle=%d N_S=%d K2=%d  sum*2^100: factor1 %.4f "
              "fallback %.4f  (A) %d (B) %d (C) %d" % (k, mode, lam, S, rounds, reads, oracle, NS, K2, s1, s2,
                                                     NS, 256 if NS > 300 else 128, NS + K2))

    # ---- 5. amendment options at p = 64, N = 2^k (indicative; no choice made) ----
    print("  amendment options at p = 64, N = 2^k (reads/levels S/lambda_q, factor 1; '-' = no admissible shape):")
    exh = (16, 19, 20, 23, 24)
    for rule, label in [("smr", "v3.3 rule as stated"),
                        ("opt_last", "(b) final partial fold: mu = 4, reduced mu only at the final level"),
                        ("opt_mu", "(a) per-level mu_s <= log2(B_{s-1}/kappa_s) (level 0: fewer columns)"),
                        ("exhib", "(c) restrict to exhibited: zero-fill to the next exhibited size"),
                        ("v32", "archived v3.2 level-0 rule (reference only)")]:
        row = []
        for k in range(5, 25):
            ell = k
            L = -(-(2 ** k - 64 + 3 * ell + 1) // 16)
            if rule == "exhib":
                kk = next((e for e in exh if e >= k), None)
                if kk is None:
                    row.append("2^%d:-" % k)
                    continue
                Lk = -(-(2 ** kk - 64 + 3 * kk + 1) // 16)
                Rk = profile(Lk, kk, "smr")
                ok, lg, w = budget_ok(Rk[1], Rk[0], ell)
                c = counts(Rk[1], w, ell)
                row.append("2^%d:%d/S%d/l%d%s" % (k, c["reads"], c["S"], Rk[0], "" if ok else "!"))
                continue
            R = profile(L, ell, rule)
            if R is None:
                row.append("2^%d:-" % k)
            else:
                c = counts(R[1], R[3], ell)
                row.append("2^%d:%d/S%d/l%d" % (k, c["reads"], c["S"], R[0]))
        print("    %-72s %s" % (label, " ".join(row)))
    # ---- 6. SPEC v3.4 table (rule 'v34' = per-level mu_s, mu_0 = 4; lambda_q per BOTH ledgers) vs g03_params ----
    from g03_params import sm_budgeted_both
    v34ok = True
    nos = []
    print("  SPEC v3.4 rule (per-level mu_s <= log2(B_{s-1}/kappa_s), lambda_q = least meeting 2^-100 under both "
          "ledgers), p = 64, N = 2^k:")
    for k in range(5, 25):
        ell = k
        N1 = 2 ** k - 64 + 3 * ell + 1
        L = -(-N1 // 16)
        R = profile(L, ell, "v34", True)          # column-union ledger (dominates factor 1)
        if R is None:
            nos.append(k)
            continue
        lam, st, lg, w = R
        tf = exact_total(st, lam, ell, False)
        tc = exact_total(st, lam, ell, True)
        c = counts(st, w, ell)
        Rb = profile(L, ell, "opt_last", True)
        same_b1 = Rb is not None and Rb[1] == st and Rb[0] == lam
        mir = mirror_ok(st, w, N1)
        if k >= 16:
            Pf, Pc, lamP = sm_budgeted_both(64, 2 ** k - 64)
            agree = Pf is not None and lamP == lam and Pf["total"] == tf and Pc["total"] == tc and \
                [(x["mu"], x["B"], x["kappa"], x["C"], x["K"], x["n"], x["t"]) for x in Pf["stages"]] == \
                [(x[0], x[1], x[2], x[3], x[4], 1 << x[5], x[7]) for x in st] and Pf["reads"] == c["reads"]
        else:
            agree = False
        v34ok &= agree and mir and tc <= __import__("fractions").Fraction(1, 2 ** 100) and same_b1
        print("    2^%d: lambda_q=%d S=%d rounds=%d reads=%d N_S=%d mus=%s sum*2^100 f1=%.6f cu=%.6f ; = g03_params "
              "(exact Fractions, shapes, reads): %s ; interface mirror: %s ; (b1) gives the same shape: %s"
              % (k, lam, c["S"], c["rounds"], c["reads"], c["NS"], [x[0] for x in st], float(tf * 2 ** 100),
                 float(tc * 2 ** 100), agree, mir, same_b1))
    print("  [%s] v3.4 table reproduced independently at N = 2^16..2^24 (both ledgers, exact); no shape under the v3.4 "
          "rule at k = %s" % ("PASS" if v34ok and all(k < 16 for k in nos) else "FAIL", nos), flush=True)
    allok &= v34ok and all(k < 16 for k in nos)

    print("SUMMARY: " + ("ALL SWEEP CHECKS PASSED" if allok else "FAILED"))
    return 0 if allok else 1


if __name__ == "__main__":
    sys.exit(main())
