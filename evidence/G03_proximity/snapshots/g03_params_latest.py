"""G03 parameter ledger: exact-rational evaluation of the SPEC section 11 admissibility predicate and
per-round knowledge errors for the proposed profiles.  Stdlib only.  Floating point is used ONLY for the
printed log2 approximations; every inequality is decided with fractions.Fraction.

Run:  python3 -I evidence/G03/checks/g03_params.py
This is evidence for G05/V04 planning, not a proof (V03/V04 must prove these with norm_num).
"""
from fractions import Fraction as Q
import math
import sys

FIELD = 2 ** 128


def clog2(n):
    k = 0
    while (1 << k) < n:
        k += 1
    return k


def profile(p, q, kappa1, t1, delta1, kappa2, t2, delta2, d1=None, d2=None, rate_den=4):
    lm = clog2(p + q)
    K1 = kappa1 + q + 3 * lm + 1
    K2 = kappa2 + 4
    if d1 is None:
        d1 = clog2(rate_den * K1)
    if d2 is None:
        d2 = clog2(rate_den * K2)
    n1, n2 = 2 ** d1, 2 ** d2
    dm1, dm2 = n1 - K1 + 1, n2 - K2 + 1
    adm = {
        "p+q>=2 (l_m>=1)": p + q >= 2,
        "1<=t1<=kappa1, 1<=t2<=kappa2": 1 <= t1 <= kappa1 and 1 <= t2 <= kappa2,
        "K1<=n1, K2<=n2": K1 <= n1 and K2 <= n2,
        "d1,d2<=127 (offset beta_d exists)": d1 <= 127 and d2 <= 127,
        "0<=delta_i": delta1 >= 0 and delta2 >= 0,
        "3*delta1*n1 < n1-K1+1 (z-lean Z6, l=2)": 3 * delta1 * n1 < dm1,
        "3*delta2*n2 < n2-K2+1": 3 * delta2 * n2 < dm2,
    }
    # FROZEN ledger term (SPEC 9.4): eps_mca_i := n_i/|F|.  It upper-bounds BOTH admissible library
    # instantiations under the frozen radius 3*delta*n < d:  z-lean MCA_unique_decoding_bound gives
    # (max(n delta,1)+1)/|F| <= n/|F| (n >= 2, delta <= 1/3), ArkLib rs_mcaError_le_of_le_relUDR gives n/|F|.
    eps_mca1 = Q(n1, FIELD)
    eps_mca2 = Q(n2, FIELD)
    zl1 = (max(n1 * delta1, Q(1)) + 1) / FIELD
    zl2 = (max(n2 * delta2, Q(1)) + 1) / FIELD
    adm["z-lean term <= frozen term (code1, code2)"] = zl1 <= eps_mca1 and zl2 <= eps_mca2
    adm["0<delta_i (ArkLib relUDR premise)"] = delta1 > 0 and delta2 > 0
    adm["delta_i <= relUDR_i = (d_i-1)/(2 n_i)"] = delta1 <= Q(dm1 - 1, 2 * n1) and delta2 <= Q(dm2 - 1, 2 * n2)
    kap = []
    kap.append(("tau (row point)", Q(lm, FIELD)))
    kap.append(("eps (mask combination)", Q(1, FIELD)))
    for j in range(1, lm + 1):
        kap.append(("alpha_%d (sumcheck round)" % j, Q(3, FIELD)))
    kap.append(("lambda (gadget)", Q(2, FIELD)))
    kap.append(("eta (batch)", Q(2, FIELD)))
    kap.append(("gamma (blinder line, 2 codes)", Q(1, FIELD) + eps_mca1 + eps_mca2))
    spot = max((1 - delta1) ** t1, (1 - delta2) ** t2)
    kap.append(("S1,S2 (spot checks)", spot))
    total = sum(e for _, e in kap)
    lens = n1 + 1 + 3 * lm + n2 + 2 + (n1 + n2 + 1) + (K1 + K2)
    reads_max = t1 + 1 + 3 * lm + t2 + 2 + (1 + t1 + t2) + (K1 + K2)
    return dict(p=p, q=q, lm=lm, K1=K1, K2=K2, d1=d1, d2=d2, n1=n1, n2=n2, adm=adm, kap=kap,
                total=total, rounds=lm + 6, lens=lens, reads=reads_max)


def show(name, P, budget):
    print("=" * 100)
    print(name)
    print("  p=%d q=%d  l_m=%d rounds=%d | code1: K1=%d n1=2^%d=%d | code2: K2=%d n2=2^%d=%d"
          % (P["p"], P["q"], P["lm"], P["rounds"], P["K1"], P["d1"], P["n1"], P["K2"], P["d2"], P["n2"]))
    ok = True
    for k, v in P["adm"].items():
        print("    admissible: %-45s %s" % (k, v))
        ok &= v
    for lab, e in P["kap"]:
        print("    kappa %-34s = %s  (~2^%.2f)" % (lab, short(e), math.log2(e) if e else float("-inf")))
    print("    SUM kappa ~ 2^%.3f ; budget %s ; SUM <= budget < 1: %s" % (
        math.log2(P["total"]), short(budget), P["total"] <= budget < 1))
    print("    total proof cells (sum len) = %d ; max distinct reads = %d" % (P["lens"], P["reads"]))
    return ok and P["total"] <= budget < 1


def short(x):
    s = str(x)
    return s if len(s) < 40 else ("%s...(%d digits)/..." % (s[:12], len(s)))


def reludr_delta(n, K):
    """frozen radius family: largest integer-position radius with 2*delta*n <= d-1 = n-K."""
    return Q((n - K) // 2, n)


def min_t(delta, lam):
    t = 1
    while (1 - delta) ** t > Q(1, 2 ** lam):
        t += 1
    return t


def rcs_profile(p, q, mu0, mu, Tmax, lam, rate_inv=4, pow2=False, exact=False):
    """SPEC section 12 formulas for B[Sigma]: level 0 = m0=2^mu0 interleaved columns with pad-first
    kappa0=t0 pads; later stages fold 2^mu columns (unpadded, zero-padded reshape); stop when the column
    dimension <= Tmax; terminal sent in the clear; W2 mini-terminal (B0 style).  mu0=0 and Tmax=inf gives B0."""
    lm = clog2(p + q)
    N1 = q + 3 * lm + 1
    m0 = 2 ** mu0
    kap0 = 1
    while True:
        L0 = -(-N1 // m0)
        K0 = L0 + kap0
        if exact:  # E-pow2 exact reshape: K0 = m1 * 2^a (message region enlarged with zero slack cells)
            K0 = 2 ** mu * 2 ** clog2(-(-K0 // 2 ** mu))
            L0 = K0 - kap0
        n0 = 2 ** clog2(rate_inv * K0)
        d0 = reludr_delta(n0, K0)
        t0 = min_t(d0, lam)
        if t0 <= kap0:  # admissibility needs t0 <= kappa0 (monotone iteration; no oscillation)
            break
        kap0 = t0
    stages = [dict(m=m0, mu=mu0, K=K0, n=n0, delta=d0, t=t0, kappa=kap0)]
    while stages[-1]["K"] > Tmax:
        K = -(-stages[-1]["K"] // 2 ** mu)
        if pow2:  # FC-7 verifier tensor shortcut needs power-of-two column dimensions for s >= 1
            K = 2 ** clog2(K)
        n = 2 ** clog2(rate_inv * K)
        dl = reludr_delta(n, K)
        stages.append(dict(m=2 ** mu, mu=mu, K=K, n=n, delta=dl, t=min_t(dl, lam)))
    kap2 = 1
    while True:
        K2 = kap2 + 4
        n2 = 2 ** clog2(rate_inv * K2)
        d2 = reludr_delta(n2, K2)
        t2 = min_t(d2, lam)
        if t2 <= kap2:
            break
        kap2 = t2
    S = len(stages)
    NS = stages[-1]["K"]
    kap = [Q(lm, FIELD), Q(1, FIELD)] + [Q(3, FIELD)] * lm + [Q(2, FIELD), Q(2, FIELD)]
    kap.append(Q(1 + n0 + n2, FIELD))
    for s, st in enumerate(stages):
        kap += [Q(st["n"] + 2, FIELD)] * st["mu"]
        if s < S - 1:
            kap.append(Q(1, FIELD) + (1 - st["delta"]) ** st["t"])
    kap.append(max((1 - stages[-1]["delta"]) ** stages[-1]["t"], (1 - d2) ** t2))
    sum_mu = sum(st["mu"] for st in stages)
    length = (m0 * n0 + 1 + 3 * lm + n2 + 2 + (m0 * n0 + n2 + 1) + K2 + 2 * sum_mu
              + sum(st["m"] * st["n"] for st in stages[1:]) + NS)
    reads = (1 + 3 * lm + 2 + 1 + K2 + 2 * sum_mu + NS + 2 * m0 * t0
             + sum(st["m"] * st["t"] for st in stages[1:]) + 2 * t2)
    rounds = lm + 5 + sum(st["mu"] + 1 for st in stages)
    assert rounds == len(kap)
    return dict(lm=lm, N1=N1, stages=stages, K2=K2, n2=n2, t2=t2, kappa2=kap2, S=S, NS=NS, kap=kap, total=sum(kap),
                length=length, reads=reads, rounds=rounds)


def rcs_budgeted(p, q, mu0, mu, Tmax, bits=100, pow2=False, exact=False):
    for lam in range(bits + 1, bits + 12):
        P = rcs_profile(p, q, mu0, mu, Tmax, lam, pow2=pow2, exact=exact)
        if P["total"] <= Q(1, 2 ** bits):
            return P, lam
    raise RuntimeError("no budget")


def part_rcs():
    print("=" * 100)
    print("PART E: efficient schedule family B[Sigma] (SPEC 6/12) vs the B0 instance, GF(2^128), p=64,")
    print("        relUDR radius, rate <= 1/4, kappa_i = t_i, per-round query target lam_q (least >= 101 with sum <= 2^-100)")
    ok = True
    for e in (16, 20, 24):
        p, q = 64, 2 ** e - 64
        E, lamE = rcs_budgeted(p, q, 4, 4, 512)
        B, lamB = rcs_budgeted(p, q, 0, 0, 10 ** 12)
        print("  N=2^%d: B0 instance: rounds=%d reads=%d proof=%d (2^%.2f) terminal=%d sum=2^%.2f (lam_q=%d)"
              % (e, B["rounds"], B["reads"], B["length"], math.log2(B["length"]), B["NS"], math.log2(B["total"]), lamB))
        print("          Sigma(16,16,..;T<=512): S=%d rounds=%d reads=%d proof=%d (2^%.2f) terminal=%d sum=2^%.2f (lam_q=%d)"
              % (E["S"], E["rounds"], E["reads"], E["length"], math.log2(E["length"]), E["NS"], math.log2(E["total"]), lamE))
        for s, st in enumerate(E["stages"]):
            print("            stage %d: m=%d K=%d n=2^%d delta=%s (~%.4f) t=%d"
                  % (s, st["m"], st["K"], clog2(st["n"]), st["delta"], float(st["delta"]), st["t"]))
        print("            kappa0=%d ; W2: K2=%d n2=%d t2=%d kappa2=%d ; read ratio B0/Sigma = %.1f"
              % (E["stages"][0]["kappa"], E["K2"], E["n2"], E["t2"], E["kappa2"], B["reads"] / E["reads"]))
        ok &= E["total"] <= Q(1, 2 ** 100) and E["NS"] <= 512 and (e < 20 or B["reads"] >= 32 * E["reads"])
    print("  E00 FC-11 (proposed) satisfied by Sigma(16,16,..;T<=512) for N >= 2^20: %s" % ok)
    print("  Profile E'zp (power-of-two K_s for s>=1 but ZERO-PADDED level-0 reshape; superseded: the tensor")
    print("               shortcut is not exact at the 0->1 switch):")
    ok2 = True
    for e in (16, 20, 24):
        p, q = 64, 2 ** e - 64
        E, lamE = rcs_budgeted(p, q, 4, 4, 512, pow2=True)
        B, lamB = rcs_budgeted(p, q, 0, 0, 10 ** 12)
        Etot = 3 * E["lm"] + 4 + 2 * sum(st["mu"] for st in E["stages"]) + E["NS"] + E["K2"]
        print("  N=2^%d: S=%d rounds=%d reads=%d explicit=%d proof=%d (2^%.2f) terminal=%d sum=2^%.2f (lam_q=%d) "
              "stages(K,n,t)=%s ratio=%.1f"
              % (e, E["S"], E["rounds"], E["reads"], Etot, E["length"], math.log2(E["length"]), E["NS"],
                 math.log2(E["total"]), lamE, [(st["K"], "2^%d" % clog2(st["n"]), st["t"]) for st in E["stages"]],
                 B["reads"] / E["reads"]))
        ok2 &= E["total"] <= Q(1, 2 ** 100) and E["NS"] <= 512 and Etot <= 1024 and (e < 20 or B["reads"] >= 32 * E["reads"])
    print("  E00 FC-11 (proposed, incl. E_tot <= 1024) satisfied by Profile E'zp: %s" % ok2)
    print("  Profile E' (PROPOSED; E-pow2 with EXACT reshape K_s = m_{s+1} 2^a at every switch, incl. level 0 -> 1;")
    print("               the FC-7 tensor shortcut is then exact at every level, regression R7):")
    ok3 = True
    for e in (16, 20, 24):
        p, q = 64, 2 ** e - 64
        E, lamE = rcs_budgeted(p, q, 4, 4, 512, pow2=True, exact=True)
        B, lamB = rcs_budgeted(p, q, 0, 0, 10 ** 12)
        Etot = 3 * E["lm"] + 4 + 2 * sum(st["mu"] for st in E["stages"]) + E["NS"] + E["K2"]
        for s_ in range(E["S"] - 1):
            assert E["stages"][s_]["K"] == E["stages"][s_ + 1]["m"] * E["stages"][s_ + 1]["K"], "exact reshape"
        print("  N=2^%d: S=%d rounds=%d reads=%d explicit=%d proof=%d (2^%.2f) terminal=%d sum=2^%.2f (lam_q=%d) "
              "stages(K,n,t)=%s ratio=%.1f"
              % (e, E["S"], E["rounds"], E["reads"], Etot, E["length"], math.log2(E["length"]), E["NS"],
                 math.log2(E["total"]), lamE, [(st["K"], "2^%d" % clog2(st["n"]), st["t"]) for st in E["stages"]],
                 B["reads"] / E["reads"]))
        ok3 &= E["total"] <= Q(1, 2 ** 100) and E["NS"] <= 512 and Etot <= 1024 and (e < 20 or B["reads"] >= 32 * E["reads"])
    print("  E00 FC-11 (proposed) satisfied by Profile E': %s" % ok3)
    return ok and ok2 and ok3


def main():
    allok = True
    d = Q(6, 25)
    budget = Q(1, 2 ** 100)
    # Profile M (main family, worst case shown at the top of the family): q <= 2^20, l_m <= 21
    for (p, q) in [(2, 0), (1, 1), (1 + 1000, 2 ** 20 - 2000), (2 ** 20, 2 ** 20)]:
        P = profile(p, q, 256, 256, d, 256, 256, d)
        allok &= show("Profile M (kappa=t=256, delta=6/25, rate<=1/4): p=%d q=%d" % (p, q), P, budget)
    # Profile T (tiny test profile with nonnegligible but < 1 budget, for executable regression tests)
    P = profile(2, 3, 8, 8, Q(1, 5), 8, 8, Q(1, 5))
    allok &= show("Profile T (tiny; budget 1/2; NOT a security profile)", P, Q(1, 2))
    # Out-of-family illustration (rejected by the admissibility predicate): delta too large for Z6
    P = profile(2, 3, 256, 256, Q(1, 3), 256, 256, Q(1, 3))
    rej = not all(P["adm"].values())
    print("=" * 100)
    print("Rejected illustration: delta=1/3 at rate 1/4 violates 3*delta*n < n-K+1: rejected=%s" % rej)
    allok &= rej
    allok &= part_rcs()
    print("SUMMARY: " + ("ALL PROFILE CHECKS PASSED" if allok else "FAILED"))
    return 0 if allok else 1


if __name__ == "__main__":
    sys.exit(main())
