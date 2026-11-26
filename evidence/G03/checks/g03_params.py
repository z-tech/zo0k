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
    """least t >= 1 with (1-delta)^t <= 2^-lam; None if delta <= 0 (no unique-decoding radius: no t exists).
    v3.3.1 fix: the loop previously never terminated at delta = 0 (e.g. SM-R at N = 2^12, lambda_q = 106)."""
    if delta <= 0:
        return None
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


def sm_profile(p, q, mu, Tmax, lam, rate_inv=4, rule="pow2", colfactor=False, smr=False):
    """small-mask family B^sm[Sigma] (exact rationals).
    rule 'dp' (SPEC v3.2 PROPOSED layout; G03_smallmask_review section 4.4, exact-reshape + dense-pad):
      every level's column = (body B_s | kappa_s fresh pads | carried C_s), pads at the aligned high block
      [B_s, B_s + kappa_s), kappa_s <= B_s, B_s a power of two;
      level 0: B_0 = largest power of two <= ceil(N1/m0), C_0 = ceil(max(0, N1 - m0 B_0)/m0) (message overflow);
      level s >= 1: B_s = B_{s-1}/m_s (exact body reshape), C_s = ceil((K_{s-1} - B_{s-1})/m_s) (pad images and
      carried cells of the level below), K_s = B_s + kappa_s + C_s.
      smr=True: 'SM-R' (G03_smallmask_review 4.3): level-0 domain sized by the body only, n0 = 2^ceil(log2(4 B_0));
      the kappa_0 pads (and any overflow) push the level-0 rate slightly above 1/4.
    rule 'pow2' (SPEC v3 layout, archived variant): level 0 pad-first, K0 = kappa0 + ceil(N1/m0); level s >= 1
      message region a_s = 2^ceil(log2 ceil(K_{s-1}/m)), aligned high pad block, K_s = a_s + kappa_s.
    rule 'flat' (DESIGN default pad-first, no verifier shortcut; fails E00 FC-7): a_s = ceil(K_{s-1}/m).
    kappa_s >= t_s at every level (fixed point); stop at the first stage with K_s <= Tmax (every u_a cell counts).
    W2: K2 = kappa2 + 4 + 2*sum(mu_s), kappa2 >= t2.
    ledger (profile column of SPEC 8.3): front (l,1,3^l,2,2)/|F|; fold (s,j): (factor*n_s + 2)/|F| with factor = 1,
    or m_s/2^j (fallback); switch s < S-1: (1-delta_s)^t_s + 1/|F|; gamma: (n_{S-1} + n2 + 1)/|F|; terminal: max
    of the two spot checks.  Returns None if the dp layout constraint kappa_s <= B_s fails."""
    lm = clog2(p + q)
    N1 = q + 3 * lm + 1
    m = 2 ** mu

    def level(msg, mu_s, nsize=None):
        kap = 1
        while True:
            K = msg + kap
            n = 2 ** clog2(rate_inv * (K if nsize is None else nsize))
            if n <= K:
                return None
            d = reludr_delta(n, K)
            t = min_t(d, lam)
            if t is None:
                return None
            if t <= kap:
                return dict(m=2 ** mu_s, mu=mu_s, a=msg, kappa=kap, K=K, n=n, delta=d, t=t)
            kap = t

    if rule in ("dp", "dpmu"):
        if rule == "dpmu":
            smr = True
        L0msg = -(-N1 // m)
        B0 = 2 ** (L0msg.bit_length() - 1)
        C0 = -(-max(0, N1 - m * B0) // m)
        st0 = level(B0 + C0, mu, B0 if smr else None)
        if st0 is None or st0["kappa"] > B0:
            return None
        st0.update(B=B0, C=C0)
        stages = [st0]
        while stages[-1]["K"] > Tmax:
            prev = stages[-1]
            chosen = None
            # 'dp': mu_s = mu at every level; 'dpmu' (SPEC v3.4 rule): the largest mu_s <= mu with kappa_s <= B_s
            for mu_s in ((mu,) if rule == "dp" else range(mu, 0, -1)):
                m_s = 2 ** mu_s
                if prev["B"] % m_s:
                    continue
                B = prev["B"] // m_s
                C = -(-(prev["K"] - prev["B"]) // m_s)
                L = level(B + C, mu_s)
                if L is None or L["kappa"] > B:
                    continue
                L.update(B=B, C=C)
                chosen = L
                break
            if chosen is None:
                return None
            stages.append(chosen)
        return _sm_finish(lm, stages, lam, rate_inv, colfactor)

    stages = [level(-(-N1 // m), mu)]
    while stages[-1]["K"] > Tmax:
        prevK = stages[-1]["K"]
        a = -(-prevK // m)
        if rule == "pow2":
            a = 2 ** clog2(a)
            L = level(a, mu)
            while L["kappa"] > a:          # aligned high pad block needs kappa_s <= a_s: enlarge the region
                a = 2 ** clog2(L["kappa"])
                L = level(a, mu)
            mu_s = clog2(-(-prevK // a))   # fewest columns that hold the previous vector
            L = level(a, mu_s)
            assert L["kappa"] <= a and L["m"] * a >= prevK
        else:
            L = level(a, mu)
        stages.append(L)
    return _sm_finish(lm, stages, lam, rate_inv, colfactor)


def _sm_finish(lm, stages, lam, rate_inv, colfactor):
    S = len(stages)
    sum_mu = sum(st["mu"] for st in stages)
    kap2 = 1
    while True:
        K2 = kap2 + 4 + 2 * sum_mu
        n2 = 2 ** clog2(rate_inv * K2)
        d2 = reludr_delta(n2, K2)
        t2 = min_t(d2, lam)
        if t2 <= kap2:
            break
        kap2 = t2
    kap = [Q(lm, FIELD), Q(1, FIELD)] + [Q(3, FIELD)] * lm + [Q(2, FIELD), Q(2, FIELD)]
    for s_, st in enumerate(stages):
        for j in range(1, st["mu"] + 1):
            fac = (st["m"] // 2 ** j) if colfactor else 1
            kap.append(Q(fac * st["n"] + 2, FIELD))
        if s_ < S - 1:
            kap.append(Q(1, FIELD) + (1 - st["delta"]) ** st["t"])
    last = stages[-1]
    kap.append(Q(last["n"] + n2 + 1, FIELD))
    kap.append(max((1 - last["delta"]) ** last["t"], (1 - d2) ** t2))
    NS = last["K"]
    oracle = stages[0]["m"] * stages[0]["n"] + n2 + sum(st["m"] * st["n"] for st in stages[1:]) + last["n"] + n2
    msgs = 3 * lm + 3 + 2 * sum_mu + 1 + NS + K2
    reads = 3 * lm + 3 + 2 * sum_mu + sum(st["m"] * st["t"] for st in stages) + 1 + NS + K2 + last["t"] + 2 * t2
    rounds = lm + 5 + sum_mu + S
    assert rounds == len(kap)
    explicit = 3 * lm + 3 + 2 * sum_mu + 1 + NS + K2
    coins_p = 3 * lm + 3 + sum(st["m"] * st["kappa"] + 2 * st["mu"] for st in stages) + kap2 + NS + K2
    return dict(lm=lm, stages=stages, S=S, NS=NS, K2=K2, n2=n2, t2=t2, kap2=kap2, kap=kap, total=sum(kap),
                length=oracle + msgs, oracle=oracle, reads=reads, rounds=rounds, explicit=explicit, coins=coins_p)


def sm_budgeted_both(p, q, mu=4, Tmax=512, bits=100, rule="dpmu"):
    """SPEC v3.4 lambda_q selection: the least lambda_q in [101, 129] such that a shape exists and the profile ledger
    meets 2^-bits under BOTH G-4 ledgers (factor 1 and column union; the latter dominates).  Returns (P_factor1,
    P_columnunion, lambda_q) for the same shape, or (None, None, None).  Every loop is bounded (lambda grid; mu_s in
    {4,3,2,1}; kappa fixed points stop at n <= K, radius 0, or t <= kappa)."""
    for lam in range(bits + 1, bits + 30):
        Pc = sm_profile(p, q, mu, Tmax, lam, rule=rule, colfactor=True)
        if Pc is not None and Pc["total"] <= Q(1, 2 ** bits):
            Pf = sm_profile(p, q, mu, Tmax, lam, rule=rule, colfactor=False)
            assert Pf["total"] <= Pc["total"]
            return Pf, Pc, lam
    return None, None, None


def bracket6(x):
    """exact rational x -> (floor, ceil) at 6 decimals, as strings"""
    lo = (x * 10 ** 6).numerator // (x * 10 ** 6).denominator
    hi = lo if Q(lo, 10 ** 6) == x else lo + 1
    return "%d.%06d" % divmod(lo, 10 ** 6), "%d.%06d" % divmod(hi, 10 ** 6)


def interface_mirror_ok(P, N1, e=128):
    """Python mirror of the frozen Bizook/Capstone/Interfaces.lean numeric predicates (ShapeAdm + default TerminalOK)."""
    def code_adm(d, K, rad):
        return 1 <= d and d + 1 <= e and 0 < rad and 2 * rad + K <= 2 ** d
    st = P["stages"]
    ok = True
    for x in st:
        d = clog2(x["n"])
        rad = (x["n"] - x["K"]) // 2
        ok &= code_adm(d, x["K"], rad) and 1 <= x["t"] <= x["kappa"] and x["B"] & (x["B"] - 1) == 0 \
            and x["B"] <= 2 ** d and 1 <= x["kappa"] <= x["B"]
    ok &= N1 <= st[0]["m"] * (st[0]["B"] + st[0]["C"])
    for a, b in zip(st, st[1:]):
        ok &= b["m"] * b["B"] == a["B"] and a["kappa"] + a["C"] <= b["m"] * b["C"]
    d2 = clog2(P["n2"])
    ok &= code_adm(d2, P["K2"], (P["n2"] - P["K2"]) // 2) and 1 <= P["t2"] <= P["kap2"]
    ok &= P["NS"] <= 512                    # TerminalOK {} = reading (A), bound 512 (user decision)
    return ok


def part_sm_v34():
    """SPEC v3.4 profile table: N = 2^k, k = 16..24, p = 64; rule 'dpmu'; lambda_q per both ledgers."""
    print("=" * 100)
    print("PART SM v3.4: per-level mu_s rule ('dpmu': at each switch the largest mu_s <= 4 with kappa_s <= B_s), LAY-DP, SM-R")
    print("         level 0, Q4 reading (A) (stop at K_s <= 512; terminal = u_a), lambda_q = least in [101,129] meeting 2^-100")
    print("         under BOTH ledgers (factor 1 and column union).  p = 64, N = 2^k, 16 <= k <= 24.  [COMP] exact rationals.")
    ok = True
    for k in range(16, 25):
        p, q = 64, 2 ** k - 64
        lm = clog2(p + q)
        N1 = q + 3 * lm + 1
        Pf, Pc, lam = sm_budgeted_both(p, q)
        if Pf is None:
            print("    N=2^%d: NO shape meets 2^-100 under both ledgers for lambda_q <= 129" % k)
            ok = False
            continue
        B, _ = rcs_budgeted(p, q, 0, 0, 10 ** 12)
        st = Pf["stages"]
        salts = sum(x["t"] for x in st) + st[-1]["t"] + 2 * Pf["t2"]
        vpf = vpf_estimate(Pf)
        f1lo, f1hi = bracket6(Pf["total"] * 2 ** 100)
        culo, cuhi = bracket6(Pc["total"] * 2 ** 100)
        mir = interface_mirror_ok(Pf, N1)
        ok &= mir and Pf["NS"] <= 512 and Pc["total"] <= Q(1, 2 ** 100)
        print("    N=2^%d lambda_q=%d S=%d rounds=%d reads=%d explicit=%d N_S=u_a=%d (<=512: %s) K2=%d oracle=%d proof=%d "
              "coins=%d salts=%d V_pf~%d reads_vs_B0=x%.1f"
              % (k, lam, Pf["S"], Pf["rounds"], Pf["reads"], Pf["explicit"], Pf["NS"], Pf["NS"] <= 512, Pf["K2"],
                 Pf["oracle"], Pf["length"], Pf["coins"], salts, vpf, B["reads"] / Pf["reads"]))
        print("           sum*2^100: factor1 [%s, %s] (margin %.3f bits) ; column-union [%s, %s] (margin %.3f bits) ; "
              "interface mirror (ShapeAdm, TerminalOK A/512): %s"
              % (f1lo, f1hi, -math.log2(Pf["total"]) - 100, culo, cuhi, -math.log2(Pc["total"]) - 100, mir))
        print("           levels (mu, m, B, kappa, C, K, d, rad, t): %s"
              % [(x["mu"], x["m"], x["B"], x["kappa"], x["C"], x["K"], clog2(x["n"]), (x["n"] - x["K"]) // 2, x["t"])
                 for x in st])
        print("           W2 (kappa2, K2, d2, rad2, t2) = (%d, %d, %d, %d, %d) ; level-0 rate K0/n0 = %d/%d"
              % (Pf["kap2"], Pf["K2"], clog2(Pf["n2"]), (Pf["n2"] - Pf["K2"]) // 2, Pf["t2"], st[0]["K"], st[0]["n"]))
        lvl0 = st[0]["m"] * st[0]["n"]
        grow = sum(x["m"] * (x["n"] - 2 ** clog2(4 * (x["B"] + x["C"]))) for x in st[1:])
        zk = 2 * Pf["n2"] + st[-1]["n"]
        print("           overhead: level-0 oracle %d = m0*4*B0 x%.2f ; fresh-pad domain growth at levels >= 1: %d cells "
              "(%.3f%% of oracle) ; ZK-only oracles W2+G2+G_a: %d cells (%.4f%%) ; total ZK oracle overhead %.3f%%"
              % (lvl0, lvl0 / (st[0]["m"] * 4 * st[0]["B"]), grow, 100.0 * grow / Pf["oracle"], zk,
                 100.0 * zk / Pf["oracle"], 100.0 * (grow + zk) / Pf["oracle"]))
    # the v3.4 rule reproduces the v3.3.1 exhibited shapes (2^24: the lambda_q = 103 fallback shape)
    same = True
    for k, lam_old in ((16, 101), (19, 102), (20, 102), (23, 102), (24, 103)):
        p, q = 64, 2 ** k - 64
        a = sm_profile(p, q, 4, 512, lam_old, rule="dp", smr=True)
        b = sm_budgeted_both(p, q)[0]
        same &= a is not None and b is not None and a["stages"] == b["stages"] and a["K2"] == b["K2"]
    print("  v3.4 rule = v3.3.1 exhibited shapes at 2^16/19/20/23 and the 2^24 lambda_q=103 shape: %s" % same)
    ok &= same
    print("  SPEC v3.4 table: one shape per N = 2^16..2^24 meeting 2^-100 under both ledgers, N_S <= 512, interface "
          "mirror: %s" % ok)
    return ok


def sm_budgeted(p, q, mu, Tmax, bits=100, **kw):
    for lam in range(bits + 1, bits + 30):
        P = sm_profile(p, q, mu, Tmax, lam, **kw)
        if P is not None and P["total"] <= Q(1, 2 ** bits):
            return P, lam
    return None, None


def vpf_estimate(P):
    """leading-term proof-dependent verifier multiplications for LAY-DP (G03_smallmask_review section 4.3 formula,
    recomputed): sum_s t_s (m_s + d_s + mu_s + kappa_s + C_s) + (1 + sum_s t_s) N_S + t2 K2."""
    st = P["stages"]
    return sum(x["t"] * (x["m"] + clog2(x["n"]) + x["mu"] + x["kappa"] + x["C"]) for x in st) + \
        (1 + sum(x["t"] for x in st)) * P["NS"] + P["t2"] * P["K2"]


def part_sm():
    print("=" * 100)
    print("PART SM: SPEC v3.3 small-mask B^sm[Sigma], GF(2^128), p = 64, relUDR radii, m = 16 per level, LAY-DP,")
    print("         PROPOSED level-0 rule SM-R (user decision): n0 = 2^ceil(log2(4 B_0)) (unpadded body); levels >= 1 and")
    print("         W2: rate <= 1/4 including pads; stop at K_s <= 512 (all u_a cells counted); kappa_s >= t_s at every")
    print("         level; least lam_q >= 101 with sum kappa <= 2^-100.  B0 reference at the same convention.  [COMP] exact.")
    ok = True
    rows = {}
    variants = [("dp", True, "PROPOSED v3.3: LAY-DP + SM-R (level-0 domain sized by the unpadded body B_0)"),
                ("dp", False, "ARCHIVED v3.2 rule: LAY-DP, rate <= 1/4 including pads at level 0"),
                ("pow2", False, "ARCHIVED v3 layout: pad-first level 0, pow2 message regions"),
                ("flat", False, "DESIGN default pad-first (comparison only; fails E00 FC-7)")]
    for rule, smr, label in variants:
        for colf in (False, True):
            print("  -- %s; MCA interleaving factor %s" % (label, "m_s/2^j per fold round (FALLBACK)" if colf else "1"))
            for e in (16, 20, 24):
                p, q = 64, 2 ** e - 64
                P, lam = sm_budgeted(p, q, 4, 512, rule=rule, colfactor=colf, smr=smr)
                B, lamB = rcs_budgeted(p, q, 0, 0, 10 ** 12)
                rows[(rule, smr, colf, e)] = P
                if P is None:
                    print("    N=2^%d: NO lam_q <= 129 reaches sum kappa <= 2^-100" % e)
                    if rule == "dp" and smr:
                        ok = False
                    continue
                lm = clog2(p + q)
                N1 = q + 3 * lm + 1
                padfree_n0 = 2 ** clog2(4 * (-(-N1 // 16)))
                st0 = P["stages"][0]
                margin = -math.log2(P["total"]) - 100
                print("    N=2^%d: S=%d rounds=%d reads=%d explicit=%d terminal u_a=N_S=%d u2=K2=%d oracle=%d (2^%.2f) "
                      "sum=2^%.3f (margin %.3f bits) lam_q=%d ratio_vs_B0=%.1f coins=%d"
                      % (e, P["S"], P["rounds"], P["reads"], P["explicit"], P["NS"], P["K2"], P["oracle"],
                         math.log2(P["oracle"]), math.log2(P["total"]), margin, lam, B["reads"] / P["reads"], P["coins"]))
                if rule == "dp":
                    print("           stages (m, B, kappa, C, K, n, t): %s ; W2 (K2, n2, t2) = (%d, %d, %d)"
                          % ([(x["m"], x["B"], x["kappa"], x["C"], x["K"], "2^%d" % clog2(x["n"]), x["t"])
                              for x in P["stages"]], P["K2"], P["n2"], P["t2"]))
                    lvl0 = st0["m"] * st0["n"]
                    later = sum(x["m"] * x["n"] for x in P["stages"][1:])
                    zk = 2 * P["n2"] + P["stages"][-1]["n"]
                    grow = sum(x["m"] * (x["n"] - 2 ** clog2(4 * (x["B"] + x["C"]))) for x in P["stages"][1:])
                    print("           level 0: K0/n0 = %d/%d = %.4f ; level-0 oracle %d = m0*4*B0 x%.2f, vs pad-free sized by "
                          "ceil(N1/m0) x%.2f ; levels>=1 oracle %d (fresh-pad domain growth %d) ; W2+G2+G_a %d (%.4f%% of "
                          "oracle) ; V_pf ~ %d mults ; N_S = %d body + %d pad images"
                          % (st0["K"], st0["n"], st0["K"] / st0["n"], lvl0, lvl0 / (st0["m"] * 2 ** clog2(4 * st0["B"])),
                             st0["n"] / padfree_n0, later, grow, zk, 100.0 * zk / P["oracle"], vpf_estimate(P),
                             P["stages"][-1]["B"], P["NS"] - P["stages"][-1]["B"]))
                    if smr:
                        ok &= P["total"] <= Q(1, 2 ** 100)
                        ok &= all(x["kappa"] <= x["B"] and x["B"] & (x["B"] - 1) == 0 for x in P["stages"])
                        ok &= all(2 * ((x["n"] - x["K"]) // 2) + x["K"] <= x["n"] for x in P["stages"])
                        ok &= st0["n"] == 2 ** clog2(4 * st0["B"])
                        if not colf:
                            ok &= P["NS"] <= 512 and (e < 20 or B["reads"] >= 32 * P["reads"])
                else:
                    print("           stages (m, a, kappa, K, n, t): %s ; W2 (K2, n2, t2) = (%d, %d, %d)"
                          % ([(x["m"], x["a"], x["kappa"], x["K"], "2^%d" % clog2(x["n"]), x["t"])
                              for x in P["stages"]], P["K2"], P["n2"], P["t2"]))
    same = True
    for colf in (False, True):
        for e in (16, 20, 24):
            a, b = rows[("dp", False, colf, e)], rows[("flat", False, colf, e)]
            same &= a is not None and b is not None and all(a[k] == b[k] for k in
                                                            ("S", "rounds", "reads", "explicit", "NS", "K2", "oracle", "total"))
            same &= [x["K"] for x in a["stages"]] == [x["K"] for x in b["stages"]]
    print("  consistency: archived v3.2-rule LAY-DP has the same K_s, reads, oracle, sum kappa as the flat count: %s" % same)
    ok &= same
    print("  D-3 (accepted thresholds: terminal <= 512, sum <= 2^-100, >= 32x fewer reads than B0 from 2^20) met by the")
    print("  PROPOSED v3.3 profile (LAY-DP + SM-R) with factor 1, and sum <= 2^-100 also under the column-factor fallback,")
    print("  at N = 2^16, 2^20, 2^24: %s" % ok)
    return ok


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
    allok &= part_sm()
    allok &= part_sm_v34()
    print("SUMMARY: " + ("ALL PROFILE CHECKS PASSED" if allok else "FAILED"))
    return 0 if allok else 1


if __name__ == "__main__":
    sys.exit(main())
