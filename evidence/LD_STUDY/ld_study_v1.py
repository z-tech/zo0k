#!/usr/bin/env python3
"""LD_STUDY: is a list-decoding variant of Bizook worth building?  (evidence/LD_STUDY/BRIEF.md, amended rule)

Exact-rational parameter study.  Stdlib only, deterministic, no network, reads no file.
Run from the repository root (stdout is byte-identical for any --jobs value; progress goes to stderr):

    python3 -I evidence/LD_STUDY/ld_study.py --jobs 7 <scratch>/ld_points.json > evidence/LD_STUDY/ld_study.out

The optional last argument writes every feasible point as JSON (about 190 MB; not kept in the repository) for
ld_tables.py.  Serial (no --jobs) takes roughly 30-60 minutes; --jobs 7 a few minutes on 8 cores.

Every formula is documented in evidence/LD_STUDY/INPUTS.md (same section letters).  Floating point is used ONLY
for printed log2 values and for starting guesses that are then corrected by exact integer tests; every inequality
that decides feasibility, a ceiling, a query count or a list size is decided in exact integer/rational arithmetic.
"""
from fractions import Fraction as Q
from math import isqrt, log2
import functools
import json
import sys

# ----------------------------------------------------------------------------------------------------------------
# A. Integer helpers
# ----------------------------------------------------------------------------------------------------------------


def clog2(n):
    k = 0
    while (1 << k) < n:
        k += 1
    return k


def cdiv(a, b):
    return -((-a) // b)


def lg(x):
    """printed log2 of a positive rational (display only)"""
    if x == 0:
        return float("-inf")
    x = Q(x)
    return log2(x.numerator) - log2(x.denominator)


# ----------------------------------------------------------------------------------------------------------------
# B. Bounds from the sources (INPUTS.md section B).  n = block length, K = dimension (polys of degree < K),
#    e = radius in positions (delta = e/n), A = n - e = agreement threshold, D = K - 1 (max degree).
# ----------------------------------------------------------------------------------------------------------------

def e_ud(n, K):
    """SPEC relUDR radius in positions: floor((n-K)/2)."""
    return (n - K) // 2


def e_max_johnson(n, K):
    """largest e with (n-e)^2 > n(K-1), i.e. delta < 1 - sqrt((K-1)/n) (ArkLib rs_mcaError_le_johnsonExceptionCount
    needs eta > 0; ArkLib Code.isListDecodable_pairwiseJohnson needs n*D < A*A: the same condition)."""
    D = K - 1
    return n - (isqrt(n * D) + 1)


def _least_c(pred, guess):
    """least integer c >= 0 with pred(c); pred monotone (false..false true..true)."""
    c = max(0, int(guess) - 2)
    while c > 0 and pred(c - 1):
        c -= 1
    while not pred(c):
        c += 1
    return c


@functools.lru_cache(maxsize=None)
def arklib_E0(n, K, e):
    """ArkLib ReedSolomon.HiddenDerivative.johnsonExceptionCount n D A eta at D = K-1, A = n-e,
    eta = 1 - sqrt(D/n) - e/n  (FiniteBounds.lean lines 66-114 at ArkLib 51a35e41).  Exact rational.
      m  = max(ceil(sqrt(rho)/(2 eta)), 3);  t = m + 1/2;  rho = D/n
      mu = ceil(t/sqrt(rho)) - 1;  h = ceil(t^2/(3 rho)) - 1;  theta = (n-D)/(A-D)   (natural subtraction)
      E0 = (2mu-1)h + theta (h + mu + 4 D mu h) + (n-D-1) mu
    Ceilings are decided by exact squaring (INPUTS.md B.1)."""
    D, A = K - 1, n - e
    assert D >= 1 and A * A > n * D and A <= n
    rho = D / n
    eta_f = A / n - rho ** 0.5
    # c >= sqrt(rho)/(2 eta)  <=>  4 c^2 A^2 >= (2c+1)^2 D n
    c = _least_c(lambda c: 4 * c * c * A * A >= (2 * c + 1) ** 2 * D * n, (rho ** 0.5) / (2 * eta_f) if eta_f > 0 else 3)
    m = max(c, 3)
    two_t = 2 * m + 1                                   # t = two_t / 2
    # mu + 1 = least c' with t <= c' sqrt(rho)  <=>  two_t^2 n <= 4 c'^2 D
    cp = _least_c(lambda c: two_t * two_t * n <= 4 * c * c * D, (two_t / 2) / rho ** 0.5)
    mu = cp - 1
    h = cdiv(two_t * two_t * n, 12 * D) - 1              # ceil(t^2/(3 rho)) - 1 = ceil(two_t^2 n / (12 D)) - 1
    theta = Q(n - D, A - D)
    E0 = max(2 * mu - 1, 0) * h + theta * (h + mu + 4 * D * mu * h) + max(n - D - 1, 0) * mu
    return Q(E0), m


def pairwise_johnson_L(n, K, e):
    """ArkLib Code.pairwiseJohnsonListBound n D A = n (A - D) / (A*A - n D) (natural division), D = K-1, A = n-e.
    Code.finset_card_le_pairwiseJohnson: any family of codewords of ANY code (any alphabet) whose distinct members
    agree on <= D coordinates, each agreeing with the received word on >= A coordinates, has at most this size.
    Distinct m-interleaved RS codewords (row alphabet F^m) agree on <= K-1 rows, so it bounds interleaved lists."""
    D, A = K - 1, n - e
    assert A * A > n * D
    return n * (A - D) // (A * A - n * D)


def _sqrt_lo(num, den, bits=256):
    """rational lower bound for sqrt(num/den)"""
    s = isqrt(num * den * (1 << (2 * bits)))
    return Q(s, den * (1 << bits))


def bound_bchks25_46(n, K, e):
    """[BCHKS25 = ePrint 2025/2055] Thm 4.6 printed constant, = ArkLib CodingTheory.rs_mcaError_le_in_johnson_range
    (M = 1): ((2 T^5 + 3 T delta rho)/(3 rho^{3/2}) n + T/sqrt(rho)) with T = m_B + 1/2, m_B = max(ceil(sqrt(rho)/eta),3),
    rho = (K-1)/n.  Returned as a rigorous rational UPPER bound of the exception count (multiply by 1/q)."""
    D, A = K - 1, n - e
    rho = Q(D, n)
    eta_f = A / n - (D / n) ** 0.5
    # c >= sqrt(rho)/eta <=> c^2 A^2 >= (c+1)^2 D n
    c = _least_c(lambda c: c * c * A * A >= (c + 1) ** 2 * D * n, (D / n) ** 0.5 / eta_f)
    mB = max(c, 3)
    T = Q(2 * mB + 1, 2)
    s_lo = _sqrt_lo(D, n)
    delta = Q(e, n)
    return (2 * T ** 5 + 3 * T * delta * rho) / (3 * rho * s_lo) * n + T / s_lo, mB


def bound_bcgm25_92(n, K, e):
    """[BCGM25 = ePrint 2025/2051] Thm 9.2 / Lemma 9.3 with d = 1 (affine line): (m+1/2)^7/(3 rho^{3/2}) n^2,
    rho = K/n (RS[F,D,K] = degree < K), valid for delta <= 1 - (1 + 1/(2m)) sqrt(rho), m >= 3 integer.  Least valid m.
    Returns rigorous rational upper bound of the exception count, or None if no m >= 3 is valid (delta too large
    for every m is impossible below Johnson; returned m is the least valid)."""
    A = n - e
    # (1+1/(2m)) sqrt(K/n) <= A/n  <=>  (2m+1)^2 K n <= 4 m^2 A^2
    if A * A <= K * n:
        return None, None
    m = _least_c(lambda c: c >= 3 and (2 * c + 1) ** 2 * K * n <= 4 * c * c * A * A, 3)
    rho = Q(K, n)
    s_lo = _sqrt_lo(K, n)
    T = Q(2 * m + 1, 2)
    return T ** 7 / (3 * rho * s_lo) * n * n, m


def bound_bciks20_51(n, K, e):
    """[BCIKS20 = ePrint 2020/654 v. 2021-07-03] Thm 5.1 (CORRELATED agreement only, not MCA): if
    |S| > (1+1/(2m))^7 m^7 / (3 rho^{3/2}) n^2 = (m+1/2)^7/(3 rho^{3/2}) n^2 then CA, for delta <= 1 - sqrt(rho)
    - sqrt(rho)/(2m), m >= 3, rho = (k+1)/n with k the degree bound (= K/n here).  Same expression as bound_bcgm25_92."""
    return bound_bcgm25_92(n, K, e)


def bound_bchks25_15(n, K, e):
    """[BCHKS25] Thm 1.5 (CORRELATED agreement only): a > (2(m+1/2)^5 + 3(m+1/2) gamma rho)/(3 rho^{3/2}) n
    + (m+1/2)/sqrt(rho), rho = k/n with k the degree bound (= K-1), m = max(ceil(sqrt(rho)/(2 eta)), 3)."""
    D, A = K - 1, n - e
    rho = Q(D, n)
    eta_f = A / n - (D / n) ** 0.5
    c = _least_c(lambda c: 4 * c * c * A * A >= (2 * c + 1) ** 2 * D * n, (D / n) ** 0.5 / (2 * eta_f))
    m = max(c, 3)
    T = Q(2 * m + 1, 2)
    s_lo = _sqrt_lo(D, n)
    return (2 * T ** 5 + 3 * T * Q(e, n) * rho) / (3 * rho * s_lo) * n + T / s_lo, m


def min_t(n, e, lam):
    """least t >= 1 with (1 - e/n)^t <= 2^-lam, decided exactly: (n-e)^t 2^lam <= n^t.  None if e <= 0."""
    if e <= 0:
        return None
    a = n - e
    g = max(1, int(lam / (log2(n) - log2(a))) - 1)
    t = g
    while t > 1 and a ** (t - 1) * 2 ** lam <= n ** (t - 1):
        t -= 1
    while a ** t * 2 ** lam > n ** t:
        t += 1
    return t


# ----------------------------------------------------------------------------------------------------------------
# C. Field arithmetic cost model for the prover proxy (INPUTS.md section C)
# ----------------------------------------------------------------------------------------------------------------

def M_school(e):
    """bit operations of one GF(2^e) multiplication: schoolbook carry-less product (e^2 AND + (e-1)^2 XOR) plus
    pentanomial reduction 4(e-1) + 24 XOR.  At e = 128 this is B01 section 2.4's 33,045."""
    return e * e + (e - 1) ** 2 + 4 * (e - 1) + 24


def butterfly_bits(e, model="school"):
    """one LCH14 butterfly = 1 M + 2 A (B01 P-enc); A = e XOR."""
    if model == "school":
        return M_school(e) + 2 * e
    if model == "karatsuba":            # M ~ (e/128)^log2(3) * M(128)
        return M_school(128) * (e / 128) ** 1.584962500721156 + 2 * e
    if model == "clmul":                # count of 64x64 carry-less products, ceil(e/64)^2 (reduction ignored)
        return cdiv(e, 64) ** 2
    raise ValueError(model)


# ----------------------------------------------------------------------------------------------------------------
# D. Configurations and the profile generator (INPUTS.md section D).  Mirrors evidence/G03/checks/g03_params.py
#    sm_profile(rule='dpmu') exactly when every level is UD at rate 1/4 over GF(2^128) (cross-checked in PART 1).
# ----------------------------------------------------------------------------------------------------------------

P_PUBLIC = 64
TMAX = 512
MU0 = 4


class Cfg:
    def __init__(self, fam, eF, e0, reg0, reg1, rega, ri0, ri1, ria, t_ood=1):
        self.fam, self.eF, self.e0 = fam, eF, e0
        self.reg0, self.reg1, self.rega = reg0, reg1, rega
        self.ri0, self.ri1, self.ria = ri0, ri1, ria
        self.t_ood = t_ood

    def reg1_str(self):
        return self.reg1 if isinstance(self.reg1, str) else "LD<=2^%d" % self.reg1

    def reg_at(self, msg):
        """regime of a level s >= 1 with message length msg = B_s + C_s"""
        if isinstance(self.reg1, str):
            return self.reg1
        return "LD" if msg <= 2 ** self.reg1 else "UD"

    def key(self):
        return "%s F=2^%d sym0=2^%d reg=(%s,%s,aux %s) rate=(1/%d,1/%d,aux 1/%d) t_ood=%d" % (
            self.fam, self.eF, self.e0, self.reg0, self.reg1_str(), self.rega, self.ri0, self.ri1, self.ria, self.t_ood)

    def short(self):
        r1 = self.reg1[0] if isinstance(self.reg1, str) else "s%d" % self.reg1
        return "%s|F%d|s%d|%s%s%s|%d,%d,%d|o%d" % (self.fam, self.eF, self.e0, self.reg0[0], r1, self.rega[0],
                                                 self.ri0, self.ri1, self.ria, self.t_ood)


@functools.lru_cache(maxsize=None)
def ld_radius(n, K, beta, eF):
    """List-decoding radius (positions) for a code (n, K): beta = 'min' -> e_ud+1 (just above unique decoding);
    'max' -> largest Johnson-admissible e; integer b -> largest e in (e_ud, e_max] with E0(n,K,e)/2^eF <= 2^-b.
    None if empty / allocation not met even at e_ud+1."""
    lo, hi = e_ud(n, K) + 1, e_max_johnson(n, K)
    if K < 2 or lo > hi:
        return None
    if beta == "min":
        return lo
    if beta == "max":
        return hi
    target = Q(1, 2 ** beta) * 2 ** eF          # compare E0 <= 2^(eF - beta)
    if arklib_E0(n, K, lo)[0] > target:
        return None
    a, b = lo, hi                               # E0 is non-decreasing in e (INPUTS.md B.1)
    while a < b:
        mid = (a + b + 1) // 2
        if arklib_E0(n, K, mid)[0] <= target:
            a = mid
        else:
            b = mid - 1
    return a


def make_level(msg, mu_s, regime, rate_inv, beta, eF, lam, nsize=None):
    kap = 1
    while True:
        K = msg + kap
        n = 2 ** clog2(rate_inv * (K if nsize is None else nsize))
        if n <= K:
            return None
        if regime == "UD":
            e = e_ud(n, K)
        else:
            e = ld_radius(n, K, beta, eF)
            if e is None:
                return None
        t = min_t(n, e, lam)
        if t is None:
            return None
        if t <= kap:
            L = 1 if regime == "UD" else pairwise_johnson_L(n, K, e)
            return dict(mu=mu_s, m=2 ** mu_s, a=msg, kappa=kap, K=K, n=n, d=clog2(n), e=e, delta=Q(e, n), t=t,
                        reg=regime, L=L)
        kap = t


def build(N, cfg, beta, lam):
    p = P_PUBLIC
    nq = N - p
    lm = clog2(p + nq)
    m = 2 ** MU0
    ood0 = m * cfg.t_ood if cfg.reg0 == "LD" else 0       # private-zero-evader cells for W1's OOD, inside msg1
    N1 = nq + 3 * lm + 1 + ood0
    L0msg = cdiv(N1, m)
    B0 = 2 ** (L0msg.bit_length() - 1)
    C0 = cdiv(max(0, N1 - m * B0), m)
    st0 = make_level(B0 + C0, MU0, cfg.reg0, cfg.ri0, beta, cfg.eF, lam, nsize=B0)    # SM-R level-0 rule
    if st0 is None or st0["kappa"] > B0:
        return None
    st0.update(B=B0, C=C0, e_sym=cfg.e0)
    stages = [st0]
    while stages[-1]["K"] > TMAX:
        prev = stages[-1]
        chosen = None
        for mu_s in range(MU0, 0, -1):                        # SPEC v3.4 'dpmu' rule
            ms = 2 ** mu_s
            if prev["B"] % ms:
                continue
            B = prev["B"] // ms
            C = cdiv(prev["K"] - prev["B"], ms)
            L = make_level(B + C, mu_s, cfg.reg_at(B + C), cfg.ri1, beta, cfg.eF, lam)
            if L is None or L["kappa"] > B:
                continue
            L.update(B=B, C=C, e_sym=cfg.eF)
            chosen = L
            break
        if chosen is None:
            return None
        stages.append(chosen)
    S = len(stages)
    sum_mu = sum(st["mu"] for st in stages)
    # OOD private-randomness cells for levels >= 1 (and for W2 itself) live in W2 (INPUTS.md D.4)
    ood_aux = sum(st["m"] * cfg.t_ood for st in stages[1:] if st["reg"] == "LD") + (cfg.t_ood if cfg.rega == "LD" else 0)
    kap2 = 1
    for _ in range(10000):
        K2 = kap2 + 4 + 2 * sum_mu + ood_aux
        n2 = 2 ** clog2(cfg.ria * K2)
        if n2 <= K2:
            return None
        if cfg.rega == "UD":
            e2 = e_ud(n2, K2)
        else:
            e2 = ld_radius(n2, K2, beta, cfg.eF)
            if e2 is None:
                return None
        t2 = min_t(n2, e2, lam)
        if t2 is None:
            return None
        if t2 <= kap2:
            break
        kap2 = t2
    else:
        return None
    L2 = 1 if cfg.rega == "UD" else pairwise_johnson_L(n2, K2, e2)
    return dict(N=N, lm=lm, N1=N1, stages=stages, S=S, sum_mu=sum_mu, K2=K2, n2=n2, d2=clog2(n2), e2=e2,
                delta2=Q(e2, n2), t2=t2, kap2=kap2, L2=L2, ood_aux=ood_aux, ood0=ood0, cfg=cfg, beta=beta, lam=lam)


def eps_mca(st_n, st_K, st_e, reg, eF):
    """per-round affine-line MCA error of one code.  UD: n/q (ArkLib ProximityGap.rs_mcaError_le_of_le_relUDR);
    LD: min(1, E0/q) (ArkLib CodingTheory.rs_mcaError_le_johnsonExceptionCount).  Interleaving factor 1:
    ArkLib ProximityGap.mcaError_interleaved_eq (any radius)."""
    q = 2 ** eF
    if reg == "UD":
        return Q(st_n, q)
    return min(Q(1), arklib_E0(st_n, st_K, st_e)[0] / q)


def ledger(P, policy="f1"):
    """per-round RBR error terms (INPUTS.md D.3).  policy 'f1': interleaving factor 1 on fold rows; 'cu': G-4 column
    union (factor m_s/2^j on the MCA part of fold rows), the SPEC v3.4 'both ledgers' rule uses 'cu'."""
    cfg = P["cfg"]
    q = 2 ** cfg.eF
    lm = P["lm"]
    L2 = P["L2"]
    T = []
    T.append(("tau", Q(lm, q)))
    T.append(("eps", Q(1, q)))
    for j in range(1, lm + 1):
        T.append(("alpha_%d" % j, Q(3, q)))
    st = P["stages"]
    T.append(("lambda", Q(2, q)))
    batch_ood = st[0]["reg"] == "LD" or cfg.rega == "LD"
    T.append(("eta", Q((3 if batch_ood else 2) * st[0]["L"] * L2, q)))
    if st[0]["reg"] == "LD":   # OOD for W1 (Zook Lemma 9.1; zero-evader: column polys of degree <= K0-1 at x in F)
        T.append(("ood W1", Q(st[0]["L"] ** 2, 2) * Q(st[0]["K"] - 1, q) ** cfg.t_ood))
    if cfg.rega == "LD":
        T.append(("ood W2", Q(L2 ** 2, 2) * Q(P["K2"] - 1, q) ** cfg.t_ood))
    for s, x in enumerate(st):
        em = eps_mca(x["n"], x["K"], x["e"], x["reg"], cfg.eF)
        root_deg = 2 + (1 if x["reg"] == "LD" else 0)
        for j in range(1, x["mu"] + 1):
            fac = (x["m"] // 2 ** j) if policy == "cu" else 1
            T.append(("fold(%d,%d)" % (s, j), fac * em + Q(root_deg * x["L"] * L2, q)))
        if s < P["S"] - 1:
            nx = st[s + 1]
            if nx["reg"] == "LD":
                T.append(("ood O%d" % (s + 1), Q((nx["L"] * L2) ** 2, 2) * Q(nx["K"] - 1, q) ** cfg.t_ood))
            T.append(("switch %d" % s, (1 - x["delta"]) ** x["t"] + Q(nx["L"] * L2, q)))
    last = st[-1]
    ea = eps_mca(last["n"], last["K"], last["e"], last["reg"], cfg.eF)
    e2 = eps_mca(P["n2"], P["K2"], P["e2"], cfg.rega, cfg.eF)
    T.append(("gamma", ea + e2 + Q(last["L"] * L2, q)))
    T.append(("terminal", max((1 - last["delta"]) ** last["t"], (1 - P["delta2"]) ** P["t2"])))
    return T


def metrics(P):
    """proof-size estimate (bytes), IOP reads, prover-cost proxy, ZK overhead (INPUTS.md section E)."""
    cfg = P["cfg"]
    st = P["stages"]
    sbE = cfg.eF // 8
    last = st[-1]
    ood_answers = sum(x["m"] * cfg.t_ood for x in st if x["reg"] == "LD") + (cfg.t_ood if cfg.rega == "LD" else 0)
    explicit = 3 * P["lm"] + 3 + 2 * P["sum_mu"] + 1 + last["K"] + P["K2"] + ood_answers
    sym_bytes = sum(x["t"] * x["m"] * (x["e_sym"] // 8) for x in st) + last["t"] * sbE + 2 * P["t2"] * sbE
    path_bytes = 32 * (sum(x["t"] * x["d"] for x in st) + last["t"] * last["d"] + 2 * P["t2"] * P["d2"])
    msg_bytes = explicit * sbE
    proof = sym_bytes + path_bytes + msg_bytes
    reads = sum(x["m"] * x["t"] for x in st) + last["t"] + 2 * P["t2"] + explicit
    leaves = sum(x["t"] for x in st) + last["t"] + 2 * P["t2"]
    # committed oracles: (cells, K for the FFT, symbol bits)
    orc = [(x["m"] * x["n"], x["K"], x["e_sym"]) for x in st]
    orc += [(P["n2"], P["K2"], cfg.eF), (P["n2"], P["K2"], cfg.eF), (last["n"], last["K"], cfg.eF)]   # W2, G2, G_a
    def proxy(model="school", logf=True):
        tot = 0
        for cells, K, e in orc:
            per = Q(clog2(K), 2) if logf else Q(1)
            tot += cells * per * Q(butterfly_bits(e, model)) if model != "karatsuba" else cells * per * butterfly_bits(e, model)
        return tot
    oracle_cells = sum(c for c, _, _ in orc)
    zk_cells = P["ood0"] + P["ood_aux"]
    return dict(proof=proof, sym_bytes=sym_bytes, path_bytes=path_bytes, msg_bytes=msg_bytes, reads=reads,
                explicit=explicit, leaves=leaves, oracle_cells=oracle_cells, zk_cells=zk_cells,
                proxy=proxy(), proxy_nolog=proxy(logf=False), proxy_kar=proxy("karatsuba"),
                proxy_clmul=proxy("clmul"), full=full_prover(P))


def full_prover(P):
    """Sensitivity only (not the brief's proxy): B01 v1.2 section 5.2 online prover count, excluding nnz terms, with
    W1's encoding charged at the level-0 symbol field and every other term at the challenge field F (bit ops)."""
    cfg = P["cfg"]
    st = P["stages"]
    lm = P["lm"]
    nq = P["N"] - P_PUBLIC
    x0 = st[0]
    w1 = x0["m"] * (x0["n"] // 2) * clog2(x0["K"])
    rest = 13 * 2 ** lm + 3 * lm + 2 ** lm + 3 * nq
    rest += sum(4 * x["K"] * (x["m"] - 1) for x in st)
    rest += sum(x["m"] * (x["n"] // 2) * clog2(x["K"]) for x in st[1:])
    rest += sum(min(x["t"] * (x["K"] + clog2(x["K"]) + 2 * x["d"]), (x["n"] // 2) * clog2(x["K"])) for x in st[:-1])
    last = st[-1]
    rest += (last["n"] // 2) * clog2(last["K"]) + 2 * (P["n2"] // 2) * clog2(P["K2"]) + 2 * (last["K"] + P["K2"]) + P["S"] * P["K2"]
    return w1 * M_school(cfg.e0) + rest * M_school(cfg.eF), w1 + rest


def search(N, cfg, beta, policy, lam_lo=100, lam_hi=150):
    """least lambda_q such that the profile exists and its ledger (policy) is <= 2^-100."""
    bud = Q(1, 2 ** 100)
    for lam in range(lam_lo, lam_hi + 1):
        P = build(N, cfg, beta, lam)
        if P is None:
            continue
        tot = sum(v for _, v in ledger(P, policy))
        if tot <= bud:
            if policy == "cu":
                assert sum(v for _, v in ledger(P, "f1")) <= tot
            return P, lam, tot
    return None, None, None


# ----------------------------------------------------------------------------------------------------------------
# PART 1. Baseline U = SPEC v3.4 rule; cross-check against the SPEC v3.4 section 13.1 table
# ----------------------------------------------------------------------------------------------------------------

SPEC_TABLE = {   # SPEC v3.4 section 13.1 (levels (mu,m,B,kappa,C,K,d,rad,t)), W2 (kappa2,K2,d2,rad2,t2), lambda_q, reads,
    2 ** 16: dict(lam=101, levels=[(4, 16, 4096, 152, 0, 4248, 14, 6068, 152), (4, 16, 256, 137, 10, 403, 11, 822, 137)],
                  w2=(131, 151, 10, 436, 127), reads=5637, f1=("0.742441", "0.742442"), cu=("0.743197", "0.743198"),
                  oracle=299008, explicit=622),
    2 ** 20: dict(lam=102, levels=[(4, 16, 65536, 151, 0, 65687, 18, 98228, 151), (4, 16, 4096, 124, 10, 4230, 15, 14269, 124),
                                   (4, 16, 256, 138, 9, 403, 11, 822, 138)],
                  w2=(147, 175, 10, 424, 133), reads=7678, f1=("0.639555", "0.639556"), cu=("0.651724", "0.651725"),
                  oracle=4755456, explicit=666),
    2 ** 24: dict(lam=103, levels=[(4, 16, 1048576, 152, 1, 1048729, 22, 1572787, 152), (4, 16, 65536, 125, 10, 65671, 19, 229308, 125),
                                   (4, 16, 4096, 125, 9, 4230, 15, 14269, 125), (4, 16, 256, 140, 9, 405, 11, 821, 140)],
                  w2=(132, 168, 10, 428, 132), reads=9757, f1=("0.502035", "0.502036"), cu=("0.696822", "0.696823"),
                  oracle=76058624, explicit=681),
}


def bracket6(x):
    lo = (x * 10 ** 6).numerator // (x * 10 ** 6).denominator
    hi = lo if Q(lo, 10 ** 6) == x else lo + 1
    return "%d.%06d" % divmod(lo, 10 ** 6), "%d.%06d" % divmod(hi, 10 ** 6)


U_CFG = Cfg("U", 128, 128, "UD", "UD", "UD", 4, 4, 4, t_ood=0)
SIZES = [2 ** 16, 2 ** 20, 2 ** 24]


def part1():
    print("=" * 118)
    print("PART 1. Baseline U (SPEC v3.4 rule: UD everywhere, GF(2^128), SM-R level 0 at rate 1/4, levels >= 1 and W2 at")
    print("        rate <= 1/4 incl. pads, dpmu, kappa = t, stop at K <= 512, lambda_q least meeting 2^-100 under the column-")
    print("        union ledger (hence both ledgers)).  Cross-check against SPEC v3.4 section 13.1.")
    base = {}
    ok = True
    for N in SIZES:
        P, lam, tot_cu = search(N, U_CFG, None, "cu", 100, 129)
        tot_f1 = sum(v for _, v in ledger(P, "f1"))
        lv = [(x["mu"], x["m"], x["B"], x["kappa"], x["C"], x["K"], x["d"], (x["n"] - x["K"]) // 2, x["t"]) for x in P["stages"]]
        w2 = (P["kap2"], P["K2"], P["d2"], (P["n2"] - P["K2"]) // 2, P["t2"])
        M = metrics(P)
        ref = SPEC_TABLE[N]
        chk = (lam == ref["lam"] and lv == ref["levels"] and w2 == ref["w2"] and M["reads"] == ref["reads"]
               and bracket6(tot_f1 * 2 ** 100) == ref["f1"] and bracket6(tot_cu * 2 ** 100) == ref["cu"]
               and M["oracle_cells"] == ref["oracle"] and M["explicit"] == ref["explicit"])
        ok &= chk
        print("  N=2^%d lambda_q=%d S=%d reads=%d explicit=%d oracle=%d  sum*2^100 f1=%s cu=%s  == SPEC v3.4 table: %s"
              % (log2(N), lam, P["S"], M["reads"], M["explicit"], M["oracle_cells"], bracket6(tot_f1 * 2 ** 100)[1],
                 bracket6(tot_cu * 2 ** 100)[1], chk))
        print("         proof estimate %d B (symbols %d + Merkle paths %d + non-oracle %d); opened leaves %d; prover proxy "
              "%.6e bit-ops" % (M["proof"], M["sym_bytes"], M["path_bytes"], M["msg_bytes"], M["leaves"], float(M["proxy"])))
        base[N] = dict(P=P, lam=lam, M=M, tot_cu=tot_cu, tot_f1=tot_f1)
    print("  PART 1 baseline reproduces SPEC v3.4 exactly (shapes, W2, lambda_q, reads, oracle cells, explicit cells, both "
          "ledger brackets): %s" % ok)
    assert ok
    return base


# ----------------------------------------------------------------------------------------------------------------
# PART 2. Source bounds side by side; brief section 6 check
# ----------------------------------------------------------------------------------------------------------------

def part2():
    print("=" * 118)
    print("PART 2. Johnson-range bounds side by side (exception COUNT; error = count/|F|), and the brief's section-6 estimate.")
    print("        CA = correlated agreement only; MCA = mutual correlated agreement (what list-regime folding needs).")
    print("  (n, K, e): source -> count (log2), multiplicity m")
    rows = []
    for (n, K) in [(2 ** 11, 2 ** 8 + 147), (2 ** 15, 4230), (2 ** 18, 65687), (2 ** 22, 1048729), (2 ** 11, 257), (2 ** 19, 65687)]:
        for frac in (Q(1, 20), Q(1, 2), Q(9, 10), Q(99, 100)):
            lo, hi = e_ud(n, K) + 1, e_max_johnson(n, K)
            e = lo + int((hi - lo) * frac)
            E0, m = arklib_E0(n, K, e)
            b46, mB = bound_bchks25_46(n, K, e)
            b15, m15 = bound_bchks25_15(n, K, e)
            b92, m92 = bound_bcgm25_92(n, K, e)
            L = pairwise_johnson_L(n, K, e)
            print("  n=2^%-2d K=%-7d e=%-7d delta=%.4f (UDR %.4f, Johnson %.4f): ArkLib E0 MCA 2^%.2f (m=%d) | BCHKS25 4.6 MCA "
                  "2^%.2f (m=%d) | BCHKS25 1.5 CA 2^%.2f | BCGM25 9.2 MCA = BCIKS20 5.1 CA 2^%s (m=%s) | list<=%d"
                  % (log2(n), K, e, e / n, e_ud(n, K) / n, 1 - ((K - 1) / n) ** 0.5, lg(E0), m, lg(b46), mB, lg(b15),
                     ("%.2f" % lg(b92)) if b92 else "n/a", m92, L))
            rows.append(dict(n=n, K=K, e=e, E0=str(E0), b46=str(b46), b15=str(b15), b92=str(b92) if b92 else None, L=L))
    # brief section 6: eps = (m+1/2)^7/(3 rho^{3/2}) n^2/|F| at eta = sqrt(rho)/(2m), m = 3, rate 1/8; queries list/unique
    print("  Brief section 6 check (BCIKS20 Thm 5.1 threshold, rate rho = 1/8, m = 3, lambda = 102):")
    rho = Q(1, 8)
    s_lo = _sqrt_lo(1, 8)
    T = Q(7, 2)
    c = T ** 7 / (3 * rho * s_lo)
    import math
    for d in (11, 15, 19, 23):
        n = 2 ** d
        # unique radius (1-rho)/2 = 7/16 ; list radius delta = 1 - sqrt(rho) - sqrt(rho)/6
        tu = min_t(16, 7, 102)
        sq = math.sqrt(1 / 8)
        dl = 1 - sq - sq / 6
        tl = math.ceil(102 / -math.log2(1 - dl))
        print("    n=2^%d: list/unique queries %d/%d ; error over 2^128 = 2^%.1f ; over 2^192 = 2^%.1f"
              % (d, tl, tu, lg(c * n * n) - 128, lg(c * n * n) - 192))
    return rows


# ----------------------------------------------------------------------------------------------------------------
# PART 3. Sweep (amended rule: rate in {1/2,1/4,1/8} at every level, radius from just above UDR to the Johnson limit)
# ----------------------------------------------------------------------------------------------------------------

BETAS = ["min"] + list(range(101, 113)) + [114, 116, 118, 120, 124, 128, 136, 144, 160, 176] + ["max"]
RATES = [2, 4, 8]
BRIEF_FAMS = ("L1", "L2", "L3")
REF_FAMS = ("Urate", "U2")       # unique-decoding controls (not brief configurations): attribution of any gain


def families():
    out = []
    R3 = [(a, b, c) for a in RATES for b in RATES for c in RATES]
    for eF in (160, 192):                                             # L1: one larger field, LD at every level
        for (r0, r1, ra) in R3:
            for rega in ("UD", "LD"):
                out.append(Cfg("L1", eF, eF, "LD", "LD", rega, r0, r1, ra, 1))
    for e0 in (64, 32):                                               # L2: base-field symbols, extension challenges
        for eF in (128, 192):
            for (r0, r1, ra) in R3:
                for rega in ("UD", "LD"):
                    for to in ((1, 2) if eF == 128 else (1,)):
                        out.append(Cfg("L2", eF, e0, "LD", "LD", rega, r0, r1, ra, to))
    for reg1 in ("LD", 13, 9):                                        # L3: UD level 0; LD at all / short later levels
        for (r0, r1, ra) in R3:
            for rega in ("UD", "LD"):
                for to in (1, 2):
                    out.append(Cfg("L3", 128, 128, "UD", reg1, rega, r0, r1, ra, to))
    for (r0, r1, ra) in R3:                                           # control: UD at other rates, GF(2^128)
        out.append(Cfg("Urate", 128, 128, "UD", "UD", "UD", r0, r1, ra, 0))
    for e0 in (64, 32):                                               # control: UD with base-field level-0 symbols
        for eF in (128, 192):
            for (r0, r1, ra) in R3:
                out.append(Cfg("U2", eF, e0, "UD", "UD", "UD", r0, r1, ra, 0))
    return out


def is_ud(cfg):
    return cfg.reg0 == "UD" and cfg.reg1 == "UD" and cfg.rega == "UD"


def point_record(P, lam, tot, base, policy, basef1):
    M = metrics(P)
    B = base[P["N"]]["M"]
    Bf = basef1[P["N"]]["M"]
    rp = Q(M["proof"], B["proof"])
    rv = M["proxy"] / B["proxy"]
    st = P["stages"]
    return dict(cfg=P["cfg"].short(), key=P["cfg"].key(), fam=P["cfg"].fam, beta=P["beta"], lam=lam, policy=policy,
                total=tot, total_log2=lg(tot), proof=M["proof"], reads=M["reads"], rp=rp, rv=rv,
                rp_f=float(rp), rv_f=float(rv),
                rp_vs_Uf1=float(Q(M["proof"], Bf["proof"])), rv_vs_Uf1=float(M["proxy"] / Bf["proxy"]),
                rv_nolog=float(M["proxy_nolog"] / B["proxy_nolog"]), rv_kar=float(M["proxy_kar"] / B["proxy_kar"]),
                rv_clmul=float(M["proxy_clmul"] / B["proxy_clmul"]),
                rv_full=float(Q(M["full"][0], B["full"][0])),
                rp_salt=float(Q(M["proof"] + 16 * M["leaves"], B["proof"] + 16 * B["leaves"])),
                t=[x["t"] for x in st], n=[x["n"] for x in st], K=[x["K"] for x in st], e=[x["e"] for x in st],
                reg=[x["reg"] for x in st], L=[x["L"] for x in st], mu=[x["mu"] for x in st],
                t2=P["t2"], n2=P["n2"], K2=P["K2"], e2=P["e2"], L2=P["L2"], zk=M["zk_cells"],
                oracle=M["oracle_cells"], leaves=M["leaves"], sym=M["sym_bytes"], path=M["path_bytes"],
                msg=M["msg_bytes"], S=P["S"], terms=[(a, str(b)) for a, b in ledger(P, policy)])


def run_cfg(N, cfg, policy, base, basef1):
    pts = []
    betas = [None] if is_ud(cfg) else BETAS
    seen = set()
    for beta in betas:
        P, lam, tot = search(N, cfg, beta, policy)
        if P is None:
            continue
        sig = (tuple((x["n"], x["K"], x["e"], x["t"]) for x in P["stages"]), P["n2"], P["K2"], P["e2"], P["t2"])
        if sig in seen:
            continue
        seen.add(sig)
        pts.append(point_record(P, lam, tot, base, policy, basef1))
    return pts


def baselines():
    base, basef1 = {}, {}
    for N in SIZES:
        P, lam, tot = search(N, U_CFG, None, "cu", 100, 129)
        base[N] = dict(P=P, lam=lam, M=metrics(P), tot_cu=tot, tot_f1=sum(v for _, v in ledger(P, "f1")))
        P, lam, tot = search(N, U_CFG, None, "f1", 100, 129)
        basef1[N] = dict(P=P, lam=lam, M=metrics(P), tot=tot)
    return base, basef1


_W = {}


def _init_worker():
    _W["base"], _W["basef1"] = baselines()
    _W["fams"] = families()


def _work(task):
    N, i = task
    cfg = _W["fams"][i]
    return [((N, cfg.short(), pol), run_cfg(N, cfg, pol, _W["base"], _W["basef1"])) for pol in ("f1", "cu")]


def sweep(base, basef1, fams, log=None, jobs=1):
    """order of results is the fixed task order (N outer, configuration inner) for any number of jobs."""
    tasks = [(N, i) for N in SIZES for i in range(len(fams))]
    res = {}
    if jobs <= 1:
        for k, (N, i) in enumerate(tasks):
            for pol in ("f1", "cu"):
                res[(N, fams[i].short(), pol)] = run_cfg(N, fams[i], pol, base, basef1)
            if log is not None and k % 100 == 0:
                print("    ... task %d/%d" % (k, len(tasks)), file=log, flush=True)
        return res
    import multiprocessing as mp
    with mp.get_context("spawn").Pool(jobs, initializer=_init_worker) as pool:
        for k, out in enumerate(pool.imap(_work, tasks, chunksize=1)):
            for key, pts in out:
                res[key] = pts
            if log is not None and k % 100 == 0:
                print("    ... task %d/%d" % (k, len(tasks)), file=log, flush=True)
    return res


def best(pts, key):
    return min(pts, key=key) if pts else None


def fmt_pt(r):
    if r is None:
        return "no feasible point"
    return ("proof x%.4f prover x%.4f [vs U-f1: x%.4f / x%.4f] | beta=%s lam=%d err=2^%.3f | t=%s n=2^%s e/n=%s reg=%s "
            "L=%s | W2 n=2^%d t=%d L=%d | reads=%d bytes=%d zk=%d | proxy variants nolog x%.3f karatsuba x%.3f clmul "
            "x%.3f full-B01 x%.3f ; proof+salts x%.4f"
            % (r["rp_f"], r["rv_f"], r["rp_vs_Uf1"], r["rv_vs_Uf1"], r["beta"], r["lam"], r["total_log2"], r["t"],
               [clog2(x) for x in r["n"]], ["%.3f" % (e / n) for e, n in zip(r["e"], r["n"])],
               "".join(x[0] for x in r["reg"]), r["L"], clog2(r["n2"]), r["t2"], r["L2"], r["reads"], r["proof"],
               r["zk"], r["rv_nolog"], r["rv_kar"], r["rv_clmul"], r["rv_full"], r["rp_salt"]))


def cond23(r):
    return r["rp"] <= 1 and r["rv"] <= 1 and min(r["rp"], r["rv"]) <= Q(3, 4)


def cond2(r):
    return r["rp"] <= 1 and r["rv"] <= 1


def decide(res, policy, fams_allowed):
    """configurations meeting conditions 1-3 at 2^20 and condition 2 at 2^16 and 2^24 (same configuration)."""
    out = []
    cfgs = sorted(set(c for (_, c, pol) in res if pol == policy and c.split("|")[0] in fams_allowed))
    for c in cfgs:
        p20 = [r for r in res.get((2 ** 20, c, policy), []) if cond23(r)]
        if not p20:
            continue
        p16 = [r for r in res.get((2 ** 16, c, policy), []) if cond2(r)]
        p24 = [r for r in res.get((2 ** 24, c, policy), []) if cond2(r)]
        out.append(dict(cfg=c, ok16=bool(p16), ok24=bool(p24),
                        b20=best(p20, lambda r: (min(r["rp"], r["rv"]), r["rp"] + r["rv"])),
                        b16=best(p16, lambda r: (min(r["rp"], r["rv"]), r["rp"] + r["rv"])),
                        b24=best(p24, lambda r: (min(r["rp"], r["rv"]), r["rp"] + r["rv"]))))
    return out


def control_of(c):
    """the unique-decoding control of an L configuration: same fields and rates, every code UD."""
    fam, F, s0, reg, rates, o = c.split("|")
    return "%s|%s|%s|UUU|%s|o0" % ("U2" if fam == "L2" else "Urate", F if fam == "L2" else "F128", s0 if fam == "L2" else "s128",
                                   rates)


def highest_rate(res, base):
    """per level class, the least LD query count over feasible points at each uniform rate, vs U at its own rate."""
    print("=" * 118)
    print("PART 5. Highest rate at which list decoding needs no more queries than the baseline at its own rate (1/4).")
    print("        Least query count over all feasible LD points (policy f1) whose level class uses that rate; U's count at")
    print("        rate 1/4 in brackets.  Level classes: level 0, the last level (and G_a), the aux word W2.")
    for N in SIZES:
        U = base[N]["P"]
        u0, ul, ua = U["stages"][0]["t"], U["stages"][-1]["t"], U["t2"]
        line = []
        for cls, idx in (("level0", 0), ("last", -1), ("aux", None)):
            parts = []
            for ri in RATES:
                best_t = None
                for (NN, c, pol), pts in res.items():
                    if NN != N or pol != "f1" or c.split("|")[0] not in BRIEF_FAMS:
                        continue
                    rates = [int(x) for x in c.split("|")[4].split(",")]
                    for r in pts:
                        if cls == "aux":
                            if rates[2] != ri or c.split("|")[3][-1] != "L":
                                continue
                            tt = r["t2"]
                        else:
                            if rates[0 if idx == 0 else 1] != ri or r["reg"][idx] != "LD":
                                continue
                            tt = r["t"][idx]
                        best_t = tt if best_t is None else min(best_t, tt)
                parts.append("1/%d:%s" % (ri, best_t))
            line.append("%s [U %d] %s" % (cls, {"level0": u0, "last": ul, "aux": ua}[cls], " ".join(parts)))
        print("  N=2^%d: %s" % (log2(N), " | ".join(line)))


def main():
    base = part1()
    _, basef1 = baselines()
    print("  U re-selected under the factor-1 ledger only (sensitivity baseline 'U-f1'): lambda_q = %s ; proof bytes %s"
          % ([basef1[N]["lam"] for N in SIZES], [basef1[N]["M"]["proof"] for N in SIZES]))
    part2()
    print("=" * 118)
    print("PART 3. Sweep.  Brief families L1 (F = 2^160 / 2^192, LD everywhere), L2 (level-0 symbols 2^64 / 2^32, challenges")
    print("        2^128 / 2^192, LD everywhere), L3 (GF(2^128), UD level 0, LD at all later levels or at the short ones:")
    print("        message <= 2^13 or <= 2^9); controls Urate (UD, other rates) and U2 (UD, base-field level-0 symbols).")
    print("        Rates 1/2,1/4,1/8 independently at level 0 / levels >= 1 / aux; aux UD or LD; t_ood in {1,2} over 2^128;")
    print("        radius by beta in %s;" % BETAS)
    print("        lambda_q least meeting 2^-100.  Ratios are vs U (SPEC v3.4).  Every point listed is feasible (err <= 2^-100).")
    fams = families()
    res = sweep(base, basef1, fams, log=sys.stderr, jobs=JOBS)
    summary = {}
    for policy in ("f1", "cu"):
        print("-" * 118)
        print("  LEDGER POLICY %s (%s)" % (policy, "interleaving factor 1, ArkLib mcaError_interleaved_eq" if policy == "f1"
                                         else "G-4 column union on fold rows, the SPEC v3.4 'both ledgers' rule"))
        for fam in BRIEF_FAMS + REF_FAMS:
            for N in SIZES:
                allp = []
                for (NN, c, pol), pts in res.items():
                    if NN == N and pol == policy and c.split("|")[0] == fam:
                        allp.extend(pts)
                bp = best(allp, lambda r: (r["rp"], r["rv"]))
                bv = best(allp, lambda r: (r["rv"], r["rp"]))
                good = [r for r in allp if cond23(r)]
                nd = [r for r in allp if cond2(r)]
                print("  %-5s N=2^%d: %d feasible points; %d with neither quantity worse; %d meeting conditions 2+3"
                      % (fam, log2(N), len(allp), len(nd), len(good)))
                print("        best proof : %s  [%s]" % (fmt_pt(bp), bp["cfg"] if bp else ""))
                print("        best prover: %s  [%s]" % (fmt_pt(bv), bv["cfg"] if bv else ""))
                if good:
                    g = best(good, lambda r: (min(r["rp"], r["rv"]), r["rp"] + r["rv"]))
                    print("        best meeting 2+3: %s  [%s]" % (fmt_pt(g), g["cfg"]))
                summary[(policy, fam, N)] = dict(n=len(allp), nd=len(nd), good=len(good), best_proof=bp, best_prover=bv)
    print("=" * 118)
    print("PART 4. Decision (amended rule).  A configuration = (family, fields, regimes, rates, t_ood); beta and lambda_q are")
    print("        chosen per size.  YES needs at 2^20 a feasible point with proof <= 1.00, prover <= 1.00 and one <= 0.75, and")
    print("        a feasible point with proof <= 1.00 and prover <= 1.00 at 2^16 and at 2^24 for the same configuration.")
    decision = {}
    for policy in ("f1", "cu"):
        for label, allowed in (("brief configurations L1-L3", BRIEF_FAMS), ("UD controls", REF_FAMS)):
            W = decide(res, policy, allowed)
            yes = [w for w in W if w["ok16"] and w["ok24"]]
            print("  policy %s, %s: %d meet conditions 1-3 at 2^20; %d also meet condition 2 at 2^16 and 2^24"
                  % (policy, label, len(W), len(yes)))
            for fam in allowed:
                Y = [w for w in yes if w["cfg"].startswith(fam + "|")]
                if not Y:
                    continue
                Yb = sorted(Y, key=lambda w: (min(w["b20"]["rp"], w["b20"]["rv"]), w["b20"]["rp"] + w["b20"]["rv"]))
                print("    %s: %d YES configurations; best five at 2^20:" % (fam, len(Y)))
                for w in Yb[:5]:
                    print("      %-34s 2^20 %s" % (w["cfg"], fmt_pt(w["b20"])))
                    print("      %-34s 2^16 %s" % ("", fmt_pt(w["b16"])))
                    print("      %-34s 2^24 %s" % ("", fmt_pt(w["b24"])))
                    ctl = control_of(w["cfg"]) if fam in BRIEF_FAMS else None
                    if ctl:
                        cp = res.get((2 ** 20, ctl, policy), [])
                        print("      %-34s UD control %s at 2^20: %s" % ("", ctl, fmt_pt(cp[0] if cp else None)))
            decision[(policy, label)] = [w["cfg"] for w in yes]
    highest_rate(res, base)
    out = dict(base={str(N): dict(proof=base[N]["M"]["proof"], reads=base[N]["M"]["reads"],
                                  proxy=str(base[N]["M"]["proxy"]), lam=base[N]["lam"], tot_cu=str(base[N]["tot_cu"]),
                                  tot_f1=str(base[N]["tot_f1"])) for N in SIZES},
               decision={"%s / %s" % k: v for k, v in decision.items()})
    pts = []
    for (N, c, pol), L in res.items():
        for r in L:
            rr = {k: (str(v) if isinstance(v, Q) else v) for k, v in r.items()}
            rr.update(N=N, policy=pol)
            pts.append(rr)
    out["points"] = pts
    if JSON_PATH:
        with open(JSON_PATH, "w") as f:
            json.dump(out, f, indent=0, default=str, sort_keys=True)
    return decision


JOBS, JSON_PATH = 1, None

if __name__ == "__main__":
    _args = sys.argv[1:]
    if "--jobs" in _args:
        _i = _args.index("--jobs")
        JOBS = int(_args[_i + 1])
        del _args[_i:_i + 2]
    JSON_PATH = _args[0] if _args else None
    main()
