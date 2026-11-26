#!/usr/bin/env python3
"""LD_STUDY v2: can Bizook support list decoding, and is it worth building?  (evidence/LD_STUDY/BRIEF.md, amendment 2)

v2 (after amendment 2): matched baselines U1/U2, derived per-oracle fields (extension-field masks packed into base-field
cells of W1), a whole-prover cost model (field operations by field, Merkle hashing, sampling, OOD work) with a unit-cost
sensitivity grid, and the two verdicts of BRIEF section 2.  v1 (encoding-only proxy, amendment-1 rule) is kept verbatim
as ld_study_v1.py / ld_study_v1.out.

Exact-rational parameter study.  Stdlib only, deterministic, no network, reads no file.
Run from the repository root (stdout is byte-identical for any --jobs value; progress goes to stderr):

    python3 -I evidence/LD_STUDY/ld_study.py --jobs 7 <scratch>/ld_points.json > evidence/LD_STUDY/ld_study.out

The optional last argument writes every feasible point (with its cost counts) as JSON, about 200 MB, not kept in the
repository; RESULT.md's extra per-configuration checks were computed from it with this module's best_class/cost_of.
Serial (no --jobs) takes roughly 30-60 minutes; --jobs 7 a few minutes on 8 cores.

Every formula is documented in evidence/LD_STUDY/INPUTS.md (same section letters).  Exactness: every inequality that
decides feasibility (error <= 2^-100), a ceiling, a query count, a radius or a list size is decided in exact
integer/rational arithmetic (floats only give starting guesses that exact tests then correct, and printed log2s).  The
whole-prover cost estimates of section C2 are computed in floating point: they are estimates, and every
classification threshold they feed (0.75, 1.00) is reported with its sensitivity range.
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

NOOODW1 = False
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
    kpack = cfg.eF // cfg.e0                              # [E:B]; 1 for single-field configurations
    ood0 = m * cfg.t_ood if (cfg.reg0 == "LD" and not NOOODW1) else 0       # private-zero-evader cells (E) for W1's OOD, inside msg1
    # msg1 = (witness in the symbol field of W1 | front masks and tail (3l+1 cells of the challenge field) | OOD cells);
    # an E-valued cell occupies [E:B] cells of a base-field W1 (INPUTS.md D.5, per-oracle fields)
    N1 = nq + (3 * lm + 1) * kpack + ood0 * kpack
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
    if st[0]["reg"] == "LD" and not NOOODW1:   # OOD for W1 (Zook Lemma 9.1; zero-evader: column polys of degree <= K0-1 at x in F)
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


# ----------------------------------------------------------------------------------------------------------------
# C2. Whole-prover cost model (v2, BRIEF section 4 as amended; INPUTS.md section C2).  Counts by operation kind:
#     'b' base x base multiplication (symbol field of W1), 'm' extension x base (or the same field), 'e' challenge-field
#     multiplication, 'bf:<e>' one additive-FFT butterfly on e-bit symbols (1 M + 2 A), 'H' one 64-byte hash compression,
#     'nnz_b'/'nnz_m' per nonzero of the constraint matrices.  Estimates only.
# ----------------------------------------------------------------------------------------------------------------

def cost_counts(P):
    cfg = P["cfg"]
    st = P["stages"]
    lm = P["lm"]
    nq = P["N"] - P_PUBLIC
    eF = cfg.eF
    sbE = eF // 8
    last = st[-1]
    C = {}

    def add(cat, kind, x):
        C.setdefault(cat, {})
        C[cat][kind] = C[cat].get(kind, 0) + x
    two_l = 2 ** lm
    # 1. witness and matrix-vector: Az, Bz, Cz (nnz, witness field); r_A, r_B, r_C = eq_alpha-weighted rows (nnz, mixed);
    #    eq(alpha) table 2^l; sigma1 combination 3q (B01 v1.2 section 5.1 R1.a, post-eta)
    add("witness_mv", "nnz_b", 1)
    add("witness_mv", "nnz_m", 1)
    add("witness_mv", "e", two_l + 3 * nq)
    # 2. front-end masked cubic sumcheck (B01 Lemma F: 8 M per pair + 4 M per pair to fold 4 tables, eq(tau) table).
    #    Round 1 multiplies witness-field tables A,B,C (4 products) and the eq table (4 products); its fold binds the
    #    witness tables with an extension challenge (3 mixed) and the eq table (1); later rounds are extension-only.
    pairs1 = two_l // 2
    add("front_sumcheck", "e", two_l + pairs1 + 12 * (pairs1 - 1) + 3 * lm)
    add("front_sumcheck", "b", 4 * pairs1)
    add("front_sumcheck", "m", 4 * pairs1 + 3 * pairs1)
    # 3. encoding of every oracle (LCH14: (n/2) ceil(log2 K) butterflies), in the oracle's symbol field
    for x in st:
        add("encoding", "bf:%d" % x["e_sym"], x["m"] * (x["n"] // 2) * clog2(x["K"]))
    add("encoding", "bf:%d" % eF, 2 * (P["n2"] // 2) * clog2(P["K2"]) + (last["n"] // 2) * clog2(last["K"]))
    # 4. hashing: salted Merkle leaves (16-byte salt + row) and n-1 two-to-one nodes per oracle; Fiat-Shamir absorption
    def tree(n, width, sb):
        return n * cdiv(16 + width * sb, 64) + (n - 1)
    hc = sum(tree(x["n"], x["m"], x["e_sym"] // 8) for x in st) + 2 * tree(P["n2"], 1, sbE) + tree(last["n"], 1, sbE)
    M = metrics_light(P)
    hc += cdiv(M["explicit"] * sbE + 32 * (P["S"] + 3), 64)
    add("hashing", "H", hc)
    # 5. sampling: pads, masks, blinders, OOD private cells, salts; a PRG costs one compression per 32 output bytes
    rnd = sum(x["m"] * x["kappa"] * (x["e_sym"] // 8) for x in st)
    rnd += ((3 * lm + 1) + 2 + 2 * P["sum_mu"] + P["kap2"] + last["K"] + P["K2"] + P["ood0"] + P["ood_aux"]) * sbE
    rnd += 16 * (sum(x["n"] for x in st) + 2 * P["n2"] + last["n"])
    add("sampling", "H", cdiv(rnd, 32))
    # 6. fold sumchecks (B01 P-fold 4 (m'/2) K per round), kernel updates, sigma2 updates, blinders and terminal
    for s_, x in enumerate(st):
        mp = x["m"]
        for j in range(1, x["mu"] + 1):
            half = mp // 2
            ip, ff, fk = 2 * half * x["K"], half * x["K"], half * x["K"]
            if s_ == 0 and j == 1 and x["e_sym"] != eF:
                add("fold_sumcheck", "m", ip + ff)
                add("fold_sumcheck", "e", fk)
            else:
                add("fold_sumcheck", "e", ip + ff + fk)
            mp = half
    for x in st[:-1]:
        pw = x["t"] * (x["K"] + clog2(x["K"]) + 2 * x["d"])
        tr = (x["n"] // 2) * clog2(x["K"])
        if pw <= tr:
            add("fold_sumcheck", "e", pw)
        else:
            add("fold_sumcheck", "bf:%d" % eF, tr)
    add("fold_sumcheck", "e", P["S"] * P["K2"] + 3 * (last["K"] + P["K2"]))
    # 7. out-of-domain evaluations: basis values at x (K) and every column at x (m K), per sample; W2: 2 K2
    for x in st:
        if x["reg"] == "LD":
            add("ood", "e", cfg.t_ood * x["K"])
            add("ood", "m" if x["e_sym"] != eF else "e", cfg.t_ood * x["m"] * x["K"])
    if cfg.rega == "LD":
        add("ood", "e", 2 * cfg.t_ood * P["K2"])
    # 8. opening generation: copies only (no arithmetic, no hashing)
    add("opening", "copy", 0)
    return C


def metrics_light(P):
    cfg = P["cfg"]
    st = P["stages"]
    ood_answers = sum(x["m"] * cfg.t_ood for x in st if x["reg"] == "LD") + (cfg.t_ood if cfg.rega == "LD" else 0)
    return dict(explicit=3 * P["lm"] + 3 + 2 * P["sum_mu"] + 1 + st[-1]["K"] + P["K2"] + ood_answers)


MULT_MODELS = ("school", "karatsuba", "clmul", "linear")


def mult_cost(e, model):
    """bit operations of one GF(2^e) multiplication; all models agree at e = 128 (B01's 33,045)."""
    if model == "school":
        return M_school(e)
    base = M_school(128)
    if model == "karatsuba":
        return base * (e / 128) ** 1.584962500721156
    if model == "clmul":
        return base * cdiv(e, 64) ** 2 / 4
    if model == "linear":
        return base * e / 128
    raise ValueError(model)


class Scenario:
    def __init__(self, model="school", mixed="coord", h=4, nnz=6, twiddle="F"):
        self.model, self.mixed, self.h, self.nnz, self.twiddle = model, mixed, h, nnz, twiddle

    def key(self):
        return "%s/%s/h%d/nnz%dN/tw%s" % (self.model, self.mixed, self.h, self.nnz, self.twiddle)


PRIMARY = Scenario()
SCENARIOS = [Scenario(mo, mi, h, z, tw) for mo in MULT_MODELS for mi in ("coord", "full") for h in (1, 4, 16, 64)
             for z in (3, 6, 12) for tw in ("F", "P")]


def cost_total(C, e0, eF, N, sc):
    """total and per-category prover cost in bit operations under scenario sc."""
    Mb = mult_cost(e0, sc.model)
    Me = mult_cost(eF, sc.model)
    Mm = (eF // e0) * Mb if sc.mixed == "coord" else Me
    H = sc.h * M_school(128)
    nnz = sc.nnz * N

    def bf(e):
        if sc.twiddle == "F":
            return mult_cost(e, sc.model) + 2 * e
        return (e // 32) * mult_cost(32, sc.model) + 2 * e       # domain inside GF(2^32): e/32 coordinate products
    out = {}
    for cat, kinds in C.items():
        c = 0.0
        for kind, x in kinds.items():
            if kind == "nnz_b":
                c += x * nnz * Mb
            elif kind == "nnz_m":
                c += x * nnz * Mm
            elif kind == "b":
                c += x * Mb
            elif kind == "m":
                c += x * Mm
            elif kind == "e":
                c += x * Me
            elif kind == "H":
                c += x * H
            elif kind.startswith("bf:"):
                c += x * bf(int(kind[3:]))
        out[cat] = c
    out["total"] = sum(out.values())
    return out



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
# PART 3. Sweep: every configuration at three sizes and two ledger policies; matched baselines (v2)
# ----------------------------------------------------------------------------------------------------------------

BETAS = ["min"] + list(range(101, 113)) + [114, 116, 118, 120, 124, 128, 136, 144, 160, 176] + ["max"]
RATES = [2, 4, 8]
BRIEF_FAMS = ("L1", "L2", "L3")
UD_FAMS = ("Urate", "U1", "U2")
LAYOUTS = [(128, 128), (160, 160), (192, 192), (64, 128), (64, 192), (32, 128), (32, 192)]


def families():
    out = []
    R3 = [(a, b, c) for a in RATES for b in RATES for c in RATES]
    for eF in (160, 192):                                   # L1: one larger field, LD at every level
        for (r0, r1, ra) in R3:
            for rega in ("UD", "LD"):
                out.append(Cfg("L1", eF, eF, "LD", "LD", rega, r0, r1, ra, 1))
    for e0 in (64, 32):                                     # L2: base-field level-0 symbols, extension challenges
        for eF in (128, 192):
            for (r0, r1, ra) in R3:
                for rega in ("UD", "LD"):
                    for to in ((1, 2) if eF == 128 else (1,)):
                        out.append(Cfg("L2", eF, e0, "LD", "LD", rega, r0, r1, ra, to))
    for reg1 in ("LD", 13, 9):                              # L3: UD level 0; LD at all or at the short later levels
        for (r0, r1, ra) in R3:
            for rega in ("UD", "LD"):
                for to in (1, 2):
                    out.append(Cfg("L3", 128, 128, "UD", reg1, rega, r0, r1, ra, to))
    for (r0, r1, ra) in R3:                                 # UD in every layout, every rate (rate (4,4,4) = SPEC rule)
        out.append(Cfg("Urate", 128, 128, "UD", "UD", "UD", r0, r1, ra, 0))
        for eF in (160, 192):
            out.append(Cfg("U1", eF, eF, "UD", "UD", "UD", r0, r1, ra, 0))
        for e0 in (64, 32):
            for eF in (128, 192):
                out.append(Cfg("U2", eF, e0, "UD", "UD", "UD", r0, r1, ra, 0))
    return out


def matched_cfg(e0, eF):
    """the matched unique-decoding baseline: SPEC v3.4 rule (rates 1/4) in the same field layout."""
    if (e0, eF) == (128, 128):
        return Cfg("Urate", 128, 128, "UD", "UD", "UD", 4, 4, 4, 0)     # = U (same profile rule)
    if e0 == eF:
        return Cfg("U1", eF, eF, "UD", "UD", "UD", 4, 4, 4, 0)
    return Cfg("U2", eF, e0, "UD", "UD", "UD", 4, 4, 4, 0)


def is_ud(cfg):
    return cfg.reg0 == "UD" and cfg.reg1 == "UD" and cfg.rega == "UD"


def point_record(P, lam, tot, policy):
    M = metrics(P)
    st = P["stages"]
    return dict(cfg=P["cfg"].short(), fam=P["cfg"].fam, e0=P["cfg"].e0, eF=P["cfg"].eF, N=P["N"], beta=P["beta"],
                lam=lam, policy=policy, total=tot, total_log2=lg(tot), proof=M["proof"], reads=M["reads"],
                leaves=M["leaves"], sym=M["sym_bytes"], path=M["path_bytes"], msg=M["msg_bytes"], zk=M["zk_cells"],
                oracle=M["oracle_cells"], enc_proxy=M["proxy"], counts=cost_counts(P),
                t=[x["t"] for x in st], n=[x["n"] for x in st], K=[x["K"] for x in st], e=[x["e"] for x in st],
                reg=[x["reg"] for x in st], L=[x["L"] for x in st], mu=[x["mu"] for x in st], S=P["S"],
                t2=P["t2"], n2=P["n2"], K2=P["K2"], e2=P["e2"], L2=P["L2"],
                terms=[(a, str(b)) for a, b in ledger(P, policy)])


def run_cfg(N, cfg, policy):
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
        pts.append(point_record(P, lam, tot, policy))
    return pts


_W = {}


def _init_worker():
    _W["fams"] = families()


def _work(task):
    N, i = task
    cfg = _W["fams"][i]
    return [((N, cfg.short(), pol), run_cfg(N, cfg, pol)) for pol in ("f1", "cu")]


def sweep(fams, log=None, jobs=1):
    """order of results is the fixed task order (N outer, configuration inner) for any number of jobs."""
    tasks = [(N, i) for N in SIZES for i in range(len(fams))]
    res = {}
    if jobs <= 1:
        for k, (N, i) in enumerate(tasks):
            for pol in ("f1", "cu"):
                res[(N, fams[i].short(), pol)] = run_cfg(N, fams[i], pol)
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


# ----------------------------------------------------------------------------------------------------------------
# PART 4. Performance classification (BRIEF section 2.2) and the scientific verdict (section 2.1)
# ----------------------------------------------------------------------------------------------------------------

CLASSES = ("YES", "PROOF-SIZE WIN ONLY", "BREAK-EVEN", "TRADE-OFF", "NONE")
CLASS_TEXT = {"YES": "YES, worth prototyping under these assumptions", "PROOF-SIZE WIN ONLY": "PROOF-SIZE WIN ONLY",
              "BREAK-EVEN": "BREAK-EVEN", "TRADE-OFF": "TRADE-OFF",
              "NONE": "NO qualifying configuration among those studied"}


_COST_CACHE = {}


def cost_of(r, sc=PRIMARY):
    key = (r["cfg"], r["N"], r["policy"], str(r["beta"]), r["lam"], sc.key())
    v = _COST_CACHE.get(key)
    if v is None:
        v = cost_total(r["counts"], r["e0"], r["eF"], r["N"], sc)["total"]
        _COST_CACHE[key] = v
    return v


def sens_range(r, b):
    """largest change of the cost ratio over the unit-cost grid (the 'stated sensitivity range')."""
    r0 = cost_of(r) / cost_of(b)
    return max(abs(cost_of(r, sc) / cost_of(b, sc) - r0) for sc in SCENARIOS)


def classify(r, b, sc=PRIMARY, s=None):
    rp = r["proof"] / b["proof"]
    rc = cost_of(r, sc) / cost_of(b, sc)
    if rc <= 0.75 and rp <= 1:
        return "YES", rp, rc
    if rp <= 0.75 and rc <= 1:
        return "PROOF-SIZE WIN ONLY", rp, rc
    if abs(1 - rp) < 0.25 and abs(1 - rc) < 0.25:
        if max(rp, rc) <= 1:
            return "BREAK-EVEN", rp, rc
        if s is None:
            s = sens_range(r, b)
        if max(rp, rc) <= 1 + s:
            return "BREAK-EVEN", rp, rc
    if (rp < 1 < rc) or (rc < 1 < rp):
        return "TRADE-OFF", rp, rc
    return "NONE", rp, rc


def best_class(pts, b, sc=PRIMARY):
    """highest-priority class any point reaches, and the point (YES: least cost; PROOF: least bytes; else least
    max(ratio))."""
    found = {}
    for r in pts:
        c, rp, rc = classify(r, b, sc, s=0.0 if sc is not PRIMARY else None)
        key = {"YES": rc, "PROOF-SIZE WIN ONLY": rp}.get(c, max(rp, rc))
        if c not in found or key < found[c][0]:
            found[c] = (key, r, rp, rc)
    for c in CLASSES:
        if c in found:
            return c, found[c][1], found[c][2], found[c][3]
    return "NONE", None, None, None


def fmt(r, b=None, U=None):
    if r is None:
        return "no feasible point"
    s = "[%s] beta=%s lam=%d err=2^%.3f reads=%d bytes=%d" % (r["cfg"], r["beta"], r["lam"], r["total_log2"],
                                                              r["reads"], r["proof"])
    if b is not None:
        s += " | vs matched: proof x%.4f cost x%.4f" % (r["proof"] / b["proof"], cost_of(r) / cost_of(b))
    if U is not None:
        s += " | vs U: proof x%.4f cost x%.4f" % (r["proof"] / U["proof"], cost_of(r) / cost_of(U))
    s += " | t=%s n=2^%s reg=%s L=%s W2(2^%d,t%d,L%d) zk=%d" % (
        r["t"], [clog2(x) for x in r["n"]], "".join(x[0] for x in r["reg"]), r["L"], clog2(r["n2"]), r["t2"], r["L2"],
        r["zk"])
    return s


def breakdown(r):
    c = cost_total(r["counts"], r["e0"], r["eF"], r["N"], PRIMARY)
    return " ".join("%s %.3e" % (k, c.get(k, 0.0)) for k in ("witness_mv", "front_sumcheck", "encoding", "hashing", "sampling",
                                                    "fold_sumcheck", "ood", "opening", "total"))


def field_table():
    print("=" * 118)
    print("PART 0. Field of every oracle and opened value (derived; INPUTS.md D.5).  B = symbol field of W1, E = challenge")
    print("        field.  Every fold uses an E-challenge, so every vector after the first fold is E-valued.")
    rows = [("W1 = O_0 rows (opened)", "B: witness in B; front masks/tail and W1's OOD cells are E-valued, packed as [E:B] B-cells"),
            ("O_s, s >= 1 (folded with E-challenges)", "E"),
            ("pads of O_0 / of O_s, s >= 1", "B / E"),
            ("W2 (rho1, rho2, pi, sigma, fold-mask coins, OOD cells)", "E (rho must hide E-valued a = Az~(alpha), b)"),
            ("G_a, G2 (blinders), u_a, u2 (terminal, in clear)", "E"),
            ("front messages, (T,U), mu~, fold (c0,c2), mu'", "E"),
            ("OOD answers (evaluations at x in E)", "E"),
            ("Merkle leaf of O_0 / of every other oracle", "m0 B-symbols / m_s or 1 E-symbols, + 16-byte salt")]
    for a, b in rows:
        print("  %-58s %s" % (a, b))
    print("  Layouts: U, L3: B = E = GF(2^128).  L1, U1: B = E = GF(2^160) or GF(2^192).  L2, U2: B in {GF(2^32), GF(2^64)},")
    print("  E in {GF(2^128), GF(2^192)}; B is a subfield of E in all four (32, 64 divide 128 and 192).  GF(2^128) is not a")
    print("  subfield of GF(2^160) or GF(2^192) (128 divides neither).")


def main():
    field_table()
    base = part1()
    part2()
    print("=" * 118)
    print("PART 3. Sweep.  %s.  Rates 1/2,1/4,1/8 independently at level 0 / levels >= 1 / aux; aux UD or LD; t_ood in"
          % "L1 (2^160/2^192), L2 (B in 2^32/2^64, E in 2^128/2^192), L3 (GF(2^128), UD level 0; LD at all, at messages <= 2^13 or <= 2^9); UD in every layout")
    print("        {1,2} over 2^128; radius by beta in %s; lambda_q least meeting 2^-100 per ledger policy." % BETAS)
    fams = families()
    res = sweep(fams, log=sys.stderr, jobs=JOBS)
    # matched baselines (SPEC rule in each layout), per policy and size
    MB = {}
    for (e0, eF) in LAYOUTS:
        bc = matched_cfg(e0, eF)
        for pol in ("f1", "cu"):
            for N in SIZES:
                L = res.get((N, bc.short(), pol), [])
                MB[(e0, eF, pol, N)] = L[0] if L else None
    print("-" * 118)
    print("  Matched unique-decoding baselines (SPEC v3.4 rule in each layout; ledger policy cu, i.e. both ledgers):")
    for (e0, eF) in LAYOUTS:
        for N in SIZES:
            b = MB[(e0, eF, "cu", N)]
            U = MB[(128, 128, "cu", N)]
            print("    layout B=2^%d E=2^%d N=2^%d: %s" % (e0, eF, log2(N), fmt(b, U=U)))
            if b is not None:
                print("        cost breakdown (bit-ops, primary unit costs): %s" % breakdown(b))
    # scientific verdict
    print("=" * 118)
    print("PART 4a. Scientific verdict input: feasible list-decoding configurations (error <= 2^-100 with the theorems of")
    print("         INPUTS.md B) per family, size and ledger policy.")
    feas = {}
    for pol in ("f1", "cu"):
        for fam in BRIEF_FAMS:
            for N in SIZES:
                cs = set(c for (NN, c, p), L in res.items() if NN == N and p == pol and c.startswith(fam + "|") and L)
                feas[(pol, fam, N)] = len(cs)
            print("    policy %s %s: configurations with a feasible point at 2^16 / 2^20 / 2^24: %d / %d / %d"
                  % (pol, fam, feas[(pol, fam, 2 ** 16)], feas[(pol, fam, 2 ** 20)], feas[(pol, fam, 2 ** 24)]))
    supported = any(feas[(pol, fam, N)] for pol in ("f1", "cu") for fam in BRIEF_FAMS for N in SIZES)
    print("  => scientific verdict (parameter arithmetic): %s" % ("SUPPORTED" if supported else "NOT SUPPORTED"))
    # performance classification
    print("=" * 118)
    print("PART 4b. Performance classification vs the MATCHED baseline (same layout, unique decoding, SPEC rule), primary")
    print("         unit costs %s; class at 2^20 and whether it flips at 2^16 / 2^24." % PRIMARY.key())
    verdicts = {}
    for pol in ("f1", "cu"):
        rows = []
        cfgs = sorted(set(c for (_, c, p) in res if p == pol and c.split("|")[0] in BRIEF_FAMS))
        for c in cfgs:
            e0 = int(c.split("|")[2][1:])
            eF = int(c.split("|")[1][1:])
            cls = {}
            for N in SIZES:
                b = MB[(e0, eF, pol, N)]
                pts = res.get((N, c, pol), [])
                cls[N] = best_class(pts, b) if b is not None and pts else ("NONE", None, None, None)
            stable = cls[2 ** 16][0] == cls[2 ** 20][0] == cls[2 ** 24][0]
            rows.append((c, cls, stable))
        verdicts[pol] = rows
        for fam in BRIEF_FAMS:
            R = [x for x in rows if x[0].startswith(fam + "|")]
            cnt = {}
            for c, cls, stable in R:
                key = cls[2 ** 20][0] if stable else "flips"
                cnt[key] = cnt.get(key, 0) + 1
            print("  policy %s %s: stable classes %s" % (pol, fam, dict(sorted(cnt.items()))))
        # overall
        overall = "NONE"
        for c_ in CLASSES:
            if any(stable and cls[2 ** 20][0] == c_ for _, cls, stable in rows):
                overall = c_
                break
        print("  policy %s OVERALL performance verdict: %s" % (pol, CLASS_TEXT[overall]))
        W = [x for x in rows if x[2] and x[1][2 ** 20][0] == overall]
        W.sort(key=lambda x: (x[1][2 ** 20][3] if overall == "YES" else x[1][2 ** 20][2]))
        for c, cls, _ in W[:8]:
            e0 = int(c.split("|")[2][1:])
            eF = int(c.split("|")[1][1:])
            for N in SIZES:
                k, r, rp, rc = cls[N]
                print("    %-30s 2^%d %-22s %s" % (c, log2(N), k, fmt(r, MB[(e0, eF, pol, N)], MB[(128, 128, pol, N)])))
            r20 = cls[2 ** 20][1]
            print("    %-30s cost breakdown at 2^20 (bit-ops): %s" % ("", breakdown(r20)))
            bb = MB[(e0, eF, pol, 2 ** 20)]
            print("    %-30s matched baseline breakdown:       %s" % ("", breakdown(bb)))
        # sensitivity of the winners
        if W:
            print("  Sensitivity of the class at 2^20 over %d unit-cost scenarios (models %s x mixed coord/full x hash"
                  % (len(SCENARIOS), "/".join(MULT_MODELS)))
            print("  1/4/16/64 M(128) x nnz 3/6/12 N x twiddles full/GF(2^32)), point re-selected per scenario:")
            for c, cls, _ in W[:8]:
                e0 = int(c.split("|")[2][1:])
                eF = int(c.split("|")[1][1:])
                tally = {}
                worst = None
                for sc in SCENARIOS:
                    per = []
                    for N in SIZES:
                        b = MB[(e0, eF, pol, N)]
                        per.append(best_class(res.get((N, c, pol), []), b, sc)[0])
                    key = per[1] if per[0] == per[1] == per[2] else "flips"
                    tally[key] = tally.get(key, 0) + 1
                    k20 = best_class(res.get((2 ** 20, c, pol), []), MB[(e0, eF, pol, 2 ** 20)], sc)
                    if k20[0] != cls[2 ** 20][0] and worst is None:
                        worst = (sc.key(), k20)
                print("    %-30s %s%s" % (c, dict(sorted(tally.items())),
                                          "" if worst is None else " ; first scenario whose 2^20 class differs: %s -> %s "
                                          "(proof x%.3f cost x%.3f)" % (worst[0], worst[1][0], worst[1][2] or 0,
                                                                        worst[1][3] or 0)))
    # near-YES configurations: YES at some size under the primary unit costs
    print("=" * 118)
    print("PART 4d. Configurations reaching YES at some size (primary unit costs): class and ratios per size vs the matched")
    print("         baseline; range of the 2^20 cost ratio over the %d-scenario grid at the primary point; tally of the" % len(SCENARIOS))
    print("         configuration's class over the grid (stable class, or 'flips'), the point re-selected per scenario.")
    for pol in ("cu", "f1"):
        rows = [(c, cls) for c, cls, _ in verdicts[pol] if any(cls[N][0] == "YES" for N in SIZES)]
        rows.sort(key=lambda x: (-[x[1][N][0] for N in SIZES].count("YES"), x[1][2 ** 20][3] or 9))
        print("  policy %s: %d configurations reach YES at some size; none is YES at all three sizes: %s"
              % (pol, len(rows), not any(all(cls[N][0] == "YES" for N in SIZES) for _, cls in rows)))
        for c, cls in rows[:10]:
            e0 = int(c.split("|")[2][1:])
            eF = int(c.split("|")[1][1:])
            print("    %-30s %s" % (c, " | ".join("2^%d %s proof x%.3f cost x%.3f" % (
                log2(N), cls[N][0], cls[N][2] or 0, cls[N][3] or 0) for N in SIZES)))
            r20, b20 = cls[2 ** 20][1], MB[(e0, eF, pol, 2 ** 20)]
            if r20 is not None:
                rcs = [(cost_of(r20, sc) / cost_of(b20, sc), sc.key()) for sc in SCENARIOS]
                lo, hi = min(rcs), max(rcs)
                r16 = cls[2 ** 16][1]
                b16 = MB[(e0, eF, pol, 2 ** 16)]
                rc16 = [(cost_of(r16, sc) / cost_of(b16, sc), sc.key()) for sc in SCENARIOS] if r16 is not None else []
                print("    %-30s 2^20 cost ratio over the grid: %.3f (%s) .. %.3f (%s); 2^16: %s"
                      % ("", lo[0], lo[1], hi[0], hi[1],
                         "%.3f .. %.3f" % (min(rc16)[0], max(rc16)[0]) if rc16 else "n/a"))
                tally = {}
                for sc in SCENARIOS:
                    per = [best_class(res.get((N, c, pol), []), MB[(e0, eF, pol, N)], sc)[0] for N in SIZES]
                    key = per[1] if per[0] == per[1] == per[2] else "flips(%s)" % "/".join(x[:5] for x in per)
                    tally[key] = tally.get(key, 0) + 1
                print("    %-30s class over the grid: %s" % ("", dict(sorted(tally.items(), key=lambda kv: -kv[1]))))
    # best for prover cost and for proof size per family (primary), vs matched and vs U
    print("=" * 118)
    print("PART 4c. Best point for prover cost and best for proof size, per family and size (primary unit costs, policy cu).")
    for fam in BRIEF_FAMS + UD_FAMS:
        for N in SIZES:
            allp = []
            for (NN, c, p), L in res.items():
                if NN == N and p == "cu" and c.startswith(fam + "|"):
                    allp.extend(L)
            if not allp:
                print("  %-5s 2^%d: no feasible point" % (fam, log2(N)))
                continue
            U = MB[(128, 128, "cu", N)]
            def rel(r):
                return MB[(r["e0"], r["eF"], "cu", N)]
            bc = min(allp, key=lambda r: (cost_of(r) / cost_of(rel(r)), r["proof"] / rel(r)["proof"]))
            bp = min(allp, key=lambda r: (r["proof"] / rel(r)["proof"], cost_of(r) / cost_of(rel(r))))
            print("  %-5s 2^%d best cost : %s" % (fam, log2(N), fmt(bc, rel(bc), U)))
            print("  %-5s 2^%d best bytes: %s" % (fam, log2(N), fmt(bp, rel(bp), U)))
    highest_rate(res)
    out = dict(baselines={"%d/%d/%s/%d" % k: v for k, v in MB.items()}, points=[])
    for (N, c, pol), L in res.items():
        out["points"].extend(L)
    if JSON_PATH:
        with open(JSON_PATH, "w") as f:
            json.dump(out, f, default=str, sort_keys=True)
    return verdicts


def highest_rate(res):
    print("=" * 118)
    print("PART 5. Highest rate at which list decoding needs no more queries than U at its own rate (1/4).  Least query")
    print("        count over feasible LD points (policy f1) whose level class uses that rate; U's count in brackets.")
    for N in SIZES:
        U = res[(N, matched_cfg(128, 128).short(), "cu")][0]
        u0, ul, ua = U["t"][0], U["t"][-1], U["t2"]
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


JOBS, JSON_PATH = 1, None

if __name__ == "__main__":
    _args = sys.argv[1:]
    if "--jobs" in _args:
        _i = _args.index("--jobs")
        JOBS = int(_args[_i + 1])
        del _args[_i:_i + 2]
    JSON_PATH = _args[0] if _args else None
    main()
