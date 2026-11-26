#!/usr/bin/env python3
"""B01 independent review -- closed-form re-derivation (review_costs.py).

Independent of evidence/B01/costs_check.py: this script does NOT import B01's script, g03_params.py
or e00_costs.py.  It parses the Lean profile DATA in Bizook/Capstone/TargetsProfiles.lean with its own
parser, rebuilds the frozen Lean schedule from the InterfacesRev2 definitions (schedule, RoundKind.cells,
queriesOf, readBound, oracleCells, Coins, SimCoins), and evaluates the REVIEWER'S OWN operation counts
for the efficient prover / verifier / extractor / simulator.  It then compares them with the numbers
printed in evidence/B01/B01.md (hard-coded below as B01_*) and with the SPEC v3.3.1 numbers.

Nothing here is a proof.  Counts are field multiplications (M) unless stated; additions are not tallied.
No timing, no byte count, no Rust number.  Stdlib only; deterministic; writes nothing.

Run from the lake root:  python3 -I evidence/B01_review/scripts/review_costs.py
"""
import math
import os
import re
import sys
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", "..", ".."))
LEAN_PROFILES = os.path.join(ROOT, "Bizook", "Capstone", "TargetsProfiles.lean")
P_PUB = 64
FIELD_BITS = 128
RESULTS = []          # (label, ok)


def check(label, ok):
    RESULTS.append((label, bool(ok)))
    print("    [%s] %s" % ("OK" if ok else "MISMATCH", label))


def clog2(n):
    """Nat.clog 2 n (least k with 2^k >= n); clog2(0) = clog2(1) = 0"""
    k = 0
    while (1 << k) < n:
        k += 1
    return k


def ilog2_exact(n):
    k = n.bit_length() - 1
    assert 1 << k == n, n
    return k


# ---------------------------------------------------------------------------------------------
# 1. Lean profile data (own parser; field order of `lv μ B κ C n rad t`)
# ---------------------------------------------------------------------------------------------
class Lvl:
    def __init__(self, mu, B, kap, C, n, rad, t):
        self.mu, self.B, self.kap, self.C, self.n, self.rad, self.t = mu, B, kap, C, n, rad, t
        self.m = 1 << mu
        self.K = B + kap + C
        self.d = ilog2_exact(n)


class Shp:
    def __init__(self, name, lv, kap2, n2, rad2, t2):
        self.name, self.lv = name, lv
        self.kap2, self.n2, self.rad2, self.t2 = kap2, n2, rad2, t2
        self.S = len(lv)
        self.sumMu = sum(l.mu for l in lv)
        self.K2 = kap2 + 4 + 2 * self.sumMu
        self.d2 = ilog2_exact(n2)
        self.NS = lv[-1].K


def parse_profiles(path):
    txt = open(path, encoding="utf-8").read()
    out = {}
    for blk in re.finditer(r"def (\w+) : Shape where(.*?)aux := \{(.*?)\}", txt, re.S):
        name, body, aux = blk.group(1), blk.group(2), blk.group(3)
        lv = [Lvl(*map(int, g)) for g in re.findall(r"lv\s+(\d+)\s+(\d+)\s+(\d+)\s+(\d+)\s+(\d+)\s+(\d+)\s+(\d+)", body)]
        a = dict(re.findall(r"(κ2|n2|rad2|t2)\s*:=\s*(\d+)", aux))
        out[name] = Shp(name, lv, int(a["κ2"]), int(a["n2"]), int(a["rad2"]), int(a["t2"]))
    return out


EXP = {"smr16": 16, "smr19": 19, "smr20": 20, "smr23": 23, "smr24": 24, "smr24fb": 24}


# ---------------------------------------------------------------------------------------------
# 2. Admissibility (InterfacesRev2: LevelAdm, StepAdm, Level0Adm, AuxAdm, RSLevel 128, RSAux 128)
# ---------------------------------------------------------------------------------------------
def adm(sh, N1):
    ok = True
    for l in sh.lv:
        ok &= l.K <= l.n and l.rad < l.n and 1 <= l.t <= l.kap and 1 <= l.B            # LevelAdm
        ok &= l.d >= 1 and l.d + 1 <= FIELD_BITS and l.rad > 0 and 2 * l.rad + l.K <= l.n  # RSLevel
        ok &= (l.B & (l.B - 1)) == 0 and 1 <= l.kap <= l.B
    ok &= sh.K2 <= sh.n2 and sh.rad2 < sh.n2 and 1 <= sh.t2 <= sh.kap2                   # AuxAdm
    ok &= sh.d2 >= 1 and sh.rad2 > 0 and 2 * sh.rad2 + sh.K2 <= sh.n2                     # RSAux
    l0 = sh.lv[0]
    ok &= N1 <= l0.m * (l0.B + l0.C)                                                      # Level0Adm
    for a, b in zip(sh.lv, sh.lv[1:]):
        ok &= b.m * b.B == a.B and a.kap + a.C <= b.m * b.C                               # StepAdm
    return ok


# ---------------------------------------------------------------------------------------------
# 3. Frozen schedule (InterfacesRev2 section 6) with cells and queriesOf; 'full' = read in full
# ---------------------------------------------------------------------------------------------
def schedule(ell, sh):
    l0, last = sh.lv[0], sh.lv[-1]
    R = []
    R.append(dict(k="commitW1", cells=l0.n * l0.m, q=l0.m * l0.t, explicit=0))
    R.append(dict(k="maskSum", cells=1, q=1, explicit=1))
    for _ in range(ell):
        R.append(dict(k="front", cells=3, q=3, explicit=3))
    R.append(dict(k="commitW2", cells=sh.n2, q=sh.t2, explicit=0))
    R.append(dict(k="gadget", cells=2, q=2, explicit=2))
    for s, l in enumerate(sh.lv):
        for _ in range(l.mu):
            R.append(dict(k="fold", cells=2, q=2, explicit=2))
        if s + 1 < sh.S:
            nx = sh.lv[s + 1]
            R.append(dict(k="switch", cells=nx.n * nx.m, q=nx.m * nx.t, explicit=0))
    # blinder string G_a || G2 || mu' : only mu' is read in full
    R.append(dict(k="blinders", cells=last.n + sh.n2 + 1, q=last.t + sh.t2 + 1, explicit=1))
    R.append(dict(k="terminal", cells=sh.NS + sh.K2, q=sh.NS + sh.K2, explicit=sh.NS + sh.K2))
    return R


def comm(ell, sh):
    R = schedule(ell, sh)
    L = sum(r["cells"] for r in R)
    E = sum(r["explicit"] for r in R)
    Q = sum(r["q"] for r in R)
    # verifier challenges (RoundKind.Chal): tau F^ell, eps, alpha_j, lambda, eta, theta, zeta (switches), gamma
    chal_f = ell + 1 + ell + 1 + 1 + sh.sumMu + sum(l.t for l in sh.lv[:-1]) + 1
    chal_i = sum(l.t for l in sh.lv[:-1]) + sh.lv[-1].t + sh.t2
    bits = FIELD_BITS * chal_f + sum(l.t * l.d for l in sh.lv) + sh.t2 * sh.d2
    coins = (3 * ell + 1) + 2 + sum(l.m * l.kap for l in sh.lv) + sum(2 * l.mu for l in sh.lv) \
        + sh.kap2 + sh.NS + sh.K2                                   # Coins type, InterfacesRev2:417
    simdim = (3 * ell + 1) + 2 + sum(l.t * l.m for l in sh.lv) + sum(2 * l.mu for l in sh.lv) \
        + sh.t2 + sh.NS + sh.K2                                     # SimCoins type, InterfacesRev2:617
    return dict(rounds=len(R), L=L, explicit=E, oracle=L - E, reads=Q, chal_f=chal_f, chal_i=chal_i,
                bits=bits, coins=coins, simdim=simdim)


def readBound(ell, sh):   # InterfacesRev2:623 verbatim
    return (3 * ell + 3 + 2 * sh.sumMu + sum(l.m * l.t for l in sh.lv) + 1 + sh.NS + sh.K2
            + sh.lv[-1].t + 2 * sh.t2)


def oracleCells(sh):      # InterfacesRev2:627 verbatim
    return (sh.lv[0].n * sh.lv[0].m + sh.n2 + sum(l.n * l.m for l in sh.lv[1:]) + sh.lv[-1].n + sh.n2)


# ---------------------------------------------------------------------------------------------
# 4. Reviewer's own operation counts
# ---------------------------------------------------------------------------------------------
def enc(n, K):          # LCH14 on zero-extended K-vector: (n/2) ceil(log2 K) multiplications
    return (n // 2) * clog2(K)


def prover_own(ell, q, sh):
    """returns (numeric multiplications, nnz coefficient, itemised dict). Reviewer's grouping:
    front pair = 8 M (c0: A0B0, E0*(.) ; c3: dA*dB, dE*(.) ; c2: E0*(dAdB), dA*B0, A0*dB, dE*(sum)) + 4 folds."""
    N = 1 << ell
    l0 = sh.lv[0]
    it = {}
    it["W1 encode m0*Enc(n0,K0)"] = l0.m * enc(l0.n, l0.K)
    it["eq(tau,.) table"] = N - 1
    it["front rounds (8+4 per pair, eps 3/round)"] = sum(12 * (1 << (ell - j - 1)) for j in range(ell)) + 3 * ell
    it["aux (rho1rho2, sigma) + (T,U)"] = 3 + 2
    it["W2 encode"] = enc(sh.n2, sh.K2)
    # sigma1 on msg1: eq(alpha,.) table, 3 per witness cell, front-mask cells: suffix products (ell),
    # alpha^2, alpha^3 (2 ell), alpha^e * suffix (3 ell), * eta^2 lam^2 (3 ell + 1), scalars (6)
    it["sigma1 (eq(alpha) + 3q + 9ell+7)"] = (N - 1) + 3 * q + 9 * ell + 7
    it["fold rounds sum 4 K_s (m_s - 1)"] = sum(4 * l.K * (l.m - 1) for l in sh.lv)
    ku = 0
    for l in sh.lv[:-1]:
        point = l.t * (2 * l.d + l.K)          # P-W 2d + scaled tree zeta*Bas(Q) (K)
        ku += min(point, enc(l.n, l.K))        # or transposed LCH14 (transposition principle)
    it["kernel updates min(pointwise, transposed)"] = ku
    it["O_{s+1} encodes (s>=1)"] = sum(l.m * enc(l.n, l.K) for l in sh.lv[1:])
    it["sigma2 updates (K2 + 2mu^2+2mu per stage)"] = sum(sh.K2 + 2 * l.mu * l.mu + 2 * l.mu for l in sh.lv)
    it["blinders Enc(n_{S-1},N_S)+Enc(n2,K2)+mu'"] = enc(sh.lv[-1].n, sh.NS) + enc(sh.n2, sh.K2) + sh.NS + sh.K2
    it["terminal u_a, u2"] = sh.NS + sh.K2
    nnz_coef = 2                                # A z, B z, C z (one pass) + r_A, r_B, r_C (one pass)
    return sum(it.values()), nnz_coef, it


def verifier_own(ell, q, sh):
    """V_in (proof-independent; Theta(N+nnz)) and V_pf (everything else) -- reviewer's counts for the
    LAY-DP factored-kernel algorithm (Lemma K), tight P-ev/P-vec/P-W counts."""
    N = 1 << ell
    vin = {}
    vin["eq(alpha,.) table"] = N - 1
    vin["E = prod(1+tau_i+alpha_i)"] = ell - 1
    vin["sigma1 combine (3q + 9ell + 7)"] = 3 * q + 9 * ell + 7
    vin["sigma2Init + per-stage sigma2Next"] = 4 + sum(sh.K2 + 2 * l.mu * l.mu + 2 * l.mu for l in sh.lv)
    vin["public kernel folds sum K_s(m_s-1)"] = sum(l.K * (l.m - 1) for l in sh.lv)
    vin["theta^2 per fold"] = sh.sumMu
    vin["alpha^2, alpha^3 per front round"] = 2 * ell
    vin["mu batch public part (lam zA0, lam zB0, lam^2, eta^2, eps E, lam^2 eps E zC0)"] = 7
    vpf = {}
    vpf["front recursion (3 per round)"] = 3 * ell
    vpf["mu batch (proof-dependent part)"] = 5
    vpf["fold recursion (2 per round)"] = 2 * sh.sumMu
    vpf["row folds z_q sum_s t_s (m_s-1)"] = sum(l.t * (l.m - 1) for l in sh.lv)
    vpf["switch: zeta z, P-W 2d, P-vec (K-B)"] = sum(l.t * (1 + 2 * l.d + (l.K - l.B)) for l in sh.lv[:-1])
    vpf["D folds sum_{s>=1} C_s(m_s-1)"] = sum(l.C * (l.m - 1) for l in sh.lv[1:])
    vpf["factored scalar updates 2 mu_s per term"] = sum(2 * l.mu * sum(x.t for x in sh.lv[:s])
                                                         for s, l in enumerate(sh.lv) if s >= 1)
    vpf["terminal factored terms P-ev on body (B per term)"] = sum(l.t for l in sh.lv[:-1]) * sh.lv[-1].B
    vpf["terminal <u_a,P+D> + <u2,s2> + gamma run"] = sh.NS + sh.K2 + 1
    last = sh.lv[-1]
    vpf["check 2: t(2d + N_S - 1 + 1)"] = last.t * (2 * last.d + sh.NS)
    vpf["check 3: t2(2d2 + K2 - 1 + 1)"] = sh.t2 * (2 * sh.d2 + sh.K2)
    dmax = max([l.d for l in sh.lv] + [sh.d2])
    vset = (2 * (dmax + 1) ** 2, dmax + 1)
    return vin, vpf, vset


def vpf_b01_formula(ell, sh):
    """B01.md section 6.4 V_pf formula, re-typed from the text (arithmetic check of B01's own numbers)"""
    S, last = sh.S, sh.lv[-1]
    v = 5 * ell + 8 + 2 * sh.sumMu + sum(l.t * (l.m - 1) for l in sh.lv)
    v += sum(l.t * (2 * l.d + (l.K - l.B) + clog2(l.K - l.B) + 2) for l in sh.lv[:-1])
    v += sum(l.C * (l.m - 1) for l in sh.lv[1:])
    v += sum(2 * l.mu * sum(x.t for x in sh.lv[:s]) for s, l in enumerate(sh.lv) if s >= 1)
    v += sum(l.t for l in sh.lv[:-1]) * (last.B + clog2(last.B))
    v += sh.NS + sh.K2 + 1 + last.t * (2 * last.d + sh.NS + clog2(sh.NS) + 1)
    v += sh.t2 * (2 * sh.d2 + sh.K2 + clog2(sh.K2) + 1)
    return v


def vpf_spec_formula(sh):
    """SPEC v3.3.1 section 12.4 leading-term count (REVIEW section 4.3 formula), re-typed from SPEC text:
    sum_s t_s (m_s + d_s + mu_s + kappa_s + C_s) + (1 + sum_s t_s) N_S + t2 K2  (s over ALL stages)"""
    return (sum(l.t * (l.m + l.d + l.mu + l.kap + l.C) for l in sh.lv)
            + (1 + sum(l.t for l in sh.lv)) * sh.NS + sh.t2 * sh.K2)


def spec_vs_b01_decomposition(ell, sh):
    """term-by-term difference SPEC - B01 (both evaluated on the same shape)"""
    S, last = sh.S, sh.lv[-1]
    tpre = sum(l.t for l in sh.lv[:-1])
    d = {}
    d["(a) factored terms at terminal: SPEC N_S, B01 B+log2B per term"] = tpre * (sh.NS - last.B - clog2(last.B))
    d["(b) last-level dense tail t(kap+C) charged by SPEC only"] = last.t * (last.kap + last.C)
    d["(c) last level: SPEC t(m+d+mu) vs B01 t(m-1)+t(2d+log2N_S+1)"] = \
        last.t * (last.m + last.d + last.mu) - last.t * (last.m - 1) - last.t * (2 * last.d + clog2(sh.NS) + 1)
    d["(d) levels s<S-1: SPEC t(m+d+mu+kap+C) vs B01 t(m-1)+t(2d+K-B+log+2)"] = sum(
        l.t * (l.m + l.d + l.mu + l.kap + l.C) - l.t * (l.m - 1) - l.t * (2 * l.d + (l.K - l.B) + clog2(l.K - l.B) + 2)
        for l in sh.lv[:-1])
    d["(e) check 3: SPEC t2 K2 vs B01 t2(2d2+K2+log2K2+1)"] = -sh.t2 * (2 * sh.d2 + clog2(sh.K2) + 1)
    d["(f) B01-only items: front 5l+8, folds 2Smu, D folds, scalar updates, K2+1"] = -(
        5 * ell + 8 + 2 * sh.sumMu + sum(l.C * (l.m - 1) for l in sh.lv[1:])
        + sum(2 * l.mu * sum(x.t for x in sh.lv[:s]) for s, l in enumerate(sh.lv) if s >= 1) + sh.K2 + 1)
    return d


def bw_column(n, K, e):
    """Berlekamp-Welch with Gauss-Jordan elimination (reviewer's exact-ish count; upper bounds)"""
    c = 2 * e + K                          # unknowns: E_0..E_{e-1} (E monic), Q_0..Q_{e+K-1}
    build = n * (e + K - 1) + n * e + n    # powers w^j (j < e+K), y*w^j (j < e), rhs y*w^e
    elim = 0
    for j in range(c):                     # pivot column j: normalise (c+1-j entries), eliminate n-1 rows
        elim += (c + 1 - j) + (n - 1) * (c + 1 - j)
    div = K * e                            # Q / E, E monic: K quotient coefficients, e products each
    dist = n * (K - 1)                     # Horner of p (deg < K) at all n points
    return dict(c=c, total=build + elim + div + dist, inv=c)


def gao_column(n, K, e):
    interp = 2 * n * n + n                 # n synthetic divisions of g0 by (X - a_i) and scaling
    eea = 2 * (n + 1) * (n - K + 2)        # remainder + one cofactor; sum (delta_i + 1) <= n - K + 2
    div = K * (e + 1)                      # g / v : <= K quotient coefficients, <= e+1 products each
    ev = n * (K - 1)                       # Horner at all n points (agreement check / coefficients)
    return dict(total=interp + eea + div + ev, inv=(n - K + 2) + 2)


def coeff_column(K):
    k = clog2(K)
    return (1 << k) // 2 * k               # inverse LCH14 butterflies on the first 2^k points


def edist(n, t):
    return n * (1 - (1 - Fr(1, n)) ** t)


def ledger_closed_form(ell, sh, colunion=False):
    """TargetsRev2 V03.closedForm (profile column), ca = n (factor 1) or w*n (column union), ca2 = n2.
    EVALUATION ONLY of an unproved ledger (V02-V04 open)."""
    F = 2 ** FIELD_BITS
    tot = Fr(4 * ell + 5, F)
    for l in sh.lv:
        for j in range(1, l.mu + 1):
            w = 1 << (l.mu - j)
            ca = w * l.n if colunion else l.n
            tot += Fr(ca + 2, F)
    for l in sh.lv[:-1]:
        tot += (1 - Fr(l.rad, l.n)) ** l.t + Fr(1, F)
    last = sh.lv[-1]
    tot += Fr(last.n + sh.n2 + 1, F)
    tot += max((1 - Fr(last.rad, last.n)) ** last.t, (1 - Fr(sh.rad2, sh.n2)) ** sh.t2)
    return tot


def log2q(x):
    x = Fr(x)
    return math.log2(x.numerator) - math.log2(x.denominator)


# ---------------------------------------------------------------------------------------------
# 5. Numbers stated in B01.md / SPEC (for diffing)
# ---------------------------------------------------------------------------------------------
B01_TABLE = {   # B01.md section 0 table and section 4 table
    "smr16": dict(S=2, R=31, L=299630, oracle=299008, E=622, Q=5637, NS=403, K2=151, coins=5376, cf=196, ci=416, bits=29993),
    "smr19": dict(S=3, R=39, L=2396682, oracle=2396160, E=522, Q=7312, NS=262, K2=175, coins=7084, cf=330, ci=533, bits=49251),
    "smr20": dict(S=3, R=40, L=4756122, oracle=4755456, E=666, Q=7678, NS=403, K2=175, coins=7420, cf=331, ci=546, bits=49794),
    "smr23": dict(S=4, R=48, L=38048278, oracle=38047744, E=534, Q=9288, NS=262, K2=167, coins=9048, cf=465, ci=654, bits=69329),
    "smr24": dict(S=4, R=49, L=76059302, oracle=76058624, E=678, Q=9654, NS=403, K2=167, coins=9384, cf=466, ci=667, bits=69995),
    "smr24fb": dict(S=4, R=49, L=76059305, oracle=76058624, E=681, Q=9757, NS=405, K2=168, coins=9484, cf=470, ci=674, bits=70614),
}
B01_PROVER = {"smr16": 3500995, "smr20": 65809482, "smr24": 1214139457}       # B01 section 5.2 (+2 nnz)
B01_VPF = {"smr16": 157823, "smr19": 162184, "smr20": 221684, "smr23": 205760, "smr24": 281374, "smr24fb": 285333}
B01_VIN = {"smr16": 332281, "smr19": 2628281, "smr20": 5249783, "smr23": 41952103, "smr24": 83895205, "smr24fb": 83895299}
B01_VSET = {"smr16": (450, 15), "smr20": (722, 19), "smr24": (1058, 23), "smr24fb": (1058, 23)}
SPEC_VPF = {"smr16": 188705, "smr20": 264176, "smr24": 334134, "smr24fb": 339806}  # SPEC 0 / 12.4
SPEC_LEDGER = {"smr16": -100.430, "smr20": -100.645, "smr24": -100.100, "smr24fb": -100.521}
B01_EXPECTED_DISTINCT = {"smr16": 5535.2, "smr20": 7580.4, "smr24": 9557.3}
B01_SIM = {"smr16": (5568, 416, 490104), "smr20": (7737, 546, 5471467), "smr24": (9850, 667, 84176579)}


def main():
    print("=" * 112)
    print("B01 REVIEW review_costs.py -- independent closed forms (own parser, own schedule replica, own counts).")
    print("Not a proof.  Multiplications only (additions not tallied).  No timing, no bytes, no Rust number.")
    prof = parse_profiles(LEAN_PROFILES)
    print("  parsed %s: %s" % (os.path.relpath(LEAN_PROFILES, ROOT), ", ".join(sorted(prof))))
    rows = {}

    print("=" * 112)
    print("PART 1: admissibility, closed forms (SM-R, N = 2^e, p = 64): B0 = 2^(e-4), n0 = 2^(e-2), ceil log2 K0 = e-3")
    for name, e in EXP.items():
        sh = prof[name]
        ell, q = e, (1 << e) - P_PUB
        N1 = q + 3 * ell + 1
        l0 = sh.lv[0]
        check("%s: ShapeAdm(N1=%d) + RSLevel 128 + RSAux 128 (independent re-implementation)" % (name, N1), adm(sh, N1))
        check("%s: B0 = 2^(e-4), n0 = 2^(e-2) = 4 B0, ceil log2 K0 = e-3, level-0 oracle m0 n0 = 4N" % name,
              l0.B == 1 << (e - 4) and l0.n == 1 << (e - 2) and clog2(l0.K) == e - 3 and l0.m * l0.n == 4 << e)
        last = sh.lv[-1]
        check("%s: S = 1 + ceil((e-12)/4) = %d, last body B_{S-1} = %d in {128,256}, kappa_{S-1} <= B_{S-1}"
              % (name, sh.S, last.B), sh.S == 1 + -(-(e - 12) // 4) and last.B in (128, 256) and last.kap <= last.B)
        rows[name] = (sh, ell, q)

    # SM-R stop-rule geometry for e in [16, 28]: bodies B_s = 2^(e-4-4s); the stop level is the first s with
    # B_s + kappa_s + C_s <= 512 (kappa ~ 120..152, C <= 10), i.e. the first B_s <= 256; A-layout needs kappa <= B.
    print("  SM-R geometry sweep (kappa in [120,152], C <= 10): terminal body B_{S-1} by exponent e:")
    geo = []
    for e in range(16, 29):
        Bs = [1 << (e - 4 - 4 * s) for s in range(0, 8) if e - 4 - 4 * s >= 0]
        Bt = next(B for B in Bs if B + 120 <= 512)
        geo.append((e, Bt, "ok" if Bt == 256 else ("ok iff kappa<=128" if Bt == 128 else "kappa>B: none")))
    print("    " + "; ".join("2^%d: B=%d %s" % g for g in geo))
    check("geometry: only e = 0 (B=256) or 3 (B=128, needs kappa_{S-1} <= 128) mod 4 can terminate "
          "(budget feasibility beyond 2^24 not assessed)",
          [e for e, B, _ in geo if B in (128, 256)] == [e for e in range(16, 29) if e % 4 in (0, 3)])
    for name in ("smr19", "smr23"):
        last = prof[name].lv[-1]
        print("    %s: terminal B=%d, kappa=%d, t=%d -> margin %d cells to the kappa <= B wall"
              % (name, last.B, last.kap, last.t, last.B - last.kap))

    print("=" * 112)
    print("PART 2: communication / reads / rounds / randomness from the own schedule replica vs Lean defs vs B01")
    for name, (sh, ell, q) in rows.items():
        c = comm(ell, sh)
        b = B01_TABLE[name]
        print("  %-7s R=%d L=%d (oracle %d + explicit %d) Q<=%d N_S=%d K2=%d coins=%d chal=%d+%d (%d bits) simDim=%d"
              % (name, c["rounds"], c["L"], c["oracle"], c["explicit"], c["reads"], sh.NS, sh.K2, c["coins"],
                 c["chal_f"], c["chal_i"], c["bits"], c["simdim"]))
        check("%s rounds = ell+5+sum mu+S" % name, c["rounds"] == ell + 5 + sh.sumMu + sh.S)
        check("%s sum queriesOf = Lean readBound; oracle = Lean oracleCells" % name,
              c["reads"] == readBound(ell, sh) and c["oracle"] == oracleCells(sh))
        check("%s explicit = 3l+4+2 sum mu+N_S+K2" % name, c["explicit"] == 3 * ell + 4 + 2 * sh.sumMu + sh.NS + sh.K2)
        check("%s readBound = simDim + (t_{S-1}+t2+1) (M02.readBound_eq)" % name,
              c["reads"] == c["simdim"] + sh.lv[-1].t + sh.t2 + 1)
        check("%s equals B01 tables (S,R,L,oracle,E,Q,N_S,K2,coins,chal,bits)" % name,
              (sh.S, c["rounds"], c["L"], c["oracle"], c["explicit"], c["reads"], sh.NS, sh.K2, c["coins"], c["chal_f"],
               c["chal_i"], c["bits"]) == (b["S"], b["R"], b["L"], b["oracle"], b["E"], b["Q"], b["NS"], b["K2"],
                                            b["coins"], b["cf"], b["ci"], b["bits"]))
        rows[name] = (sh, ell, q, c)

    print("  expected DISTINCT reads under with-replacement sampling (INV-6), exact rationals:")
    for name in ("smr16", "smr20", "smr24"):
        sh, ell, q, c = rows[name]
        ex = (3 * ell + 4 + 2 * sh.sumMu + sh.NS + sh.K2) + sum(l.m * edist(l.n, l.t) for l in sh.lv) \
            + edist(sh.lv[-1].n, sh.lv[-1].t) + 2 * edist(sh.n2, sh.t2)
        print("    %s: %.1f (worst case %d)" % (name, float(ex), c["reads"]))
        check("%s expected distinct reads = B01 %.1f" % (name, B01_EXPECTED_DISTINCT[name]),
              abs(float(ex) - B01_EXPECTED_DISTINCT[name]) < 0.05)

    print("  FC-3 / FC-11 numeric clauses (ledger-derived shapes; Q4 reading (A) = all u_a cells):")
    for name in ("smr16", "smr20", "smr24", "smr24fb"):
        sh, ell, q, c = rows[name]
        ratio_lb = Fr(q, c["reads"])
        print("    %s: E_tot=%d N_S=%d u_a+u2=%d ; ledger-free lower bound on B0/SM read ratio: q/Q = %.1f"
              % (name, c["explicit"], sh.NS, sh.NS + sh.K2, float(ratio_lb)))
        check("%s E_tot <= 1024, N_S <= 512 (A); reading (C) > 512" % name,
              c["explicit"] <= 1024 and sh.NS <= 512 and sh.NS + sh.K2 > 512)
        if ell >= 20:
            check("%s ratio clause holds for ANY B0 convention since B0 reads >= q (explicit terminal of K1 >= q cells)"
                  % name, ratio_lb >= 32)
        l1 = ledger_closed_form(ell, sh, colunion=False)
        lc = ledger_closed_form(ell, sh, colunion=True)
        want = SPEC_LEDGER[name]
        got = log2q(lc if name.endswith("fb") else l1)
        print("      ledger EVALUATION (unproved; TargetsRev2 V03.closedForm): factor-1 2^%.3f, column-union 2^%.3f"
              % (log2q(l1), log2q(lc)))
        check("%s evaluation matches SPEC 2^%.3f (evaluation only, not a proof)" % (name, want), abs(got - want) < 5e-4)

    print("=" * 112)
    print("PART 3: prover (reviewer's own count) vs B01 section 5.2")
    for name in ("smr16", "smr19", "smr20", "smr23", "smr24", "smr24fb"):
        sh, ell, q, c = rows[name]
        tot, nnzc, it = prover_own(ell, q, sh)
        N = 1 << ell
        lead = it["W1 encode m0*Enc(n0,K0)"]
        print("  %s: P_own = %d + %d nnz (2^%.2f); W1 = %d = 2N(log2N-3)=%d (%.1f%%); <= 2.5 N log2 N + 30 N = %d"
              % (name, tot, nnzc, math.log2(tot), lead, 2 * N * (ell - 3), 100.0 * lead / tot, 5 * N * ell // 2 + 30 * N))
        check("%s leading term m0 (n0/2) ceil log2 K0 = 2N(log2 N - 3)" % name, lead == 2 * N * (ell - 3))
        check("%s summary bound P <= 2.5 N log2 N + 30 N (own count)" % name, 2 * tot <= 5 * N * ell + 60 * N)
        if name in B01_PROVER:
            b = B01_PROVER[name]
            print("      B01 P(N) = %d ; own - B01 = %d (%.2f%%): front 12 vs 14 per pair (-2(2^l-1)), sigma1 O(l) "
                  "constants, eq table 2^l-1, kernel-update log term" % (b, tot - b, 100.0 * (tot - b) / b))
            check("%s own count <= B01 count and within 4%% (B01 is a valid, slightly loose upper bound)" % name,
                  tot <= b and (b - tot) <= 0.04 * b)
        if name in ("smr16", "smr24"):
            for k, v in it.items():
                print("      %-60s %14d" % (k, v))
    # asymptotic N log N coefficient at SM-R, m = 16: W1 2 + level-0 transposed 1/8 + levels>=1 enc 4/15 + transposed 1/60
    coef = Fr(2) + Fr(1, 8) + Fr(4, 15) + Fr(1, 60)
    print("  asymptotic N log2 N coefficient (B01): 2 + 1/8 + 4/15 + 1/60 = %s = %.4f" % (coef, float(coef)))
    sh, ell, q, c = rows["smr24"]
    l1 = sh.lv[1]
    check("level-1 oracle m1 n1 = N/2 at 2^24 (rate ~1/8 after power-of-two rounding)", l1.m * l1.n == (1 << 24) // 2)

    print("=" * 112)
    print("PART 4: verifier -- V_set, V_in (input/index/public kernel), V_pf (factored kernel, Lemma K)")
    for name in ("smr16", "smr19", "smr20", "smr23", "smr24", "smr24fb"):
        sh, ell, q, c = rows[name]
        vin, vpf, vset = verifier_own(ell, q, sh)
        N = 1 << ell
        Vin, Vpf = sum(vin.values()), sum(vpf.values())
        b01f = vpf_b01_formula(ell, sh)
        print("  %s: V_in_own = %d + nnz + nnz_pub (+ p readInput + nnz readIndex) = %.3f N ; V_pf_own = %d ;"
              " B01 formula = %d (B01 states %d)" % (name, Vin, Vin / N, Vpf, b01f, B01_VPF[name]))
        check("%s B01's section 6.4 V_pf formula reproduces B01's stated number" % name, b01f == B01_VPF[name])
        check("%s own V_pf <= B01 V_pf (B01 = explicit upper bound for its algorithm)" % name, Vpf <= b01f)
        check("%s V_in numeric part within 1%% of B01 (%d) and ~5N" % (name, B01_VIN[name]),
              abs(Vin - B01_VIN[name]) <= 0.01 * B01_VIN[name] and 4.9 * N <= Vin <= 5.2 * N)
        if name in B01_VSET:
            check("%s V_set = 2(d_max+1)^2 M, d_max+1 I = %s" % (name, B01_VSET[name]), vset == B01_VSET[name])
        if name in SPEC_VPF:
            sp = vpf_spec_formula(sh)
            check("%s SPEC 12.4 leading-term formula reproduces SPEC %d" % (name, SPEC_VPF[name]), sp == SPEC_VPF[name])
            dec = spec_vs_b01_decomposition(ell, sh)
            print("      SPEC %d vs B01 %d: B01 is %.1f%% below. Decomposition SPEC - B01 = %d:"
                  % (sp, b01f, 100.0 * (sp - b01f) / sp, sp - b01f))
            for k, v in dec.items():
                print("        %-78s %+9d" % (k, v))
            check("%s decomposition sums exactly to SPEC - B01" % name, sum(dec.values()) == sp - b01f)
        if name in ("smr20",):
            for k, v in vpf.items():
                print("      V_pf_own %-58s %10d" % (k, v))
    print("  V_pf growth: O(sum_s t_s (m_s + d_s + kappa_s + C_s + mu_s) + (sum t)B_{S-1} + t_{S-1}N_S + t2K2);"
          " d_0 = log2 N - 2 enters linearly (via P-W), S = 1 + ceil((log2 N - 12)/4)")

    print("=" * 112)
    print("PART 5: extractor E_B (BW by elimination = algorithm class of the Lean instance; Gao = cited paper algorithm)")
    g = gf128_bitops()
    for name in ("smr16", "smr20", "smr24", "smr24fb"):
        sh, ell, q, c = rows[name]
        l0 = sh.lv[0]
        n, K, e = l0.n, l0.K, l0.rad
        bw, ga, co = bw_column(n, K, e), gao_column(n, K, e), coeff_column(K)
        tb, tg = l0.m * (bw["total"] + co), l0.m * (ga["total"] + co)
        print("  %s: n0=2^%d K0=%d rad0=%d (2rad0+K0=%d): BW/col %d (<= n^3+5n^2 = %d), Gao/col %d (<= 5(n+2)^2 = %d);"
              % (name, l0.d, K, e, 2 * e + K, bw["total"], n ** 3 + 5 * n ** 2, ga["total"], 5 * (n + 2) ** 2))
        print("      E_B totals: BW 2^%.2f M (~2^%.1f GF(2^128) bit-ops), Gao 2^%.2f M ; coefficient conversion %d M/col ;"
              " reads %d cells of Pi_1 ; inversions BW <= %d, Gao <= %d"
              % (math.log2(tb), math.log2(tb * g["mul"]), math.log2(tg), co, l0.m * n, l0.m * bw["inv"], l0.m * ga["inv"]))
        check("%s relUDR 2 rad0 + K0 <= n0" % name, 2 * e + K <= n)
        check("%s BW per column <= n0^3 + 5 n0^2 and Gao per column <= 5 (n0+2)^2" % name,
              bw["total"] <= n ** 3 + 5 * n ** 2 and ga["total"] <= 5 * (n + 2) ** 2)
        check("%s asymptotics: m0 n0^3 = N^3/4 and 5 m0 n0^2 = 5 N^2 exactly at SM-R" % name,
              l0.m * n ** 3 * 4 == (1 << ell) ** 3 and 5 * l0.m * n ** 2 == 5 * (1 << ell) ** 2)
    print("  conversion-order comparison per column at 2^24: Horner n0*K0 = 2^%.1f vs inverse LCH14 (2^k/2)k = 2^%.1f vs"
          " Gao 5n0^2 = 2^%.1f vs BW n0^3 = 2^%.1f"
          % (math.log2(rows["smr24"][0].lv[0].n * rows["smr24"][0].lv[0].K), math.log2(coeff_column(rows["smr24"][0].lv[0].K)),
             math.log2(5 * rows["smr24"][0].lv[0].n ** 2), math.log2(rows["smr24"][0].lv[0].n ** 3)))

    print("=" * 112)
    print("PART 6: simulator S_B (samples and work)")
    for name in ("smr16", "smr20", "smr24"):
        sh, ell, q, c = rows[name]
        vin, vpf, vset = verifier_own(ell, q, sh)
        b01f = vpf_b01_formula(ell, sh)
        samples = c["simdim"] + c["chal_f"]
        bs = B01_SIM[name]
        print("  %s: %d field samples (simDim %d + field challenges %d) + %d index samples ; work <= V_in + V_pf = %d (own)"
              " / %d (B01 V_in + B01 V_pf) + nnz + nnz_pub ; output %d answer cells"
              % (name, samples, c["simdim"], c["chal_f"], c["chal_i"], sum(vin.values()) + sum(vpf.values()),
                 B01_VIN[name] + b01f, c["reads"]))
        check("%s samples and B01 work figure match B01 section 8.3 %s" % (name, bs),
              (samples, c["chal_i"], B01_VIN[name] + b01f) == bs)

    print("=" * 112)
    print("PART 7: GF(2^128) primitive costs (polynomial basis mod x^128+x^7+x^2+x+1)")
    print("  add %d XOR ; mul %d bit-ops ; sq %d XOR ; inv (Itoh-Tsujii %d M + %d S) %d bit-ops = %.2f M"
          % (g["add"], g["mul"], g["sq"], g["imul"], g["isq"], g["inv"], g["inv"] / g["mul"]))
    check("inversion <= 15 M ; mul = 33,045 bit-ops", g["inv"] <= 15 * g["mul"] and g["mul"] == 33045)

    print("=" * 112)
    print("PART 8: ILLUSTRATIVE sensitivity of V_pf to the level-0 overflow C_0 at NON-exhibited N (SM-R + LAY-DP")
    print("        geometry; kappa_s = t_s = least t with (1-delta_s)^t <= 2^-102 (fixed point); Sum kappa budget NOT")
    print("        evaluated -- shapes below are not claimed admissible profiles; V_pf by B01's own section 6.4 formula)")
    for k in range(0, 8):
        Nn = (1 << 20) + k * (1 << 17)
        sh, why = smr_shape(P_PUB, Nn - P_PUB)
        if sh is None:
            print("    N=2^20+%d*2^17 (%.3f*2^20): no LAY-DP shape (%s)" % (k, Nn / 2 ** 20, why))
            continue
        ell = clog2(Nn)
        v = vpf_b01_formula(ell, sh)
        l0 = sh.lv[0]
        print("    N=%.3f*2^20: S=%d C=%s  t0(kappa0+C0)=%d  V_pf=%d (%.3f N)"
              % (Nn / 2 ** 20, sh.S, [l.C for l in sh.lv], l0.t * (l0.kap + l0.C), v, v / Nn))

    print("=" * 112)
    bad = [l for l, ok in RESULTS if not ok]
    print("SUMMARY: %d checks, %d mismatches%s" % (len(RESULTS), len(bad), "" if not bad else ": " + "; ".join(bad)))
    return 0 if not bad else 1


def t_least(n, K, lam=102):
    rad = (n - K) // 2
    if rad <= 0:
        return None
    one_minus = Fr(n - rad, n)
    t, x = 0, Fr(1)
    while x > Fr(1, 2 ** lam):
        x *= one_minus
        t += 1
    return t


def smr_shape(p, q, m=16, tmax=512, lam=102):
    """SPEC 2.2 Q4 rule with SM-R at level 0 (illustrative; no budget check)"""
    ell = clog2(p + q)
    N1 = q + 3 * ell + 1
    B0 = 1 << (max(1, -(-N1 // m)).bit_length() - 1)
    C0 = -(-max(0, N1 - m * B0) // m)
    n0 = 1 << clog2(4 * B0)
    kap = 1
    for _ in range(60):                      # kappa := t fixed point
        t = t_least(n0, B0 + kap + C0, lam)
        if t is None:
            return None, "level 0 rate > 1"
        if t == kap:
            break
        kap = t
    lv = [Lvl(4, B0, kap, C0, n0, (n0 - (B0 + kap + C0)) // 2, kap)]
    while lv[-1].K > tmax:
        prev = lv[-1]
        if prev.B % m:
            return None, "m does not divide B"
        B = prev.B // m
        C = -(-(prev.kap + prev.C) // m)
        kap = 1
        n = None
        for _ in range(60):
            n = 1 << clog2(4 * (B + kap + C))
            t = t_least(n, B + kap + C, lam)
            if t == kap:
                break
            kap = t
        if kap > B:
            return None, "kappa_s=%d > B_s=%d at level %d (K_s=%d)" % (kap, B, len(lv), B + kap + C)
        lv.append(Lvl(4, B, kap, C, n, (n - (B + kap + C)) // 2, kap))
    if lv[0].kap > lv[0].B:
        return None, "kappa_0 > B_0"
    kap2 = 131
    return Shp("illustrative", lv, kap2, 1024, (1024 - (kap2 + 4 + 8 * len(lv))) // 2, kap2), ""


def gf128_bitops():
    w = 128
    clmul = w * w + (w * w - (2 * w - 1))
    # reduction by x^128 = x^7+x^2+x+1: 127 high bits fold to 4 positions; bits 121..126 overflow once more (6 x 4)
    red = 4 * (w - 1) + 4 * 6
    chain = [1, 2, 3, 6, 7, 14, 15, 30, 31, 62, 63, 126, 127]
    imul = len(chain) - 1
    isq = sum(b - a for a, b in zip(chain, chain[1:])) + 1
    mul = clmul + red
    return dict(add=w, mul=mul, sq=red, imul=imul, isq=isq, inv=imul * mul + isq * red)


if __name__ == "__main__":
    sys.exit(main())
