#!/usr/bin/env python3
"""G03 soundness analyst -- PAPER CALCULATIONS of B0 knowledge-error ledgers and read counts.

Not a Lean proof (V03/V04 must re-derive these with exact rational arithmetic in Lean).
Every error term is an exact Fraction; log2 values are printed for reading only.
Run:  python3 -I evidence/G03_soundness/params.py

Ledger (unique-decoding regime; see the G03 soundness report, section 4):
  kappa_1        = k/|F|                       tau in F^k, Schwartz-Zippel (Mathlib) + I01 fiber lift
  kappa_2        = 1/D_eps                     eps
  kappa_{2+j}    = 3/|F|   (j = 1..k)          alpha_j, cubic round polynomial
  kappa_{k+3}    = 2/D_lam                     lambda, product gadget Phi (after eliminating T,U)
  kappa_{k+4}    = 2/D_eta                     eta, batching (1, eta, eta^2)
  kappa_{k+5}    = eps_mca(C1) + eps_mca(C2) + Lambda1*Lambda2/|F|   gamma in F (library seed space)
  kappa_{k+6}    = max_i (1 - delta_i)^t       t independent positions per code (with replacement)
D_x = |F|-1 for x in F^x (PLAN), |F| for x in F.
"""
import math
from fractions import Fraction as Fr

Q = 2 ** 128


def lg(x):
    x = Fr(x)
    if x == 0:
        return float("-inf")
    return math.log2(x.numerator) - math.log2(x.denominator)


def ceil_div(a, b):
    return -(-a // b)


class Code:
    """RS[L, K], |L| = n.  Radius per route."""

    def __init__(self, n, K, route):
        assert 0 < K < n, (n, K)
        self.n, self.K, self.d = n, K, n - K + 1
        self.route = route
        if route == "U":   # ArkLib ProximityGap.rs_mcaError_le_of_le_relUDR: 0 < delta <= ((d-1)/2)/n
            self.delta = Fr(self.d - 1, 2 * n)
            self.mca = Fr(n, Q)
            self.lam_pair = 1  # InterleavedCode.lambda_interleaved_le_one_of_le_relUDR
        elif route == "Z":  # z-lean LinearCodes.MCA_unique_decoding_bound, l = 2: 3*delta < d/n
            e = ceil_div(self.d, 3) - 1          # largest integer with 3e < d
            self.delta = Fr(e, n)
            self.mca = Fr(max(e, 1) + 1, Q)       # (max(n delta, 1) + 1)(l - 1)/|S|
            self.lam_pair = 1                     # 2*delta < d/n: unique decoding of the pair
        else:
            raise ValueError(route)
        # exact spot-check pass probability bound: agreement < (1-delta) n  =>  <= ceil((1-delta)n) - 1
        agree_bound = (1 - self.delta) * n
        self.A = ceil_div(agree_bound.numerator, agree_bound.denominator) - 1

    def query_err(self, t, exact=False):
        return Fr(self.A, self.n) ** t if exact else (1 - self.delta) ** t


def min_t(codes, target):
    t = 1
    while max(c.query_err(t) for c in codes) > target:
        t += 1
    return t


def pow2_at_least(x):
    p = 1
    while p < x:
        p *= 2
    return p


def profile(name, N, n_x, rate_inv, route, target_query, nonzero_challenges=True, t_override=None,
            verbose=True):
    """N = constraints = variables (Review/R1CS.lean square), rows padded to 2^k."""
    k = max(1, math.ceil(math.log2(N)))
    n_w = N - n_x
    D = Q - 1 if nonzero_challenges else Q
    # n1 = rate_inv * 2^k: the nominal rate 1/rate_inv is exceeded by (3k+1+t-n_x)/n1 (tiny).
    n1 = rate_inv * (2 ** k)
    # t and kappa_i = t are coupled through K1, K2; monotone fixed-point iteration (t only grows)
    t = t_override or 1
    while True:
        K1 = n_w + 3 * k + 1 + t
        K2 = 4 + t
        n2 = pow2_at_least(K2 * 8)            # small aux code at rate <= 1/8 so that delta2 >= delta1
        C1, C2 = Code(n1, K1, route), Code(n2, K2, route)
        if t_override:
            break
        t_new = max(t, min_t([C1, C2], target_query))
        if t_new == t:
            break
        t = t_new
    kap = {}
    kap["tau (round 1)"] = Fr(k, Q)
    kap["eps (round 2)"] = Fr(1, D)
    kap["alpha_j (rounds 3..k+2), each"] = Fr(3, Q)
    kap["lambda (round k+3)"] = Fr(2, D)
    kap["eta (round k+4)"] = Fr(2, D)
    kap["gamma (round k+5)"] = C1.mca + C2.mca + Fr(C1.lam_pair * C2.lam_pair, Q)
    kap["queries (round k+6)"] = max(C1.query_err(t), C2.query_err(t))
    total = (kap["tau (round 1)"] + kap["eps (round 2)"] + k * kap["alpha_j (rounds 3..k+2), each"]
             + kap["lambda (round k+3)"] + kap["eta (round k+4)"] + kap["gamma (round k+5)"]
             + kap["queries (round k+6)"])
    mx = max(kap.values())
    reads = {"W1": t, "mu~": 1, "sumcheck": 3 * k, "W2": t, "T,U": 2, "G1,G2,mu'": 2 * t + 1,
             "u1,u2": K1 + K2}
    total_reads = sum(reads.values())
    proof_len = n1 + 1 + 3 * k + n2 + 2 + (n1 + n2 + 1) + (K1 + K2)
    if verbose:
        print(f"=== {name}: N = 2^{math.log2(N):g} (square R1CS), n_x = {n_x}, n_w = {n_w}, k = {k}, "
              f"rounds = {k + 6}, MCA route {route}, challenges eps/lam/eta in {'F^x' if nonzero_challenges else 'F'}")
        print(f"  C1 = RS[n1 = 2^{math.log2(n1):g}, K1 = {K1}]  rate {float(Fr(K1, n1)):.5f}  d1 = {C1.d}  "
              f"delta1 = {float(C1.delta):.6f}  eps_mca1 = 2^{lg(C1.mca):.2f}")
        print(f"  C2 = RS[n2 = {n2}, K2 = {K2}]  rate {float(Fr(K2, n2)):.4f}  delta2 = {float(C2.delta):.6f}  "
              f"eps_mca2 = 2^{lg(C2.mca):.2f}")
        print(f"  t = kappa1 = kappa2 = {t} queries per code (with replacement); "
              f"(1-delta1)^t = 2^{lg(C1.query_err(t)):.2f}, (1-delta2)^t = 2^{lg(C2.query_err(t)):.2f}; "
              f"exact (A/n)^t = 2^{lg(C1.query_err(t, True)):.2f}")
        for key, v in kap.items():
            print(f"    {key:34s} 2^{lg(v):8.2f}")
        print(f"  SUM kappa (BoundsValid budget input)      2^{lg(total):8.2f}   (= {float(total):.3e})")
        print(f"  MAX kappa (RBR per-round)                 2^{lg(mx):8.2f}")
        print(f"  verifier distinct reads by proof string: {reads}  TOTAL {total_reads} "
              f"(= n_w + 6t + 6k + 9 = {n_w + 6 * t + 6 * k + 9})")
        print(f"  proof length (field cells) {proof_len} = 2^{math.log2(proof_len):.2f}")
        print()
    return dict(t=t, total=total, max=mx, reads=total_reads, n1=n1, K1=K1, C1=C1, C2=C2, kap=kap)


def profile_q(q, N, n_x, rate_inv, target_query):
    """Generic-|F| version of the ledger SUM (route U, eps/lam/eta in F^x, gamma in F)."""
    k = max(1, math.ceil(math.log2(N)))
    n_w = N - n_x
    n1 = rate_inv * (2 ** k)
    t = 1
    while True:
        K1, K2 = n_w + 3 * k + 1 + t, 4 + t
        n2 = pow2_at_least(K2 * 8)
        C1, C2 = Code(n1, K1, "U"), Code(n2, K2, "U")
        t_new = max(t, min_t([C1, C2], target_query))
        if t_new == t:
            break
        t = t_new
    mca = Fr(n1, q) + Fr(n2, q)
    return (Fr(4 * k + 1, q) + Fr(5, q - 1) + mca + max(C1.query_err(t), C2.query_err(t)))


def johnson_comparison(n, K, eta, t_target_bits):
    """ArkLib CodingTheory.rs_mcaError_le_in_johnson_range (A26) + rs_lambda_le_johnson_mds list size."""
    rho_red = (K - 1) / n
    rho = K / n
    delta = 1 - math.sqrt(rho_red) - eta
    m = max(math.ceil(math.sqrt(rho_red) / (1 - math.sqrt(rho_red) - delta)), 3)
    mca = ((2 * (m + 0.5) ** 5 + 3 * (m + 0.5) * delta * rho_red) / (3 * rho_red ** 1.5) * n
           + (m + 0.5) / math.sqrt(rho_red)) / Q
    # list size at radius 1 - sqrt(rho) - eta' (note: A26 uses reduced rate (K-1)/n, the list bound uses K/n)
    eta_list = 1 - math.sqrt(rho) - delta
    lam = 1 / (2 * eta_list * rho) if eta_list > 0 else float("inf")
    t = math.ceil(t_target_bits / -math.log2(1 - delta))
    return delta, mca, lam, t


def main():
    print("PAPER CALCULATIONS ONLY (|F| = 2^128).  Not Lean-verified; V03/V04 must reprove exactly.\n")
    results = {}
    # Main profiles: unique decoding, ArkLib relUDR route, eps/lam/eta in F^x (PLAN), gamma in F.
    for N, label in ((2 ** 20, "P20"), (2 ** 24, "P24")):
        for rate_inv in (2, 4):
            for tq in (100, 128):
                nm = f"{label}-r1/{rate_inv}-q{tq}"
                results[nm] = profile(nm, N, 64, rate_inv, "U", Fr(1, 2 ** tq))
    # z-lean route (G01-audited) for comparison
    for N, label in ((2 ** 20, "P20"), (2 ** 24, "P24")):
        nm = f"{label}-r1/4-q100-zlean"
        results[nm] = profile(nm, N, 64, 4, "Z", Fr(1, 2 ** 100))
    # full-field challenges variant (eps, lam, eta in F) -- shows D = |F| vs |F|-1 is immaterial
    profile("P20-r1/4-q100 (eps,lam,eta in F)", 2 ** 20, 64, 4, "U", Fr(1, 2 ** 100), nonzero_challenges=False)

    print("=== Johnson-range alternative (ArkLib A26 + rs_lambda_le_johnson_mds), C1 only, illustrative floats")
    for n, K in ((2 ** 22, 2 ** 20 + 300), (2 ** 26, 2 ** 24 + 300)):
        for eta in (0.05, 0.1):
            d, mca, lam, t = johnson_comparison(n, K, eta, 100)
            udr = (n - K) / (2 * n)
            t_ud = math.ceil(100 / -math.log2(1 - udr))
            print(f"  n=2^{math.log2(n):g} rho~{K/n:.3f}: Johnson delta={d:.4f} eps_mca=2^{math.log2(mca):.1f} "
                  f"List<={lam:.1f} t(2^-100)={t}  vs  UD delta={udr:.4f} eps_mca=2^{math.log2(n/Q):.1f} "
                  f"t(2^-100)={t_ud}")
    print("  -> list decoding saves < 10% queries at rate 1/4 but costs ~2^15 in eps_mca and a factor "
          "Lambda on rounds 1..k+4, and needs extra list-size bridges.  Unique decoding is recommended.\n")

    print("=== Scaling regime (rate ~1/2, ArkLib relUDR route, t from the 2^-100 query target): "
          "where the error stops being negligible")
    print("    N         n1         t     eps_mca1      SUM kappa     verdict")
    for e in (20, 24, 30, 40, 50, 64, 80, 96, 110, 120, 125, 126, 127):
        N = 2 ** e
        n1 = 2 * N
        if n1 > 2 ** 127:
            print(f"    2^{e:<4d}   2^{e + 1:<6d}   --    --            --            INADMISSIBLE: needs |L1| >= 2^{e + 1} "
                  f"> 2^127 (affine L1 with 0 not in L1, inside GF(2^128))")
            continue
        r = profile(f"scale-2^{e}", N, 64, 2, "U", Fr(1, 2 ** 100), verbose=False)
        total = r["total"]
        verdict = "negligible (< 2^-80)" if total < Fr(1, 2 ** 80) else (
            "NOT negligible (>= 2^-80)" if total < Fr(1, 2 ** 20) else "USELESS (>= 2^-20)")
        print(f"    2^{e:<4d}   2^{math.log2(r['n1']):<6.0f}   {r['t']:<4d}  2^{lg(r['C1'].mca):<9.2f}   "
              f"2^{lg(total):<9.2f}   {verdict}")
    print()
    print("=== Generic characteristic-two fields GF(2^m): same ledger with q = 2^m (rate ~1/4, route U, "
          "query term <= 2^-100); small-field / huge-dimension failure regimes")
    print("    m     N        n1       SUM kappa      verdict")
    for m in (32, 48, 64, 80, 96, 128, 192, 256):
        for e in (20, 24, 40):
            N = 2 ** e
            n1 = 4 * N
            if n1 > 2 ** (m - 1):
                print(f"    {m:<4d}  2^{e:<5d}  2^{e + 2:<5d}  --             INADMISSIBLE (RS domain needs n1 <= 2^{m - 1})")
                continue
            r = profile_q(2 ** m, N, 64, 4, Fr(1, 2 ** 100))
            tot = r
            verdict = "negligible (< 2^-80)" if tot < Fr(1, 2 ** 80) else (
                "NOT negligible (>= 2^-80)" if tot < Fr(1, 2 ** 20) else "USELESS (>= 2^-20)")
            print(f"    {m:<4d}  2^{e:<5d}  2^{e + 2:<5d}  2^{lg(tot):<10.2f}   {verdict}")
    print()
    # admissible-parameter inequalities checked on the main profiles
    print("=== Admissibility checks on the main profiles")
    for nm, r in results.items():
        C1, C2, t = r["C1"], r["C2"], r["t"]
        # K_i < n_i <= 2^127; kappa_i = t (ZK pads, so t distinct reads of W_i u G_i are covered);
        # delta_i > 0; route radius; total budget < 1
        ok = (C1.K < C1.n <= 2 ** 127 and C2.K < C2.n <= 2 ** 127 and
              C1.delta > 0 and C2.delta > 0 and r["total"] < 1)
        if C1.route == "U":
            ok = ok and 2 * C1.delta * C1.n <= C1.d - 1 and 2 * C2.delta * C2.n <= C2.d - 1
        else:
            ok = ok and 3 * C1.delta * C1.n < C1.d and 3 * C2.delta * C2.n < C2.d
        print(f"  {nm:28s} admissible={ok}  SUM=2^{lg(r['total']):.2f}  MAX=2^{lg(r['max']):.2f}  t={t}  reads={r['reads']}")


if __name__ == "__main__":
    main()
