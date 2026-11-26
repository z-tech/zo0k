"""G06 review: does the SPEC v3.3 Q4 / SM-R profile RULE (SPEC section 2.2) produce a LAY-DP shape with
kappa_s <= B_s at every level (RSLevel) for every N = p + q <= 2^24, as RS.V04general with rule := SM-R
requires?

Method. Calls the SPEC's own generator evidence/G03/checks/g03_params.py (imported read-only by path)
at lambda_q = 101 ONLY: sm_profile(..., rule='dp', smr=True) returns None exactly when the LAY-DP
constraint kappa_s <= B_s (or m | B_{s-1}) fails at some level. kappa_s = t_s grows with lambda_q and
B_s does not depend on it, so a failure at the smallest admissible lambda_q (101) is a failure of the
rule at every lambda_q >= 101 (the generator's own search range), i.e. sm_budgeted returns (None, None).
For contrast, the three SPEC sizes are re-run through sm_budgeted (exact rationals, budget checked).

Run: python3 -I evidence/G06_review/scripts/smr_rule_sweep.py
"""
import importlib.util, os, sys
here = os.path.dirname(os.path.abspath(__file__))
root = os.path.abspath(os.path.join(here, "..", "..", ".."))
spec = importlib.util.spec_from_file_location("g03p", os.path.join(root, "evidence/G03/checks/g03_params.py"))
g = importlib.util.module_from_spec(spec); spec.loader.exec_module(g)

def shape101(p, q):
    return g.sm_profile(p, q, 4, 512, 101, rule="dp", smr=True)

def show(P):
    return [(x['m'], x['B'], x['kappa'], x['C'], x['K'], x['n'], x['t']) for x in P['stages']]

print("SM-R + LAY-DP rule (SPEC v3.3 s2.2), p = 64, N = p + q; lambda_q = 101 (smallest searched)")
bad = []
for k in range(5, 25):
    N = 2 ** k
    p, q = 64, N - 64
    P = shape101(p, q)
    if P is None:
        bad.append(N)
        print(f"  N=2^{k:2d}: NO LAY-DP shape (kappa_s > B_s at some level, or m does not divide B)", flush=True)
    else:
        print(f"  N=2^{k:2d}: ok  S={P['S']} stages={show(P)}", flush=True)
for (p, q) in [(2 ** 24 - 2, 2), (2 ** 20 - 1, 1)]:
    P = shape101(p, q)
    print(f"  p={p}, q={q}: {'NO shape' if P is None else 'ok'}", flush=True)
print("sizes N = 2^k (5 <= k <= 24, p = 64) with no shape:", [f"2^{N.bit_length()-1}" for N in bad], flush=True)
print("exact re-run of the SPEC sizes with the budget search (sm_budgeted):", flush=True)
for k in (16, 20, 24):
    P, lam = g.sm_budgeted(64, 2 ** k - 64, 4, 512, rule="dp", smr=True)
    print(f"  N=2^{k}: lambda_q={lam}, S={P['S']}, total<=2^-100: {P['total'] <= g.Q(1, 2 ** 100)}", flush=True)
