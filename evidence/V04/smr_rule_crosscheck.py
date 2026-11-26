"""V04 cross-check: the Lean rule `Bizook.Capstone.V04.smrAt` / `smrRule` against the SPEC's own generator.

Imports evidence/G03/checks/g03_params.py READ-ONLY (bytecode writing disabled) and calls its
`sm_profile(64, 2^k - 64, 4, 512, lam, rule="dp", smr=True)` and `sm_budgeted` UNCHANGED, except that the
module-level `min_t(delta, lam)` is replaced by an exactly equivalent integer search (same predicate: least
t >= 1 with (1 - delta)^t <= 2^-lam, i.e. (den - num)^t * 2^lam <= den^t for delta = num/den): the original
loops over Fraction powers and does not terminate when delta = 0 (it is then reported as `nodelta`; the
mathematical rule has no relUDR radius there, so there is no shape).

Output lines (compared with evidence/V04/RuleEval.lean, which prints the same format from Lean):
  grid  k lam  NONE | (mu,B,kappa,C,n,rad,t)...;(kappa2,n2,rad2,t2)
  rule  mode k  lam  NONE | shape          (sm_budgeted: least lam in [101,129] with a shape and sum <= 2^-100)
Run: python3 -I evidence/V04/smr_rule_crosscheck.py
"""
import importlib.util
import os
import sys

sys.dont_write_bytecode = True
here = os.path.dirname(os.path.abspath(__file__))
root = os.path.abspath(os.path.join(here, "..", ".."))
spec = importlib.util.spec_from_file_location("g03p", os.path.join(root, "evidence/G03/checks/g03_params.py"))
g = importlib.util.module_from_spec(spec)
spec.loader.exec_module(g)


class NoDelta(Exception):
    pass


def ok(a, b, lam, t):
    return a ** t * 2 ** lam <= b ** t


def min_t_exact(delta, lam):
    num, den = delta.numerator, delta.denominator
    if num == 0:
        raise NoDelta()
    a, b = den - num, den
    lo, hi = 0, 1
    while not ok(a, b, lam, hi):
        lo, hi = hi, 2 * hi
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if ok(a, b, lam, mid):
            hi = mid
        else:
            lo = mid
    return hi


g.min_t = min_t_exact


def fmt(P):
    if P is None:
        return "NONE"
    lv = ";".join("(%d,%d,%d,%d,%d,%d,%d)" % (x["mu"], x["B"], x["kappa"], x["C"], x["n"], (x["n"] - x["K"]) // 2, x["t"])
                  for x in P["stages"])
    return "%s;(%d,%d,%d,%d)" % (lv, P["kap2"], P["n2"], (P["n2"] - P["K2"]) // 2, P["t2"])


def prof(k, lam):
    try:
        return g.sm_profile(64, 2 ** k - 64, 4, 512, lam, rule="dp", smr=True)
    except NoDelta:
        return "nodelta"


for k in range(6, 25):
    for lam in range(101, 130):
        P = prof(k, lam)
        print("grid %d %d %s" % (k, lam, "NONE" if P == "nodelta" else fmt(P)) + ("  # delta=0" if P == "nodelta" else ""))
for colf, mode in ((False, "factor1"), (True, "columnUnion")):
    for k in range(6, 25):
        res = None
        for lam in range(101, 130):
            P = prof(k, lam)
            if P == "nodelta" or P is None:
                continue
            P = g.sm_profile(64, 2 ** k - 64, 4, 512, lam, rule="dp", smr=True, colfactor=colf)
            if P["total"] <= g.Q(1, 2 ** 100):
                res = (lam, P)
                break
        print("rule %s %d %s %s" % (mode, k, res[0] if res else "-", fmt(res[1]) if res else "NONE"))
