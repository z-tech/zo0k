"""H02 delta — run the SPEC v3.4 generator (evidence/G03/checks/g03_params.py, UNMODIFIED, imported from a
private copy whose sha256 is checked) on the grid k = 6..24 (p = 64, q = 2^k - 64) x lambda_q = 101..129, and
the budgeted rule sm_budgeted_both per k; print in the same format as RuleGrid.lean.
Usage: python3 -I -B rule_grid.py <dir-containing-a-copy-of-g03_params.py>"""
import hashlib, importlib.util, sys

src = sys.argv[1] + "/g03_params.py"
h = hashlib.sha256(open(src, "rb").read()).hexdigest()
assert h == "377b7d82f710543ee3edce71b22a2ac872adcf43f78e3f57211c8ae06885ae33", h
sys.dont_write_bytecode = True
spec = importlib.util.spec_from_file_location("g03_params_copy", src)
g = importlib.util.module_from_spec(spec)
spec.loader.exec_module(g)

# The generator's own min_t loops t = 1, 2, 3, ... recomputing (1 - delta)^t as a Fraction; at the small
# radii met below 2^16 (t in the tens of thousands) that is quadratic in t and does not finish in
# reasonable time.  It is replaced by an EXACTLY equivalent search: the predicate
# (1 - delta)^t <= 2^-lam is monotone in t for 0 < delta < 1, so the least t >= 1 satisfying it is
# found by exponential + binary search, deciding every candidate with exact integers
# ((den - num)^t * 2^lam <= den^t, delta = num/den).  delta <= 0 returns None, as the original.
# A self-test compares it with the ORIGINAL min_t on every input where the original is fast.
_orig_min_t = g.min_t


def _pred(num, den, lam, t):
    return (den - num) ** t * 2 ** lam <= den ** t


def fast_min_t(delta, lam):
    if delta <= 0:
        return None
    num, den = delta.numerator, delta.denominator
    if _pred(num, den, lam, 1):
        return 1
    lo, hi = 1, 2
    while not _pred(num, den, lam, hi):
        lo, hi = hi, 2 * hi
    while hi - lo > 1:          # invariant: pred(lo) false, pred(hi) true
        mid = (lo + hi) // 2
        if _pred(num, den, lam, mid):
            hi = mid
        else:
            lo = mid
    return hi


_checked = 0
for n in (1024, 2048, 4096, 16384, 65536, 1 << 20, 1 << 22):
    for K in (n // 4 - 7, n // 4, n // 4 + 9, (2 * n) // 5, (n * 3) // 10):
        rad = (n - K) // 2
        for lam in (101, 103, 117, 129):
            d = g.Q(rad, n)
            assert fast_min_t(d, lam) == _orig_min_t(d, lam), (n, K, lam)
            _checked += 1
assert fast_min_t(g.Q(0, 5), 101) is None and _orig_min_t(g.Q(0, 5), 101) is None
g.min_t = fast_min_t
print("# min_t self-test: fast_min_t == original g03_params.min_t on %d inputs" % _checked)


def show(P):
    lv = []
    for st in P["stages"]:
        rad = (st["n"] - st["K"]) // 2
        assert st["delta"] == g.Q(rad, st["n"])
        lv.append("(%d,%d,%d,%d,%d,%d,%d)" % (st["mu"], st["B"], st["kappa"], st["C"], st["n"], rad, st["t"]))
    rad2 = (P["n2"] - P["K2"]) // 2
    return ";".join(lv) + " | W2=(%d,%d,%d,%d)" % (P["kap2"], P["n2"], rad2, P["t2"])


lines = []
for k in range(6, 25):
    for lam in range(101, 130):
        try:
            P = g.sm_profile(64, 2 ** k - 64, 4, 512, lam, rule="dpmu")
            out = "NONE" if P is None else show(P)
        except Exception as e:  # the generator raising would be a discrepancy
            out = "ERROR %r" % (e,)
        lines.append("grid k=%d lam=%d %s" % (k, lam, out))
for k in range(6, 25):
    Pf, Pc, lam = g.sm_budgeted_both(64, 2 ** k - 64)
    if Pf is None:
        lines.append("rule k=%d lam=NONE noShape=true" % k)
    else:
        assert show(Pf) == show(Pc)
        lines.append("rule k=%d lam=%d %s" % (k, lam, show(Pf)))
print("\n".join(lines))
