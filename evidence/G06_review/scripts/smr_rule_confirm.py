"""Exact confirmation for sizes where the SM-R rule has no LAY-DP shape at lambda_q = 101:
(1) replay the rule's stage construction and report (s, B_s, kappa_s) up to the first level with
kappa_s > B_s; (2) call the SPEC generator's sm_profile at every lambda_q in 101..110 (exact
rationals) and list those that yield a shape (none). (sm_budgeted's full 101..129 search is avoided
only for run time; kappa_s = t_s is nondecreasing in lambda_q at fixed delta.)
Run: python3 -I evidence/G06_review/scripts/smr_rule_confirm.py"""
import importlib.util, os
here = os.path.dirname(os.path.abspath(__file__))
root = os.path.abspath(os.path.join(here, "..", "..", ".."))
spec = importlib.util.spec_from_file_location("g03p", os.path.join(root, "evidence/G03/checks/g03_params.py"))
g = importlib.util.module_from_spec(spec); spec.loader.exec_module(g)

def trace(p, q, lam=101, mu=4, Tmax=512):
    """replay the dp+smr stage construction, reporting (B_s, kappa_s) until it fails"""
    lm = g.clog2(p + q); N1 = q + 3 * lm + 1; m = 2 ** mu
    def level(msg, nsize=None):
        kap = 1
        while True:
            K = msg + kap
            n = 2 ** g.clog2(4 * (K if nsize is None else nsize))
            if n <= K or (n - K) // 2 == 0:
                return dict(kappa=10 ** 9, K=K, n=n, t=None)   # no positive radius: no shape
            d = g.reludr_delta(n, K); t = g.min_t(d, lam)
            if t <= kap:
                return dict(kappa=kap, K=K, n=n, t=t)
            kap = t
    L0 = -(-N1 // m); B = 2 ** (L0.bit_length() - 1); C = -(-max(0, N1 - m * B) // m)
    st = level(B + C, B); st.update(B=B, C=C); out = [(0, B, st["kappa"])]
    if st["kappa"] > B:
        return out, "fails at level 0"
    s = 0
    while st["K"] > Tmax:
        s += 1
        Bn = st["B"] // m; Cn = -(-(st["K"] - st["B"]) // m)
        nx = level(Bn + Cn); nx.update(B=Bn, C=Cn); out.append((s, Bn, nx["kappa"]))
        if nx["kappa"] > Bn:
            return out, f"fails at level {s}: B_{s} = {Bn} < kappa_{s} = {nx['kappa']}"
        st = nx
    return out, "ok"

for k in (17, 18, 21, 22):
    N = 2 ** k
    tr, verdict = trace(64, N - 64)
    found = [lam for lam in range(101, 111) if g.sm_profile(64, N - 64, 4, 512, lam, rule="dp", smr=True) is not None]
    print(f"N=2^{k}: (s, B_s, kappa_s) at lambda_q=101 = {tr}; {verdict}; lambda_q in 101..110 with a shape: {found}", flush=True)
