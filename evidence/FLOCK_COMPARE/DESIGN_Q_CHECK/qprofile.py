"""Independent recompute of Design Q level-0 profile / error budget / byte model.
[COMP] = exact rationals from G03/checks/g03_params.py (imported read-only: reludr_delta, min_t, _sm_finish).
[EST]  = byte model below (simulated Merkle multiproofs). Packed Bizook and Design Q are UNPROVED.
Run: python3 -I -B qprofile.py   (does not edit SPEC)"""
import importlib.util, math, random, sys
from fractions import Fraction as Q
sys.dont_write_bytecode = True
ROOT = "/Users/zitek/Documents/GitHub/bizook/evidence/"
s = importlib.util.spec_from_file_location("g03", ROOT + "G03/checks/g03_params.py"); g = importlib.util.module_from_spec(s); s.loader.exec_module(g)
clog2 = g.clog2

def level(msg, mu_s, lam, n_fixed=None):
    kap = 1
    while True:
        K = msg + kap; n = n_fixed if n_fixed else 2 ** clog2(4 * K)
        if n <= K: return None
        d = g.reludr_delta(n, K); t = g.min_t(d, lam)
        if t is None: return None
        if t <= kap: return dict(m=2**mu_s, mu=mu_s, a=msg, kappa=kap, K=K, n=n, delta=d, t=t)
        kap = t

def prof(B0, C0, n0, lam, colfactor, mu0=6, mul=4, Tmax=512, lm=25):
    st0 = level(B0 + C0, mu0, lam, n0)
    if st0 is None: return None
    st0.update(B=B0, C=C0); st = [st0]
    while st[-1]["K"] > Tmax:
        prev = st[-1]; ch = None
        for mu_s in range(mul, 0, -1):
            m_s = 2**mu_s
            if prev["B"] % m_s: continue
            B = prev["B"] // m_s; C = -(-(prev["K"] - prev["B"]) // m_s)
            L = level(B + C, mu_s, lam)
            if L is None or L["kappa"] > B: continue
            L.update(B=B, C=C); ch = L; break
        if ch is None: return None
        st.append(ch)
    return g._sm_finish(lm, st, lam, 4, colfactor)

def both(B0, C0, n0, bits=100):
    for lam in range(bits + 1, bits + 30):
        Pc = prof(B0, C0, n0, lam, True)
        if Pc is not None and Pc["total"] <= Q(1, 2**bits):
            return prof(B0, C0, n0, lam, False), Pc, lam
    return None, None, None

def siblings(n, t, rng):
    """multiproof siblings, tree over n leaves, odd last node promoted (n=3*2^18 -> forest-like top)."""
    cur = set(); 
    while len(cur) < t: cur.add(rng.randrange(n))
    w = n; sib = 0
    while w > 1:
        nxt = set()
        for x in cur:
            p = x ^ 1
            if p < w and p not in cur: sib += 1
            nxt.add(x >> 1)
        cur = nxt; w = (w + 1) // 2
    return sib

def bytes_model(P, n0_leaves, hb=32, sb=16, cb=16, trials=20):
    rng = random.Random(7); st = P["stages"]; T = {}
    T["L0 opened cells (t0*64*16)"] = st[0]["t"] * st[0]["m"] * cb
    T["L0 salts (t0*16)"] = st[0]["t"] * sb
    T["L0 siblings"] = sum(siblings(n0_leaves, st[0]["t"], rng) for _ in range(trials)) / trials * hb
    lat_cells = lat_salt = lat_sib = 0
    for s_ in st[1:]:
        lat_cells += s_["t"] * s_["m"] * cb; lat_salt += s_["t"] * sb
        lat_sib += sum(siblings(s_["n"], s_["t"], rng) for _ in range(trials)) / trials * hb
    for _ in range(2):  # W2, G2
        lat_cells += P["t2"] * cb; lat_salt += P["t2"] * sb
        lat_sib += sum(siblings(P["n2"], P["t2"], rng) for _ in range(trials)) / trials * hb
    l = st[-1]  # G_a
    lat_cells += l["t"] * cb; lat_salt += l["t"] * sb
    lat_sib += sum(siblings(l["n"], l["t"], rng) for _ in range(trials)) / trials * hb
    T["later levels+W2+G2+G_a cells"] = lat_cells; T["later salts"] = lat_salt; T["later siblings"] = lat_sib
    T["roots (S+3)*hb"] = (P["S"] + 3) * hb
    lm = P["lm"]; smu = sum(x["mu"] for x in st)
    T["front sumcheck/zero/lincheck msgs 3lm+3 cells"] = (3 * lm + 3) * cb
    T["fold msgs 2*sum_mu cells"] = 2 * smu * cb
    T["1 cell"] = cb
    T["terminal N_S cells"] = P["NS"] * cb
    T["W2 explicit K2 cells"] = P["K2"] * cb
    return T

def show(name, B0, C0, n0):
    Pf, Pc, lam = both(B0, C0, n0)
    print("=" * 100); print(name, "B0=%d C0=%d n0=%d" % (B0, C0, n0))
    if Pf is None: print("  NO SHAPE"); return
    print("  lambda_q=%d S=%d reads=%d rounds=%d" % (lam, Pf["S"], Pf["reads"], Pf["rounds"]))
    for i, x in enumerate(Pf["stages"]):
        print("   L%d m=%d B=%d C=%d kappa=%d K=%d n=%d t=%d delta=%.6f rate=%.4f (1-d)^t=2^%.2f" % (i, x["m"], x["B"], x["C"], x["kappa"], x["K"], x["n"], x["t"], float(x["delta"]), x["K"]/x["n"], x["t"]*math.log2(1-float(x["delta"]))))
    print("   K2=%d n2=%d t2=%d NS=%d" % (Pf["K2"], Pf["n2"], Pf["t2"], Pf["NS"]))
    for lab, Pp in (("factor1", Pf), ("column-union", Pc)):
        print("   budget %s: sum=%.4f*2^-100 margin %.3f bits" % (lab, float(Pp["total"] * 2**100), -math.log2(Pp["total"]) - 100))
    for hb in (32, 29):
        T = bytes_model(Pf, n0, hb=hb)
        print("   [EST] hb=%d total %d B (%.1f KB)" % (hb, sum(T.values()), sum(T.values())/1000))
        if hb == 32:
            for k, v in T.items(): print("        %-48s %9.0f" % (k, v))

if __name__ == "__main__":
    B = 3 * 2**17
    for C0 in (0, 1):
        for nm, n0 in (("3/4", 2**19), ("2/3", 9 * 2**16), ("1/2", 3 * 2**18)):
            show("Design Q literal K0=3*2^17+C0+kappa, rate %s" % nm, B, C0, n0)
    # generator-as-is split for N1=q+3lm+1, q=3*2^23-64: B0=2^18, C0=131073 (msg 393217)
    show("generator split B0=2^18,C0=131073, rate 3/4", 2**18, 131073, 2**19)
