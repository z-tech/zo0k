"""Shape and proof-size ESTIMATE for PROTOCOL_Q at the real parameters (32 lanes, level-0 rate 0.6, 16-bit proof-of-work
before each query round).  Uses the SPEC generator helpers (reludr_delta, min_t) read-only through DESIGN_Q_CHECK/qprofile.py.
Pad rule 1: pads directly above the body 3*2^x (needs kappa <= 2^x); rule 2: aligned pad block at 2^p >= B + C.
The front-end ledger numerator is hand-written (see PROTOCOL_Q.md section 7).  Not a checked ledger.
Run: python3 -I -B q_shape.py"""
import importlib.util, sys, math
sys.dont_write_bytecode = True
from fractions import Fraction as Q
D = "/Users/zitek/Documents/GitHub/bizook/evidence/FLOCK_COMPARE/DESIGN_Q_CHECK/"
s = importlib.util.spec_from_file_location("qp", D + "qprofile.py"); qp = importlib.util.module_from_spec(s); s.loader.exec_module(qp)
g = qp.g; clog2 = g.clog2; FIELD = g.FIELD
def level(msg, mu_s, lam, n_fixed=None):
    kap = 1
    while True:
        K = msg + kap; n = n_fixed if n_fixed else 2 ** clog2(4 * K)
        if n <= K: return None
        d = g.reludr_delta(n, K); t = g.min_t(d, lam)
        if t is None: return None
        if t <= kap: return dict(m=2**mu_s, mu=mu_s, a=msg, kappa=kap, K=K, n=n, delta=d, t=t)
        kap = t
def prof(B0, C0, n0, lam, mu0, aux, front):
    st0 = level(B0 + C0, mu0, lam, n0); st0.update(B=B0, C=C0, rule=1); st = [st0]
    while st[-1]["K"] > 512:
        prev = st[-1]; ch = None
        for mu_s in range(4, 0, -1):
            m_s = 2**mu_s
            if prev["B"] % m_s: continue
            B = prev["B"] // m_s; C = -(-(prev["K"] - prev["B"]) // m_s)
            L = level(B + C, mu_s, lam)
            if L is None: continue
            x = (B // 3).bit_length() - 1; rule = 1
            if L["kappa"] > 2 ** x:   # pads do not fit under the lowest set bit of B: aligned pad block at 2^p (rule 2)
                p = clog2(B + C); L = level(2 ** p, mu_s, lam); rule = 2
                if L is None or L["kappa"] > 2 ** p: continue
            L.update(B=B, C=C, rule=rule); ch = L; break
        if ch is None: return None
        st.append(ch)
    smu = sum(x["mu"] for x in st)
    kap2 = 1
    while True:
        K2 = kap2 + aux + 2 * smu; n2 = 2 ** clog2(4 * K2); d2 = g.reludr_delta(n2, K2); t2 = g.min_t(d2, lam)
        if t2 <= kap2: break
        kap2 = t2
    return st, dict(K2=K2, n2=n2, t2=t2, d2=d2, kap2=kap2)
def ledger(st, a2, front, gb, col=True):
    F = Q(1, FIELD); tot = front * F; S = len(st)
    for s_, x in enumerate(st):
        for j in range(1, x["mu"] + 1):
            tot += ((x["m"] // 2**j if col else 1) * x["n"] + 2) * F
        if s_ < S - 1: tot += F + (1 - x["delta"]) ** x["t"] / 2**gb
    last = st[-1]
    tot += (last["n"] + a2["n2"] + 1) * F
    tot += max((1 - last["delta"]) ** last["t"], (1 - a2["d2"]) ** a2["t2"]) / 2**gb
    return tot
import random
LAM0 = 87
def run(B0, C0, n0, mu0, aux, front, gb, nfront):
    for lam in range(LAM0, 130):
        r = prof(B0, C0, n0, lam, mu0, aux, front)
        if r is None: continue
        st, a2 = r
        tot = ledger(st, a2, front, gb)
        if tot <= Q(1, 2**100): break
    print("lam", lam, "margin bits %.3f" % (-math.log2(tot) - 100))
    for i, x in enumerate(st): print("  L%d m=%d B=%d C=%d kappa=%d K=%d n=%d t=%d delta=%.5f rate=%.4f pad-rule=%d" % (i, x["m"], x["B"], x["C"], x["kappa"], x["K"], x["n"], x["t"], float(x["delta"]), x["K"]/x["n"], x["rule"]))
    print("  aux", {k: (float(v) if isinstance(v, Q) else v) for k, v in a2.items()})
    rng = random.Random(7); hb = 32; sb = 16; cb = 16; tr = 20
    by = {}
    by["L0 cells"] = st[0]["t"] * st[0]["m"] * cb; by["L0 salts"] = st[0]["t"] * sb
    by["L0 sib"] = sum(qp.siblings(n0, st[0]["t"], rng) for _ in range(tr)) / tr * hb
    lc = ls = lsi = 0
    for x in st[1:]:
        lc += x["t"] * x["m"] * cb; ls += x["t"] * sb; lsi += sum(qp.siblings(x["n"], x["t"], rng) for _ in range(tr)) / tr * hb
    for _ in range(2):
        lc += a2["t2"] * cb; ls += a2["t2"] * sb; lsi += sum(qp.siblings(a2["n2"], a2["t2"], rng) for _ in range(tr)) / tr * hb
    l = st[-1]; lc += l["t"] * cb; ls += l["t"] * sb; lsi += sum(qp.siblings(l["n"], l["t"], rng) for _ in range(tr)) / tr * hb
    by["later cells"] = lc; by["later salts"] = ls; by["later sib"] = lsi
    by["roots"] = (len(st) + 4) * hb; by["front cells"] = nfront * cb; by["fold msgs"] = 2 * sum(x["mu"] for x in st) * cb
    # roots: level 0 has two trees, so S + 4 roots
    by["mu'"] = cb; by["u_a"] = l["K"] * cb; by["u2"] = a2["K2"] * cb; by["pow nonces"] = 8 * len(st)
    for k, v in by.items(): print("     %-12s %9.0f" % (k, v))
    print("  TOTAL %.0f" % sum(by.values()))
front = 19 + 127 + 78 + 16 + 2 + 1 + 1 + 18 + 1 + 127 + 2   # PROTOCOL_Q.md section 7
nfront = 64 + 78 + 2 + 18 + 1
print("== Design Q, 32 lanes, rate 0.6, C0=6, 129 link cells in W2, 16-bit PoW per query round")
run(3 * 2**18, 6, 10 * 2**17, 5, 129, front, 16, nfront)
