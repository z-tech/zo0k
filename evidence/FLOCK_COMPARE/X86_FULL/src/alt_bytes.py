"""Arithmetic only. Reuses model.py functions unchanged; replaces the per-query survival factor at chosen levels
by sqrt(K/n)+eta (Johnson-type, as Flock configs). No theorem matched; OOD/MCA terms not in ledger."""
import math, sys, pathlib
from fractions import Fraction as Q
MODEL = pathlib.Path(sys.argv[1])
M = {"__name__": "m"}
exec(compile(MODEL.read_text().split("\nbaseline = [")[0], str(MODEL), "exec"), M)
Level, W2 = M["Level"], M["W2"]

def surv(n, k, eta, johnson):
    return math.sqrt(k / n) + eta if johnson else float(1 - Q((n - k) // 2, n))

def q(n, k, lam, eta, johnson):
    return math.ceil(-lam / math.log2(surv(n, k, eta, johnson)))

def lvl(b, c, n, mu, lam, eta, johnson, rule2=False, ood=0):
    kap = 1
    while True:
        r2 = rule2 or kap > (b & -b)
        pad_at = M["next_power_two"](b + c) if r2 else b + c
        if r2 and kap > pad_at: return None
        k = pad_at + kap
        if k >= n: return None
        t = q(n, k, lam, eta, johnson)
        if t + ood <= kap: return Level(mu, b, c, kap, t, n, k)
        kap = t + ood

def w2f(levels, lam, eta, johnson, n=2048):
    kap = 1
    while True:
        k = kap + 129 + 2 * sum(x.mu for x in levels)
        t = q(n, k, lam, eta, johnson)
        if t <= kap: return W2(k, n, t)
        kap = t

def ledger(levels, w2, eta, J):
    FIELD, POW = M["FIELD"], M["POW_BITS"]
    tot = Q(M["FRONT"], FIELD)
    for i, x in enumerate(levels):
        for j in range(1, x.mu + 1): tot += Q(((1 << x.mu) >> j) * x.n + 2, FIELD)
        if i + 1 < len(levels): tot += Q(surv(x.n, x.k, eta, J[i])) ** x.t / 2**POW + Q(1, FIELD)
    last = levels[-1]
    tot += Q(last.n + w2.n + 1, FIELD)
    tot += max(Q(surv(last.n, last.k, eta, J[-2])) ** last.t, Q(surv(w2.n, w2.k, eta, J[-1])) ** w2.t) / 2**POW
    return -math.log2(float(tot))

def profile(n0, ns, J, eta, mu0=5, lanes=32, ood=0):
    b0 = 25165824 // lanes
    for lam in range(78, 100):
        levels = [lvl(b0, 6, n0, mu0, lam, eta, J[0])]
        for i, n in enumerate(ns, start=1):
            p = levels[-1]
            c = math.ceil((p.k - p.b) / 16)
            L = lvl(p.b // 16, c, n, 4, lam, eta, J[i], i == len(ns), ood if J[i] else 0)
            if L is None: return None
            levels.append(L)
        w2 = w2f(levels, lam, eta, J[-1])
        if ledger(levels, w2, eta, J) > 100.5:
            return levels, w2
    return None

def show(name, n0, ns, J, eta, **kw):
    r = profile(n0, ns, J, eta, **kw)
    if r is None: print(f"{name}: no profile"); return
    lv, w2 = r
    e, mx = M["proof_bytes"](lv, w2)
    cells = [x.n * (1 << x.mu) + (x.n if i == len(lv) - 1 else 0) for i, x in enumerate(lv)]
    print(f"{name:<52} t={[x.t for x in lv]} W2t={w2.t} K={[x.k for x in lv]} exp={e:,.0f} max={mx:,} L1cells={cells[1]/1e6:.2f}M later={sum(cells[1:])/1e6:.2f}M")

UD = [False]*5
for eta in (0.02, 0.05):
    print(f"--- eta={eta}")
    show("today (UD)", 1179648, [262144, 16384, 2048], UD, eta)
    show("Johnson L>=1 and W2, L0 UD", 1179648, [262144, 16384, 2048], [False, True, True, True, True], eta, ood=1)
    show("Johnson L>=1, L1 domain 2^17", 1179648, [131072, 16384, 2048], [False, True, True, True, True], eta, ood=1)
    show("Johnson L>=1, L1 2^17, L2 2^13", 1179648, [131072, 8192, 2048], [False, True, True, True, True], eta, ood=1)
    show("UD, L1 domain 2^17", 1179648, [131072, 16384, 2048], UD, eta)
    show("Johnson L>=1, L0 rate 3/4 (8 sixteenths)", 8*131072, [262144, 16384, 2048], [False, True, True, True, True], eta, ood=1)
    show("Johnson L>=1, L0 3/4, L1 2^17", 8*131072, [131072, 16384, 2048], [False, True, True, True, True], eta, ood=1)
