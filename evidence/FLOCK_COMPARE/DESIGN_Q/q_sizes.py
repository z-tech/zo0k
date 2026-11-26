"""SUPERSEDED by q_sizes2.py (2026-11-23): the grinding model below credits every round and is too generous
(see ../DESIGN_Q_CHECK/GRIND_PAD_CHECK.md). Kept for the record; do not quote its grinding columns.
Design Q proof-size exploration (session bizook-3b). Imports the independent checker's generator wrapper and byte model
read-only (../DESIGN_Q_CHECK/qprofile.py, which imports G03/checks/g03_params.py). [C] SPEC generator, [E] byte model.
Knobs: level-0 lanes (64/32/16), level-0 rate, later-level rate (1/4, 1/8, 1/16), terminal limit, grinding bits.
Grinding model: with g bits of proof-of-work, the ledger target is 2^-(100-g) (every round term may be 2^g larger).
Packed Bizook and Design Q are UNPROVED. Run: python3 -I -B q_sizes.py"""
import importlib.util, sys, math
sys.dont_write_bytecode = True
from fractions import Fraction as Q
D = "/Users/zitek/Documents/GitHub/bizook/evidence/FLOCK_COMPARE/DESIGN_Q_CHECK/"
s = importlib.util.spec_from_file_location("qp", D + "qprofile.py"); qp = importlib.util.module_from_spec(s); s.loader.exec_module(qp)
g = qp.g; clog2 = qp.clog2
LATER_INV = [4]
def level(msg, mu_s, lam, n_fixed=None):
    kap = 1
    while True:
        K = msg + kap; n = n_fixed if n_fixed else 2 ** clog2(LATER_INV[0] * K)
        if n <= K: return None
        d = g.reludr_delta(n, K); t = g.min_t(d, lam)
        if t is None: return None
        if t <= kap: return dict(m=2**mu_s, mu=mu_s, a=msg, kappa=kap, K=K, n=n, delta=d, t=t)
        kap = t
qp.level = level
def both(B0, n0, mu0, bits, mul, Tmax):
    for lam in range(bits + 1, bits + 30):
        Pc = qp.prof(B0, 0, n0, lam, True, mu0=mu0, mul=mul, Tmax=Tmax)
        if Pc is not None and Pc["total"] <= Q(1, 2**bits):
            return qp.prof(B0, 0, n0, lam, False, mu0=mu0, mul=mul, Tmax=Tmax), Pc, lam
    return None, None, None
FLOCK = {"Fast": 436559, "Secure": 650247}
rows = []
def run(lanes, rate_name, n0_per64, later_inv, Tmax, grind, mul=4):
    mu0 = int(math.log2(lanes)); B0 = 3 * 2**17 * (64 // lanes); n0 = n0_per64 * (64 // lanes)
    LATER_INV[0] = later_inv
    Pf, Pc, lam = both(B0, n0, mu0, 100 - grind, mul, Tmax)
    if Pf is None: rows.append((lanes, rate_name, later_inv, Tmax, grind, None)); return
    T = qp.bytes_model(Pf, n0, hb=32)
    tot = sum(T.values()); l0 = T["L0 opened cells (t0*64*16)"] + T["L0 salts (t0*16)"] + T["L0 siblings"]
    st = Pf["stages"]
    rows.append((lanes, rate_name, later_inv, Tmax, grind, dict(tot=tot, l0=l0, later=tot - l0, t0=st[0]["t"], S=Pf["S"], lam=lam,
                 ts=[x["t"] for x in st], ms=[x["m"] for x in st], margin=-math.log2(Pc["total"]) - (100 - grind), later_cells=sum(x["m"] * x["n"] for x in st[1:]) + 2 * Pf["n2"] + st[-1]["n"])))
RATES = [("1/2", 3 * 2**18), ("0.6", 5 * 2**17), ("2/3", 9 * 2**16), ("3/4", 2**19)]
for lanes in (64, 32, 16):
    for rn, n0 in RATES:
        for later_inv, Tmax in ((4, 512), (16, 512), (16, 2048)):
            for grind in (0, 19):
                run(lanes, rn, n0, later_inv, Tmax, grind)
print("lanes rate  later-rate Tmax grind | t0   levels(queries)            | L0 KB  later KB  TOTAL KB | vs Fast vs Secure | margin(col-union) later-oracle-cells")
for lanes, rn, li, Tm, gr, r in rows:
    if r is None: print("%5d %-5s 1/%-3d %5d %5d | NO SHAPE" % (lanes, rn, li, Tm, gr)); continue
    print("%5d %-5s 1/%-3d %5d %5d | %4d  %-26s | %6.1f %8.1f %8.1f | %5.2f   %5.2f   | %.2f b  %d" % (lanes, rn, li, Tm, gr, r["t0"], str(r["ts"][1:]) + " S=%d" % r["S"], r["l0"] / 1e3, r["later"] / 1e3, r["tot"] / 1e3, r["tot"] / FLOCK["Fast"], r["tot"] / FLOCK["Secure"], r["margin"], r["later_cells"]))
