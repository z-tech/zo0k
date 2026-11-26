"""Design Q proof sizes against the settled bar (../BAR.md): proof under 500,000 bytes at 100 bits.
Replaces the grinding model of q_sizes.py, which GRIND_PAD_CHECK.md found too generous.

Accounting used here (per term, as Flock's `validate` does, but with Bizook's stricter summed ledger):
    sum over rounds i of  eps_i * 2^-g_i  <=  2^-100
where g_i is the number of proof-of-work bits ground immediately before round i's verifier message.
Only the query rounds get proof-of-work (one grind per level: the switch round of every level but the
last, and the terminal round). Fold rounds, sumcheck rounds and the blinder round get none.
Cost of a plan = sum over grinds of 2^g expected hashes, compared with the ranked Flock profile's
6*2^19 + 3*(2^14 + 2^11 + 2^8 + 2^6 + 2^4) = 3,202,032 hashes.

[C] SPEC generator (G03/checks/g03_params.py via ../DESIGN_Q_CHECK/qprofile.py, imported read-only),
[E] byte model (qprofile.bytes_model). Packed Bizook and Design Q are UNPROVED.
Run: python3 -I -B q_sizes2.py"""
import importlib.util, sys, math
sys.dont_write_bytecode = True
from fractions import Fraction as Q
D = "/Users/zitek/Documents/GitHub/bizook/evidence/FLOCK_COMPARE/DESIGN_Q_CHECK/"
s = importlib.util.spec_from_file_location("qp", D + "qprofile.py"); qp = importlib.util.module_from_spec(s); s.loader.exec_module(qp)
g = qp.g; clog2 = qp.clog2; FIELD = g.FIELD
LIMIT = 500_000; FLOCK_FAST = 436_559
FLOCK_POW = 6 * 2**19 + 3 * (2**14 + 2**11 + 2**8 + 2**6 + 2**4)
SCAN_RATE = 62e6  # hashes per second, one thread, Flock's grind_pow at 19 bits (raw/q_grind.txt)

LAM = {}  # per-level query security parameter, set by the search


def level(msg, mu_s, lam, n_fixed=None):
    """as qprofile.level (later levels at rate <= 1/4)."""
    kap = 1
    while True:
        K = msg + kap; n = n_fixed if n_fixed else 2 ** clog2(4 * K)
        if n <= K: return None
        d = g.reludr_delta(n, K); t = g.min_t(d, lam)
        if t is None: return None
        if t <= kap: return dict(m=2**mu_s, mu=mu_s, a=msg, kappa=kap, K=K, n=n, delta=d, t=t)
        kap = t
qp.level = level


def split_terms(P):
    """indices of the query terms in P['kap'] (order fixed by g03_params._sm_finish)."""
    st = P["stages"]; S = len(st); i = P["lm"] + 4; q = []
    for s_, x in enumerate(st):
        i += x["mu"]
        if s_ < S - 1:
            q.append(i); i += 1
    i += 1  # blinder round
    q.append(i)  # terminal round
    assert i == len(P["kap"]) - 1 and len(q) == S
    return q


def effective(P, gbits):
    """sum of eps_i * 2^-g_i with proof-of-work only on query rounds; gbits[s] for level s (last value repeated)."""
    q = split_terms(P); kap = P["kap"]; tot = Q(0); S = len(q)
    for i, e in enumerate(kap):
        if i in q:
            s_ = q.index(i); gb = gbits[min(s_, len(gbits) - 1)]
            if s_ < S - 1:
                tot += Q(1, FIELD) + (e - Q(1, FIELD)) / 2**gb  # the 1/|F| part of a switch round is not credited
            else:
                tot += e / 2**gb
        else:
            tot += e
    return tot


def search(B0, n0, mu0, gbits, mul=4, Tmax=512):
    """least uniform lambda_q (used for every level's t) such that the effective column-union ledger is <= 2^-100."""
    gmax = max(gbits)
    for lam in range(max(1, 100 - gmax - 2), 140):
        Pc = qp.prof(B0, 0, n0, lam, True, mu0=mu0, mul=mul, Tmax=Tmax)
        if Pc is None: continue
        if effective(Pc, gbits) <= Q(1, 2**100):
            Pf = qp.prof(B0, 0, n0, lam, False, mu0=mu0, mul=mul, Tmax=Tmax)
            return Pf, Pc, lam
    return None, None, None


RATES = [("3/4", 8), ("2/3", 9), ("0.6", 10), ("6/11", 11), ("1/2", 12)]  # sixteenths of the ambient domain used
PLANS = [("none", [0]), ("16 x every level", [16]), ("19 x every level", [19]), ("19 at level 0 only", [19, 0]), ("19/14/11/8", [19, 14, 11, 8])]

print("Bar: proof < %d B at 100 bits (ranked Flock profile: %d B, %d proof-of-work hashes)." % (LIMIT, FLOCK_FAST, FLOCK_POW))
print("lanes rate  proof-of-work plan     | lam_q t0   later t         | L0 KB  later KB  TOTAL B  under limit  vs Flock | PoW hashes (x Flock)  est. PoW s | margin bits")
out = []
for lanes in (32, 64, 16):
    mu0 = int(math.log2(lanes))
    for rn, six in RATES:
        n0 = six * 2**16 * (64 // lanes); B0 = 3 * 2**17 * (64 // lanes)
        for pn, gb in PLANS:
            Pf, Pc, lam = search(B0, n0, mu0, gb)
            if Pf is None:
                print("%5d %-5s %-22s | NO SHAPE" % (lanes, rn, pn)); continue
            T = qp.bytes_model(Pf, n0, hb=32)
            st = Pf["stages"]; S = len(st)
            gl = [gb[min(i, len(gb) - 1)] for i in range(S)]
            ngrind = sum(1 for x in gl if x > 0)
            tot = sum(T.values()) + 8 * ngrind
            l0 = T["L0 opened cells (t0*64*16)"] + T["L0 salts (t0*16)"] + T["L0 siblings"]
            hashes = sum(2**x for x in gl if x > 0)
            eff = effective(Pc, gb)
            margin = -math.log2(eff) - 100
            print("%5d %-5s %-22s | %4d %4d  %-15s | %6.1f %8.1f %8d  %-11s  %5.2f   | %9d (%4.2f)      %6.3f     | %.2f" % (
                lanes, rn, pn, lam, st[0]["t"], str([x["t"] for x in st[1:]]), l0 / 1e3, (tot - l0) / 1e3, tot,
                "YES" if tot < LIMIT else "no", tot / FLOCK_FAST, hashes, hashes / FLOCK_POW, hashes / SCAN_RATE, margin))
            out.append((lanes, rn, pn, tot, hashes))
    print()
