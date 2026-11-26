"""FLOCK_COMPARE stage 1: packed profile at 2^25 cells (SPEC v3.4 rule 'dpmu') and a variant with level 0 at rate 1/2.

Imports evidence/G03/checks/g03_params.py READ-ONLY (run with python3 -I -B so no bytecode is written there).
Everything here is [COMP] (exact rationals, from the SPEC generator's own functions) except the proof-byte model,
which is an [EST] built from the same shape (see byte_model).  The packed PROTOCOL is UNPROVED.

Run:  python3 -I -B evidence/FLOCK_COMPARE/profile25.py
"""
import importlib.util
import math
import os
import random
import sys
from fractions import Fraction as Q

HERE = os.path.dirname(os.path.abspath(__file__))
G03 = os.path.join(HERE, "..", "G03", "checks", "g03_params.py")
spec = importlib.util.spec_from_file_location("g03_params", G03)
g = importlib.util.module_from_spec(spec)
sys.dont_write_bytecode = True
spec.loader.exec_module(g)

FIELD = g.FIELD
clog2 = g.clog2


def sm_profile_v(p, q, mu, Tmax, lam, rate0_inv, colfactor):
    """Copy of g03_params.sm_profile, rule 'dpmu' (smr=True) branch, with the level-0 domain n0 = rate0_inv * B0
    instead of the fixed 4 * B0.  rate0_inv = 4 reproduces the SPEC rule exactly (checked in main)."""
    lm = clog2(p + q)
    N1 = q + 3 * lm + 1
    m = 2 ** mu

    def level(msg, mu_s, nsize=None, rinv=4):
        kap = 1
        while True:
            K = msg + kap
            n = 2 ** clog2(rinv * (K if nsize is None else nsize))
            if n <= K:
                return None
            d = g.reludr_delta(n, K)
            t = g.min_t(d, lam)
            if t is None:
                return None
            if t <= kap:
                return dict(m=2 ** mu_s, mu=mu_s, a=msg, kappa=kap, K=K, n=n, delta=d, t=t)
            kap = t

    L0msg = -(-N1 // m)
    B0 = 2 ** (L0msg.bit_length() - 1)
    C0 = -(-max(0, N1 - m * B0) // m)
    st0 = level(B0 + C0, mu, B0, rate0_inv)
    if st0 is None or st0["kappa"] > B0:
        return None
    st0.update(B=B0, C=C0)
    stages = [st0]
    while stages[-1]["K"] > Tmax:
        prev = stages[-1]
        chosen = None
        for mu_s in range(mu, 0, -1):
            m_s = 2 ** mu_s
            if prev["B"] % m_s:
                continue
            B = prev["B"] // m_s
            C = -(-(prev["K"] - prev["B"]) // m_s)
            L = level(B + C, mu_s)
            if L is None or L["kappa"] > B:
                continue
            L.update(B=B, C=C)
            chosen = L
            break
        if chosen is None:
            return None
        stages.append(chosen)
    return g._sm_finish(lm, stages, lam, 4, colfactor)


def budgeted_both_v(p, q, rate0_inv, mu=4, Tmax=512, bits=100):
    for lam in range(bits + 1, bits + 30):
        Pc = sm_profile_v(p, q, mu, Tmax, lam, rate0_inv, True)
        if Pc is not None and Pc["total"] <= Q(1, 2 ** bits):
            Pf = sm_profile_v(p, q, mu, Tmax, lam, rate0_inv, False)
            return Pf, Pc, lam
    return None, None, None


def multiproof_siblings(depth, t, rng):
    """Expected number of sibling hashes of a Merkle multi-proof for t distinct random leaves of a 2^depth tree
    (simulated, one sample; deterministic seed)."""
    n = 1 << depth
    pos = set()
    while len(pos) < min(t, n):
        pos.add(rng.randrange(n))
    cur = pos
    sib = 0
    for _ in range(depth):
        nxt = set()
        for x in cur:
            if (x ^ 1) not in cur:
                sib += 1
            nxt.add(x >> 1)
        cur = nxt
    return sib


def byte_model(P, hash_bytes=32, salt_bytes=16, cell_bytes=16):
    """[EST] compiled-proof bytes: opened cells + salts + Merkle multi-proof siblings + explicit cells.
    Oracles: levels 0..S-1 (n_s leaves, t_s rows of m_s cells), W2 and G2 (n2 leaves, t2 rows of 1 cell each),
    G_a (n_{S-1} leaves, t_{S-1} rows).  Roots: one hash per oracle.  Excludes serialization framing."""
    rng = random.Random(0xB12001)
    st = P["stages"]
    S = len(st)
    cells = 0
    sibs = 0
    salts = 0
    roots = 0
    for s in st:
        cells += s["m"] * s["t"]
        sibs += multiproof_siblings(int(math.log2(s["n"])), s["t"], rng)
        salts += s["t"]
        roots += 1
    # W2, G2: two oracles at n2 with t2 rows
    for _ in range(2):
        cells += P["t2"]
        sibs += multiproof_siblings(int(math.log2(P["n2"])), P["t2"], rng)
        salts += P["t2"]
        roots += 1
    # G_a at level S-1 domain
    last = st[-1]
    cells += last["t"]
    sibs += multiproof_siblings(int(math.log2(last["n"])), last["t"], rng)
    salts += last["t"]
    roots += 1
    explicit = P["explicit"]
    total = (cells + explicit) * cell_bytes + salts * salt_bytes + (sibs + roots) * hash_bytes
    return dict(cells=cells, explicit=explicit, salts=salts, siblings=sibs, roots=roots, bytes=total)


def show(name, Pf, Pc, lam):
    print("=" * 100)
    print(name)
    st = Pf["stages"]
    print("  lambda_q = %d ; S = %d ; rounds = %d ; reads = %d ; explicit = %d ; N_S = %d ; K2 = %d (n2 = %d, t2 = %d)"
          % (lam, Pf["S"], Pf["rounds"], Pf["reads"], Pf["explicit"], Pf["NS"], Pf["K2"], Pf["n2"], Pf["t2"]))
    print("  level (mu, m, B, kappa, C, K, n, t, delta, rate K/n, rate body B/n)")
    for i, s in enumerate(st):
        print("    L%d: mu=%d m=%2d B=%-8d kappa=%-4d C=%-4d K=%-8d n=%-9d t=%-4d delta=%.5f rate K/n=%.5f body B/n=%.5f oracle cells m*n=%d"
              % (i, s["mu"], s["m"], s["B"], s["kappa"], s["C"], s["K"], s["n"], s["t"], float(s["delta"]),
                 s["K"] / s["n"], s["B"] / s["n"], s["m"] * s["n"]))
    print("  oracle cells total = %d (= 2^%.3f)" % (Pf["oracle"], math.log2(Pf["oracle"])))
    for lab, P in (("factor 1", Pf), ("column union", Pc)):
        tot = P["total"]
        print("  error budget (%s): sum kappa = %.6f * 2^-100  (margin %.3f bits)  [exact Fraction, 'total' field]"
              % (lab, float(tot * 2 ** 100), -math.log2(tot) - 100))
    # per-term ledger, column union
    print("  ledger terms (column union), log2 each:")
    for i, e in enumerate(Pc["kap"]):
        pass
    kinds = {}
    for e in Pc["kap"]:
        kinds.setdefault("%.2f" % math.log2(e), 0)
        kinds["%.2f" % math.log2(e)] += 1
    for k in sorted(kinds, key=float):
        print("      2^%s  x %d" % (k, kinds[k]))
    bm = byte_model(Pf)
    print("  [EST] compiled proof bytes (BLAKE3 32-byte hashes, 16-byte salts, 16-byte cells): %d B = %.1f KB"
          "  (opened cells %d, explicit %d, salts %d, siblings %d, roots %d)"
          % (bm["bytes"], bm["bytes"] / 1000, bm["cells"], bm["explicit"], bm["salts"], bm["siblings"], bm["roots"]))
    return bm


def main():
    p = 64
    for k in (25,):
        q = 2 ** k - p
        # (1) the SPEC rule, via the generator itself
        Pf0, Pc0, lam0 = g.sm_budgeted_both(p, q)
        # (2) the local copy with rate0_inv = 4 must reproduce it exactly
        Pf4, Pc4, lam4 = budgeted_both_v(p, q, 4)
        assert lam0 == lam4 and Pf0["reads"] == Pf4["reads"] and Pc0["total"] == Pc4["total"] and Pf0["oracle"] == Pf4["oracle"], "local copy != generator"
        print("local copy with rate0_inv=4 reproduces g03_params.sm_budgeted_both at k=%d exactly (lambda_q, reads, oracle, ledger)" % k)
        show("PROFILE A (SPEC v3.4 rule, level 0 at body-rate 1/4), N = 2^%d cells, p = %d" % (k, p), Pf0, Pc0, lam0)
        PfH, PcH, lamH = budgeted_both_v(p, q, 2)
        if PfH is None:
            print("VARIANT B (level 0 at body-rate 1/2): NO shape")
        else:
            show("VARIANT B (level 0 at body-rate 1/2; levels >= 1 unchanged at rate 1/4), N = 2^%d cells" % k, PfH, PcH, lamH)
    # also the 2^18-compression Flock layout facts used by the comparison
    print("=" * 100)
    print("Flock layout at 2^18 BLAKE3 compressions: m = 32 bits, packed cells 2^25 = %d; level-0 codeword 2^26 cells at rate 1/2 (64 interleaved lanes x 2^20)" % 2 ** 25)


if __name__ == "__main__":
    main()
