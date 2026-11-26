"""LEVER 3 (A): level-0 profile and error budget for T44 with level 0 at rate 2/3 on a union of three cosets (n0 = 3 * 2^18).
[COMP] exact rationals from the SPEC generator's own functions (g03_params._sm_finish, reludr_delta, min_t), imported READ-ONLY;
the level-0 domain size n0 is an explicit input (3 * 2^18 is not a power of two; the SPEC rule 2^ceil(log2 .) cannot express it).
Packed Bizook, the three-coset level 0 and the tight layout are UNPROVED; the ledger formulas assume an RS code on a 2^d affine
domain (see lever3_report.md section A3): for n0 = 3 * 2^18 the level-0 terms are [COMP] under an UNCHECKED analogy.
Run: python3 -B evidence/FLOCK_COMPARE/PROTO/lever3_profile.py   (needs profile25.py / shapes_probe.py in the parent directory)
"""
import importlib.util, math, os, random, sys
from fractions import Fraction as Q
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__)); PAR = os.path.join(HERE, "..")
def load(n, p):
    s = importlib.util.spec_from_file_location(n, os.path.join(PAR, p)); m = importlib.util.module_from_spec(s); s.loader.exec_module(m); return m
P25 = load("profile25", "profile25.py"); g = P25.g; clog2 = g.clog2

def sm_profile_n0(p, q, mu0, mu_later, Tmax, lam, n0, colfactor):
    """like shapes_probe.sm_profile_x, but level 0 has the explicit code length n0 (any integer > K0)."""
    lm = clog2(p + q); N1 = q + 3 * lm + 1; m = 2 ** mu0
    def level(msg, mu_s, n_fixed=None):
        kap = 1
        while True:
            K = msg + kap
            n = n_fixed if n_fixed is not None else 2 ** clog2(4 * K)
            if n <= K: return None
            d = g.reludr_delta(n, K); t = g.min_t(d, lam)
            if t is None: return None
            if t <= kap: return dict(m=2 ** mu_s, mu=mu_s, a=msg, kappa=kap, K=K, n=n, delta=d, t=t)
            kap = t
    L0msg = -(-N1 // m); B0 = 2 ** (L0msg.bit_length() - 1); C0 = -(-max(0, N1 - m * B0) // m)
    st0 = level(B0 + C0, mu0, n0)
    if st0 is None or st0["kappa"] > B0: return None
    st0.update(B=B0, C=C0); stages = [st0]
    while stages[-1]["K"] > Tmax:
        prev = stages[-1]; chosen = None
        for mu_s in range(mu_later, 0, -1):
            m_s = 2 ** mu_s
            if prev["B"] % m_s: continue
            B = prev["B"] // m_s; C = -(-(prev["K"] - prev["B"]) // m_s)
            L = level(B + C, mu_s)
            if L is None or L["kappa"] > B: continue
            L.update(B=B, C=C); chosen = L; break
        if chosen is None: return None
        stages.append(chosen)
        if len(stages) > 12: return None
    return g._sm_finish(lm, stages, lam, 4, colfactor)

def both(p, q, mu0, mu_later, Tmax, n0, bits=100):
    for lam in range(bits + 1, bits + 30):
        Pc = sm_profile_n0(p, q, mu0, mu_later, Tmax, lam, n0, True)
        if Pc is not None and Pc["total"] <= Q(1, 2 ** bits):
            return sm_profile_n0(p, q, mu0, mu_later, Tmax, lam, n0, False), Pc, lam
    return None, None, None

def siblings_random(sizes_positions, t, rng):
    """simulate a Merkle multi-proof (flat forest of perfect subtrees, one per coset) for t distinct random leaves of the
    union; sizes_positions = list of subtree depths; returns (siblings, subtree roots needed at the top)."""
    n_sub = [1 << d for d in sizes_positions]; total = sum(n_sub)
    pos = set()
    while len(pos) < t: pos.add(rng.randrange(total))
    sib = 0; base = 0; active_sub = []
    for i, d in enumerate(sizes_positions):
        cur = {x - base for x in pos if base <= x < base + n_sub[i]}
        active_sub.append(bool(cur))
        for _ in range(d):
            nxt = set()
            for x in cur:
                if (x ^ 1) not in cur: sib += 1
                nxt.add(x >> 1)
            cur = nxt
        base += n_sub[i]
    # top: root = H(H(r0,r1), r2) for 3 subtrees; a sibling root is emitted when its partner subtree has no query
    top = 0
    if len(sizes_positions) == 3:
        a0, a1, a2 = active_sub
        if a0 != a1: top += 1
        if (a0 or a1) != a2: top += 1
    return sib, top

def byte_model(P, n0_union, trials=7, live0=44, hb=32, sb=16):
    """[EST] proof bytes as profile25.byte_model (level 0 opens the 44 LIVE cells of a row, T44), but level 0 as a forest of three depth-d subtrees (n0_union = 3*2^d) or one tree."""
    rng = random.Random(0xB12003); st = P["stages"]; S = len(st)
    cells = salts = roots = 0; sibs = 0.0
    for i, s in enumerate(st):
        cells += (live0 if i == 0 else s["m"]) * s["t"]; salts += s["t"]; roots += 1
        if i == 0 and n0_union is not None:
            d = n0_union
            acc = 0
            for _ in range(trials):
                a, b = siblings_random([d, d, d], s["t"], rng); acc += a + b
            sibs += acc / trials
        else:
            acc = 0
            for _ in range(trials): acc += P25.multiproof_siblings(int(math.log2(s["n"])), s["t"], rng)
            sibs += acc / trials
    for _ in range(2):
        cells += P["t2"]; salts += P["t2"]; roots += 1
        sibs += sum(P25.multiproof_siblings(int(math.log2(P["n2"])), P["t2"], rng) for _ in range(trials)) / trials
    last = st[-1]
    cells += last["t"]; salts += last["t"]; roots += 1
    sibs += sum(P25.multiproof_siblings(int(math.log2(last["n"])), last["t"], rng) for _ in range(trials)) / trials
    total = (cells + P["explicit"]) * 16 + salts * sb + (sibs + roots) * hb
    return dict(cells=cells, explicit=P["explicit"], salts=salts, siblings=sibs, roots=roots, bytes=total)

def show(name, Pf, Pc, lam, n0_sub_depth=None):
    print("=" * 110); print(name)
    st = Pf["stages"]
    print("  lambda_q = %d ; S = %d ; rounds = %d ; reads = %d ; explicit = %d ; N_S = %d ; K2 = %d (n2 = %d, t2 = %d)" % (lam, Pf["S"], Pf["rounds"], Pf["reads"], Pf["explicit"], Pf["NS"], Pf["K2"], Pf["n2"], Pf["t2"]))
    for i, s in enumerate(st):
        print("    L%d: mu=%d m=%2d B=%-7d kappa=%-4d C=%-3d K=%-8d n=%-8d t=%-4d delta=%.6f (1-delta)^t=2^%.2f  rate K/n=%.4f  oracle cells %d"
              % (i, s["mu"], s["m"], s["B"], s["kappa"], s["C"], s["K"], s["n"], s["t"], float(s["delta"]), s["t"] * math.log2(1 - float(s["delta"])), s["K"] / s["n"], s["m"] * s["n"]))
    for lab, Pp in (("factor 1", Pf), ("column union", Pc)):
        print("  budget (%s): sum kappa = %.6f * 2^-100 (margin %.3f bits)" % (lab, float(Pp["total"] * 2 ** 100), -math.log2(Pp["total"]) - 100))
    # largest ledger terms, column union
    terms = sorted(((math.log2(e), i) for i, e in enumerate(Pc["kap"])), reverse=True)[:6]
    print("  largest column-union ledger terms (log2, index):", ["%.2f@%d" % t for t in terms])
    bm = byte_model(Pf, n0_sub_depth)
    for hb in (29, 25):
        print("      same proof with %d-byte digests, 16-byte salts: %.1f KB" % (hb, byte_model(Pf, n0_sub_depth, hb=hb)["bytes"] / 1000))
    print("  [EST] proof bytes (44 live level-0 cells) %d (%.1f KB): cells %d, explicit %d, salts %d, siblings %.0f, roots %d" % (bm["bytes"], bm["bytes"] / 1000, bm["cells"], bm["explicit"], bm["salts"], bm["siblings"], bm["roots"]))
    return bm

if __name__ == "__main__":
    p = 64; q = 2 ** 25 - 64
    # baseline: T44 rate 1/2 (n0 = 2^20), reproduces step profile (t0 249, lambda_q 103, 502 KB)
    Pf, Pc, lam = both(p, q, 6, 4, 512, 2 ** 20)
    bm0 = show("T44 BASELINE: 64-col profile, level 0 rate 1/2, n0 = 2^20 (single tree)", Pf, Pc, lam, None)
    Pf3, Pc3, lam3 = both(p, q, 6, 4, 512, 3 * 2 ** 18)
    bm1 = show("T44 LEVER 3: level 0 rate 2/3, n0 = 3*2^18 (three cosets, forest of three depth-18 Merkle trees)", Pf3, Pc3, lam3, 18)
    print("=" * 110)
    print("delta of unique decoding at rate 2/3: (1-rate)/2 = 1/6 = %.6f; level-0 relUDR here %.6f (padded K0 = %d)" % (1 / 6, float(Pf3["stages"][0]["delta"]), Pf3["stages"][0]["K"]))
    print("level-0 queries: %d -> %d (+%d); total reads %d -> %d; proof %.1f KB -> %.1f KB (+%.1f KB, +%.1f%%)" % (
        Pf["stages"][0]["t"], Pf3["stages"][0]["t"], Pf3["stages"][0]["t"] - Pf["stages"][0]["t"], Pf["reads"], Pf3["reads"],
        bm0["bytes"] / 1000, bm1["bytes"] / 1000, (bm1["bytes"] - bm0["bytes"]) / 1000, 100 * (bm1["bytes"] / bm0["bytes"] - 1)))
    print("oracle cells: %d -> %d" % (Pf["oracle"], Pf3["oracle"]))
    # sensitivity: smallest lambda_q that works for each; lambda_q = 103 forced for the 2/3 profile?
    for lam_try in (102, 103, 104, 105):
        a = sm_profile_n0(p, q, 6, 4, 512, lam_try, 3 * 2 ** 18, True)
        if a is None: print("  lambda_q=%d: no shape" % lam_try); continue
        print("  lambda_q=%d at rate 2/3: t0=%d, column-union margin %.3f bits" % (lam_try, a["stages"][0]["t"], -math.log2(a["total"]) - 100))
