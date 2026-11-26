"""Design Q: proof-size exploration for the user's requirement of 2026-11-23 (proof at least as small as Flock's
436,559 bytes, prover no slower, verifier faster).  ESTIMATES from a model, not measurements; nothing here is proved.

Extends protocol/q_shape.py (same level rule, pad rules and byte model) with:
  (A) merged blinder oracles: G2 is a second column of W2's tree, G_a a 17th column of the last level's tree
      (same domains, same query positions; committed earlier than in SPEC, which only helps binding);
  (P) proof-of-work bits chosen per query round, and optionally per level before each fold challenge;
  (B) the hybrid of LD_STUDY: level 0 and W2 stay in unique decoding, later levels are list-decoded below the Johnson
      radius with one out-of-domain sample each.  Error terms as LD_STUDY/ld_study.py `ledger` (policy 'cu'):
      fold rows  fac * E0(n,K,e)/q + 3 L/q   with ArkLib's johnsonExceptionCount (imported, exact rationals),
      OOD        L^2/2 * (K-1)/q   (no proof-of-work credit, as in Flock's check),
      switch     (1-delta)^t + L_next/q,   gamma  E0_last/q + n2/q + L/q.
      One extra pad per column of a list-decoded level hides the out-of-domain answer.
Accounting: sum_i eps_i * 2^-g_i <= 2^-100, g_i ground immediately before round i's verifier message.
Run: python3 -I -B q_shape2.py"""
import importlib.util, sys, math, random
sys.dont_write_bytecode = True
from fractions import Fraction as Q
E = "/Users/zitek/Documents/GitHub/bizook/evidence/"
def load(name, path):
    s = importlib.util.spec_from_file_location(name, path); m = importlib.util.module_from_spec(s); sys.modules[name] = m; s.loader.exec_module(m); return m
qp = load("qp", E + "FLOCK_COMPARE/DESIGN_Q_CHECK/qprofile.py")
ld = load("ld_study", E + "LD_STUDY/ld_study.py")
g = qp.g; clog2 = g.clog2; FIELD = g.FIELD; QF = Q(1, FIELD)
FLOCK = 436_559; FLOCK_POW = 6 * 2**19 + 3 * (2**14 + 2**11 + 2**8 + 2**6 + 2**4); SCAN = 62e6
FRONT = 19 + 127 + 78 + 16 + 2 + 1 + 1 + 18 + 1 + 127 + 2   # PROTOCOL_Q.md section 7 (numerator of the front-end terms)
NFRONT = 64 + 78 + 2 + 18 + 1


def level(msg, mu_s, lam, n_fixed=None, reg="UD", beta=None, extra_pad=0):
    """one level: least kappa >= t + extra_pad.  UD: SPEC radius.  LD: largest radius with E0/q <= 2^-beta."""
    kap = 1 + extra_pad
    while True:
        K = msg + kap; n = n_fixed if n_fixed else 2 ** clog2(4 * K)
        if n <= K: return None
        if reg == "UD":
            e = (n - K) // 2; L = 1
        else:
            e = ld.ld_radius(n, K, beta, 128)
            if e is None: return None
            L = ld.pairwise_johnson_L(n, K, e)
        t = ld.min_t(n, e, lam)
        if t is None: return None
        if t + extra_pad <= kap:
            return dict(m=2**mu_s, mu=mu_s, a=msg, kappa=kap, K=K, n=n, e=e, delta=Q(e, n), t=t, reg=reg, L=L)
        kap = t + extra_pad


def prof(B0, C0, n0, lam_q, mu0, aux, later_reg="UD", beta=None):
    """lam_q: list of per-level query security parameters (level 0 .. last, then W2 uses the last one)."""
    lq = lambda i: lam_q[min(i, len(lam_q) - 1)]
    st0 = level(B0 + C0, mu0, lq(0), n0)
    if st0 is None: return None
    st0.update(B=B0, C=C0, rule=1); st = [st0]
    while st[-1]["K"] > 512:
        prev = st[-1]; ch = None; i = len(st); xp = 1 if later_reg == "LD" else 0
        for mu_s in range(4, 0, -1):
            m_s = 2**mu_s
            if prev["B"] % m_s: continue
            B = prev["B"] // m_s; C = -(-(prev["K"] - prev["B"]) // m_s)
            L = level(B + C, mu_s, lq(i), None, later_reg, beta, xp)
            if L is None: continue
            x = (B // 3).bit_length() - 1; rule = 1
            if L["kappa"] > 2 ** x:
                p = clog2(B + C); L = level(2 ** p, mu_s, lq(i), None, later_reg, beta, xp); rule = 2
                if L is None or L["kappa"] > 2 ** p: continue
            L.update(B=B, C=C, rule=rule); ch = L; break
        if ch is None: return None
        st.append(ch)
    smu = sum(x["mu"] for x in st); S = len(st)
    n_ood = (S - 1) if later_reg == "LD" else 0          # one private cell per out-of-domain answer, in W2
    kap2 = 1
    while True:
        K2 = kap2 + aux + 2 * smu + n_ood; n2 = 2 ** clog2(4 * K2); e2 = (n2 - K2) // 2; t2 = ld.min_t(n2, e2, lq(S - 1))
        if t2 <= kap2: break
        kap2 = t2
    return st, dict(K2=K2, n2=n2, t2=t2, d2=Q(e2, n2), kap2=kap2)


def ledger(st, a2, gq, gf):
    """sum of eps_i 2^-g_i.  gq[s]: bits before the query round of level s; gf[s]: bits before each fold challenge of level s."""
    S = len(st); G = lambda v, i: v[min(i, len(v) - 1)]
    tot = FRONT * QF
    for s_, x in enumerate(st):
        em = Q(x["n"], FIELD) if x["reg"] == "UD" else min(Q(1), ld.arklib_E0(x["n"], x["K"], x["e"])[0] / FIELD)
        rd = 2 + (1 if x["reg"] == "LD" else 0)
        for j in range(1, x["mu"] + 1):
            tot += ((x["m"] // 2**j) * em + rd * x["L"] * QF) / 2 ** G(gf, s_)
        if s_ < S - 1:
            nx = st[s_ + 1]
            if nx["reg"] == "LD": tot += Q(nx["L"] ** 2, 2) * Q(nx["K"] - 1, FIELD)
            tot += (1 - x["delta"]) ** x["t"] / 2 ** G(gq, s_) + nx["L"] * QF
    last = st[-1]
    ea = Q(last["n"], FIELD) if last["reg"] == "UD" else min(Q(1), ld.arklib_E0(last["n"], last["K"], last["e"])[0] / FIELD)
    tot += ea + Q(a2["n2"], FIELD) + last["L"] * QF
    tot += max((1 - last["delta"]) ** last["t"], (1 - a2["d2"]) ** a2["t2"]) / 2 ** G(gq, S - 1)
    return tot


def search(B0, C0, n0, mu0, aux, gq, gf, later_reg="UD", beta=None):
    """least per-level lam_q = base - gq[s] such that the ledger closes."""
    for base in range(100, 125):
        lam_q = [max(1, base - gq[min(i, len(gq) - 1)]) for i in range(6)]
        r = prof(B0, C0, n0, lam_q, mu0, aux, later_reg, beta)
        if r is None: continue
        st, a2 = r
        tot = ledger(st, a2, gq, gf)
        if tot <= Q(1, 2**100): return st, a2, base, tot
    return None


def size(st, a2, n0, merged, rng, trials=60, hb=32, sb=16, cb=16):
    """returns (mean, max over trials) of the proof size in bytes; distinct query draws."""
    S = len(st); l = st[-1]
    fixed = st[0]["t"] * (st[0]["m"] * cb + sb)
    for x in st[1:]: fixed += x["t"] * (x["m"] * cb + sb)
    if merged:
        fixed += a2["t2"] * (2 * cb + sb) + l["t"] * cb                      # W2|G2 leaf; G_a as an extra cell of the last level's leaf
        roots = S + 2
    else:
        fixed += 2 * a2["t2"] * (cb + sb) + l["t"] * (cb + sb); roots = S + 4
    n_ld = sum(1 for x in st if x["reg"] == "LD")
    fixed += roots * hb + NFRONT * cb + 2 * sum(x["mu"] for x in st) * cb + cb + l["K"] * cb + a2["K2"] * cb + 8 * S
    fixed += n_ld * cb + 8 * sum(x["mu"] for x in st[1:] if x["reg"] == "LD")   # OOD answers; fold nonces on LD levels
    tot = []
    for _ in range(trials):
        sib = qp.siblings(n0, st[0]["t"], rng)
        for x in st[1:]: sib += qp.siblings(x["n"], x["t"], rng)
        sib += qp.siblings(a2["n2"], a2["t2"], rng) * (1 if merged else 2)
        if not merged: sib += qp.siblings(l["n"], l["t"], rng)
        tot.append(fixed + sib * hb)
    return sum(tot) / len(tot), max(tot)


def show(tag, six, gq, gf=(0,), later_reg="UD", beta=None, merged=True, lanes=32):
    mu0 = int(math.log2(lanes)); n0 = six * 2**16 * (64 // lanes); B0 = 3 * 2**17 * (64 // lanes)
    r = search(B0, 6, n0, mu0, 129, list(gq), list(gf), later_reg, beta)
    if r is None: print("%-34s NO SHAPE" % tag); return None
    st, a2, base, tot = r
    S = len(st); gql = [gq[min(i, len(gq) - 1)] for i in range(S)]; gfl = [gf[min(i, len(gf) - 1)] for i in range(S)]
    hashes = sum(2**b for b in gql if b) + sum(x["mu"] * 2**gfl[i] for i, x in enumerate(st) if gfl[i])
    mean, mx = size(st, a2, n0, merged, random.Random(7))
    print("%-34s rate %-5s t=%s t2=%d K_last=%d K2=%d | mean %7.0f max %7.0f  %s | PoW %8d hashes (%.2fx Flock) %.3f s | margin %.2f b" % (
        tag, {8: "3/4", 9: "2/3", 10: "0.6", 11: "6/11", 12: "1/2"}[six], [x["t"] for x in st], a2["t2"], st[-1]["K"], a2["K2"], mean, mx,
        "OK " if mx <= FLOCK else "no ", hashes, hashes / FLOCK_POW, hashes / SCAN, -math.log2(tot) - 100))
    return st, a2, mean, mx


print("Target: every proof <= %d B (Flock's). Flock's proof-of-work: %d hashes. 'max' = largest of 60 simulated query draws." % (FLOCK, FLOCK_POW))
print("\n-- current protocol (v0.3), for reference")
show("current: unmerged, 16x4", 10, (16,), merged=False)
print("\n-- (A) merged blinders only")
show("A, 16x4", 10, (16,))
print("\n-- (A) + proof-of-work per query round (level 0 first, then later levels)")
for gq in ((18,), (19,), (20, 16), (21, 16), (20, 18), (21, 18), (20, 19), (21, 19), (22, 16)):
    show("A, queries PoW %s" % (gq,), 10, gq)
print("\n-- (A) at other level-0 rates")
for six in (9, 11, 12):
    for gq in ((16,), (19,), (20, 18), (21, 19)):
        show("A, queries PoW %s" % (gq,), six, gq)
print("\n-- (A) + (B): later levels list-decoded, fold proof-of-work gf on later levels (level 0 gets none)")
for beta in (96, 98, 100, 102, 104):
    for gf in ((0, 8), (0, 12), (0, 16)):
        show("A+B beta %d gf %s q16" % (beta, gf[1]), 10, (16,), gf, "LD", beta)
print("\n-- (A) + (B) at level-0 rate 2/3 and 3/4")
for six in (9, 8):
    for beta in (96, 100):
        for gq in ((16,), (19,), (20, 16), (21, 16)):
            show("A+B beta %d gf 12 q%s" % (beta, gq), six, gq, (0, 12), "LD", beta)
