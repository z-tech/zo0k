#!/usr/bin/env python3
"""E00 cost tables -- PAPER CALCULATIONS ONLY (not Lean, not measurements).

Run:  python3 -I evidence/E00/e00_costs.py > evidence/E00/e00_costs.out

Stdlib only, deterministic.  Counts are exact integers; error terms are exact Fractions; floats are used
only to print log2 values and, in part R, to mirror the Rust f64 query formula.

Parts
  R  Recompute the rust/bizook (bizook3) Layout and proof-section sizes from protocol.rs formulas and
     compare with DESIGN.md / results/bench-20261118.txt.  Also count the field cells its verifier reads
     when its proof is viewed as an IOP (Merkle data excluded).
  B  B0 cost formulas (G03 SPEC sections 3, 6.3, 8.3) -- regression against the G03 Profile M row.
  C  Recursive code-switching route (CS-route, E00 section 4) versus B0 at common conventions.
  S  Sensitivity: Rust-shaped fixed two-level schedule (fold 8 then 16) at growing N -> linear terminal.

Conventions used in parts B/C/S (E00 section 7.2): F = GF(2^128); unique-decoding radius
delta_i = floor((M_i - K_i)/2)/M_i (relUDR); queries t_i = least t with (1-delta_i)^t <= 2^-lam_q;
MCA term per fold/line challenge M_i/|F| (no column factor; U-E4); sumcheck fold rounds degree 2;
front-end ledger as in G03 SPEC 9.5.  These are illustrative design numbers for the gate, not frozen
parameters: G03/V04 must re-derive whatever is finally frozen.
"""
from fractions import Fraction as Fr
import math

FIELD = 2 ** 128


def clog2(n):
    k = 0
    while (1 << k) < n:
        k += 1
    return k


def lg(x):
    x = Fr(x)
    if x == 0:
        return float("-inf")
    return math.log2(x.numerator) - math.log2(x.denominator)


def ud_delta(M, K):
    """relUDR radius (d-1)/(2M) rounded down to an integer number of positions; d = M-K+1."""
    return Fr((M - K) // 2, M)


def min_queries(delta, lam):
    """Least t with (1-delta)^t <= 2^-lam (exact)."""
    target = Fr(1, 2 ** lam)
    base = 1 - delta
    # start from the float estimate, then fix exactly
    t = max(1, int(lam / -math.log2(float(base))) - 2)
    while base ** t > target:
        t += 1
    while t > 1 and base ** (t - 1) <= target:
        t -= 1
    return t


def pad_fixpoint(base, rate_inv, lam):
    """Least kappa with t(kappa) <= kappa, where the code has ell = base + kappa message cells (pad-first),
    block length M = 2^ceil(log2(rate_inv*ell)), relUDR radius and t = min_queries.  Deterministic rule
    used for every padded code below (kappa >= t is the ZK read budget, G02 review C1)."""
    kappa = max(1, lam // 2)
    while True:
        ell = base + kappa
        M = 2 ** clog2(rate_inv * ell)
        delta = ud_delta(M, ell)
        t = min_queries(delta, lam)
        if t <= kappa:
            return kappa, t, ell, M, delta
        kappa += 1


# ---------------------------------------------------------------------------------------------
# Part R: rust/bizook Layout (mirrors src/protocol.rs Layout::new, sections(); merkle.rs path_len)
# ---------------------------------------------------------------------------------------------
CAP = 7
WCOLS, COLS1, ROUNDS0, ROUNDS1, MAX_PAD = 8, 16, 3, 4, 256


def rust_queries(sec, length, log):
    rate = length / float(1 << log)
    return math.ceil(sec / -math.log2((1.0 + rate) / 2.0)) + 1


def rust_layout(n, general, squares_from_triples, members, sec=110):
    chain_base = n
    gen_base = chain_base + 15 * members
    sq_base = gen_base + 2 * general
    used = sq_base + 2
    l0 = -(-(-(-used // WCOLS)) // MAX_PAD) * MAX_PAD
    d0 = clog2(4 * (l0 + MAX_PAD))
    p0 = rust_queries(sec, l0 + MAX_PAD, d0) + 8
    m0 = l0 + p0
    l1 = -(-m0 // COLS1)
    d1 = clog2(8 * l1)
    t0 = rust_queries(sec, m0, d0)
    t1 = rust_queries(sec, l1, d1)
    path_len = lambda d: 32 * (d - min(CAP, d))
    cap_bytes = lambda d: 32 << min(CAP, d)
    sections = [
        ("magic", 4),
        ("product responses", 16 * (1 + general)),
        ("mask inner product", 16),
        ("stage-0 sumcheck", 32 * ROUNDS0),
        ("stage-1 root", 32),
        ("stage-0 cap", cap_bytes(d0)),
        ("stage-0 queries", t0 * (2 * WCOLS * 16 + path_len(d0))),
        ("stage-1 sumcheck", 32 * ROUNDS1),
        ("final vector", 16 * l1),
        ("stage-1 cap", cap_bytes(d1)),
        ("stage-1 queries", t1 * (COLS1 * 16 + path_len(d1))),
    ]
    squares = squares_from_triples + 16 * members
    # Field cells the verifier reads if the proof is viewed as an IOP (Merkle hashes excluded);
    # repeated row indices (with replacement) can only lower the distinct count.
    cells = (1 + general) + 1 + 2 * ROUNDS0 + t0 * 2 * WCOLS + 2 * ROUNDS1 + l1 + t1 * COLS1
    # Public-coin phases: (t,mu) | z->eta | c_r->lambda | 3 x sc0->g | root1->q0 | open0->zeta |
    #                     4 x sc1->g' | v2->q1
    phases = 1 + 1 + 1 + ROUNDS0 + 1 + 1 + ROUNDS1 + 1
    return dict(used=used, l0=l0, p0=p0, m0=m0, d0=d0, t0=t0, l1=l1, d1=d1, t1=t1,
                rate0=m0 / 2 ** d0, rate1=l1 / 2 ** d1, sections=sections,
                bytes=sum(s[1] for s in sections), cells=cells, phases=phases,
                squares=squares, relations=3 + 2 * general,
                q0bits=-t0 * math.log2((1 + m0 / 2 ** d0) / 2),
                q1bits=-t1 * math.log2((1 + l1 / 2 ** d1) / 2))


def part_r():
    print("=" * 100)
    print("PART R: rust/bizook (bizook3) layout recomputed from protocol.rs formulas")
    L = rust_layout(n=80724, general=18, squares_from_triples=120, members=64, sec=110)
    expect = dict(used=81722, l0=10240, p0=150, m0=10390, d0=16, t0=141, l1=650, d1=13, t1=125,
                  bytes=151876)
    for k, v in expect.items():
        ok = L[k] == v
        print("  %-6s computed=%-8s DESIGN.md/bench=%-8s %s" % (k, L[k], v, "OK" if ok else "MISMATCH"))
    print("  rate0=%.5f (DESIGN 0.15854)  rate1=%.5f (DESIGN 0.07935)" % (L["rate0"], L["rate1"]))
    print("  query-round bits: stage0 %.2f (DESIGN 111.06), stage1 %.2f (DESIGN 111.23)"
          % (L["q0bits"], L["q1bits"]))
    print("  squarings batched=%d (DESIGN 1,144)  relations=%d (DESIGN 39)" % (L["squares"], L["relations"]))
    print("  sections (bytes):")
    for name, b in L["sections"]:
        print("    %-22s %8d" % (name, b))
    print("  TOTAL bytes %d" % L["bytes"])
    print("  IOP view of this proof: field cells read by the verifier (excl. Merkle) <= %d" % L["cells"])
    print("    = 19 product responses + 1 c_r + 6 + t0*16 (%d) + 8 + v2 (%d) + t1*16 (%d)"
          % (L["t0"] * 16, L["l1"], L["t1"] * 16))
    print("  public-coin phases (prover message -> challenge) = %d" % L["phases"])
    print("  terminal v2 length l1 = ceil((L0+P0)/16) = %d cells ~ used/%.1f (linear in n, fold 8*16=128)"
          % (L["l1"], L["used"] / L["l1"]))
    return L


# ---------------------------------------------------------------------------------------------
# Part B: B0 (G03 SPEC) cost formulas
# ---------------------------------------------------------------------------------------------
def b0(p, q, kappa1, t1, kappa2, t2, d1, d2, delta1=None, delta2=None):
    ell = clog2(p + q)
    K1 = kappa1 + q + 3 * ell + 1
    K2 = kappa2 + 4
    n1, n2 = 2 ** d1, 2 ** d2
    L_tot = 2 * n1 + 2 * n2 + K1 + K2 + 3 * ell + 4
    Q_tot = t1 + 1 + 3 * ell + t2 + 2 + (1 + t1 + t2) + K1 + K2
    E_tot = 1 + 3 * ell + 2 + 1 + K1 + K2  # strings/cells read in full (mu~, rounds, T,U, mu', u1, u2)
    rounds = ell + 6
    enc = 2 * (n1 // 2) * clog2(K1) + 2 * (n2 // 2) * clog2(K2)  # W1,G1,W2,G2 butterflies (mults)
    # proof-dependent verifier mults: <u,sigma> + per-query Enc(u)(s) (basis vector + dot, 2K each),
    # or one re-encoding, whichever is cheaper
    vproof = K1 + min(2 * t1 * K1, (n1 // 2) * clog2(K1)) + K2 + min(2 * t2 * K2, (n2 // 2) * clog2(K2)) + 3 * ell
    res = dict(ell=ell, K1=K1, K2=K2, n1=n1, n2=n2, L=L_tot, Q=Q_tot, E=E_tot, R=rounds, enc=enc,
               vproof=vproof, t1=t1, t2=t2)
    if delta1 is not None:
        kap = [Fr(ell, FIELD), Fr(1, FIELD)] + [Fr(3, FIELD)] * ell + [Fr(2, FIELD), Fr(2, FIELD),
               Fr(1 + n1 + n2, FIELD), max((1 - delta1) ** t1, (1 - delta2) ** t2)]
        res["sum"] = sum(kap)
    return res


def part_b():
    print("=" * 100)
    print("PART B: B0 formulas (G03 SPEC 6.3/8.3) -- regression against G03 Profile M rows")
    for (p, q, Lexp, Qexp) in [(1001, 1046576, 9439921, 1048241), (2 ** 20, 2 ** 20, 17830535, 1050247)]:
        K1 = 256 + q + 3 * clog2(p + q) + 1
        r = b0(p, q, 256, 256, 256, 256, clog2(4 * K1), 11)
        print("  (p,q)=(%d,%d): proof cells %d (G03 %d) %s ; max reads %d (G03 %d) %s"
              % (p, q, r["L"], Lexp, "OK" if r["L"] == Lexp else "MISMATCH",
                 r["Q"], Qexp, "OK" if r["Q"] == Qexp else "MISMATCH"))


def b0_profile(p, q, rate_inv=4, lam_q=101):
    """B0 at the common E00 convention (relUDR radius, kappa = t)."""
    ell = clog2(p + q)
    kap1, t1, K1, n1, delta1 = pad_fixpoint(q + 3 * ell + 1, rate_inv, lam_q)
    kap2, t2, K2, n2, delta2 = pad_fixpoint(4, rate_inv, lam_q)
    return b0(p, q, kap1, t1, kap2, t2, clog2(n1), clog2(n2), delta1, delta2)


# ---------------------------------------------------------------------------------------------
# Part C: CS-route (B0 front-end + full-mask level 0 + code-switching levels + clear terminal)
# ---------------------------------------------------------------------------------------------
def cs_route(p, q, k0, k, Tmax, rate_inv=4, lam_q=101, max_levels=None):
    """Level 0: c0 = 2^k0 witness columns (+ c0 full-mask columns, same oracle Pi_1), per-column pads
    kappa0 = t0 (pad-first).  Levels i>=1: fold 2^k columns, no pads (functions of the uniform masked
    vector).  Stop at the first level r with ell_r <= Tmax (or after max_levels).  Terminal: folded
    vector of length T = ell_r sent in the clear.  W2 (aux, 4 cells) keeps a B0-style blinded mini
    terminal sharing the lambda'/query rounds (no extra rounds)."""
    ell = clog2(p + q)
    s0 = q + 3 * ell + 1
    c0 = 2 ** k0
    kappa0, t0, l0, M0, d0 = pad_fixpoint(-(-s0 // c0), rate_inv, lam_q)
    levels = [dict(i=0, c=c0, k=k0, ell=l0, M=M0, delta=d0, t=t0, w=2 * c0)]
    while levels[-1]["ell"] > Tmax and (max_levels is None or len(levels) < max_levels):
        prev = levels[-1]
        c = 2 ** k
        li = -(-prev["ell"] // c)
        Mi = 2 ** clog2(rate_inv * li)
        di = ud_delta(Mi, li)
        ti = min_queries(di, lam_q)
        levels.append(dict(i=len(levels), c=c, k=k, ell=li, M=Mi, delta=di, t=ti, w=c))
    r = len(levels) - 1
    T = levels[-1]["ell"]
    # W2 mini terminal (B0-style)
    kap2, t2, K2, n2, delta2 = pad_fixpoint(4, rate_inv, lam_q)
    K = sum(L["k"] for L in levels)
    Q_front = 1 + 3 * ell + 2
    # one aggregate cell (c_r + <g2,sigma2>, cf. B0's single mu'); W2 mini terminal: W2,G2 at S2, u2 in full
    Q = (Q_front + 1 + sum(2 * L["k"] + L["t"] * L["w"] for L in levels) + T
         + (2 * t2 + K2))
    E = Q_front + 1 + 2 * K + T + K2
    Ltot = (2 * c0 * levels[0]["M"] + Q_front + n2 + 1 + 2 * K
            + sum(L["c"] * L["M"] for L in levels[1:]) + T + n2 + K2)
    rounds = ell + 6 + r + K
    # error ledger (exact): front (G03 SPEC 9.5 shape, gamma replaced by lambda'), levels, terminal
    kap = [Fr(ell, FIELD), Fr(1, FIELD)] + [Fr(3, FIELD)] * ell + [Fr(2, FIELD), Fr(2, FIELD)]
    kap.append(Fr(levels[0]["M"] + 1 + n2 + 1, FIELD))          # lambda': MCA line (R,W) + c_r + W2 blinder
    for L in levels:
        kap += [Fr(2 + L["M"], FIELD)] * L["k"]                  # fold rounds: degree-2 + MCA
        if L["i"] < r:
            kap.append(Fr(1, FIELD) + (1 - L["delta"]) ** L["t"])   # commit next level -> (queries, zeta)
    kap.append((1 - levels[-1]["delta"]) ** levels[-1]["t"] + (1 - delta2) ** t2)  # terminal queries
    # prover encoding mults (LCH14 butterflies: (M/2)*ceil(log2 ell) per column)
    enc = (2 * c0 * (levels[0]["M"] // 2) * clog2(levels[0]["ell"])
           + sum(L["c"] * (L["M"] // 2) * clog2(L["ell"]) for L in levels[1:])
           + 2 * (n2 // 2) * clog2(K2))
    # proof-dependent verifier mults (tensor-factored code-switch forms, E00 section 4.5)
    vproof = (sum(L["t"] * (2 * L["w"] + 2 * clog2(L["M"])) for L in levels)
              + 2 * T * (1 + sum(L["t"] for L in levels)) + 2 * (K + ell)
              + K2 + 2 * t2 * K2)
    return dict(ell=ell, s0=s0, levels=levels, r=r, T=T, K=K, Q=Q, E=E, L=Ltot, R=rounds,
                sum=sum(kap), max=max(kap), enc=enc, vproof=vproof, t2=t2, K2=K2, n2=n2)


def cs_budgeted(p, q, k0, k, Tmax, budget_bits=100, max_levels=None):
    """Least uniform per-query-round target lam_q >= 101 such that sum kappa <= 2^-budget_bits."""
    for lam_q in range(101, 140):
        c = cs_route(p, q, k0, k, Tmax, lam_q=lam_q, max_levels=max_levels)
        if c["sum"] <= Fr(1, 2 ** budget_bits):
            c["lam_q"] = lam_q
            return c
    raise RuntimeError("budget not reachable")


def show_cs(name, c):
    print("  %s: r=%d levels, K=sum k_i=%d, terminal T=%d, rounds=%d, per-round query target 2^-%d"
          % (name, c["r"], c["K"], c["T"], c["R"], c.get("lam_q", 0)))
    for L in c["levels"]:
        print("    level %d: cols 2^%d, ell=%d, M=2^%d (rate %.4f), delta=%.4f, t=%d, row width %d"
              % (L["i"], L["k"], L["ell"], clog2(L["M"]), L["ell"] / L["M"], float(L["delta"]), L["t"], L["w"]))
    print("    W2 mini-terminal: K2=%d n2=%d t2=%d" % (c["K2"], c["n2"], c["t2"]))
    print("    proof cells L=%d (2^%.2f)  reads Q=%d  full-read cells E=%d  sum kappa=2^%.2f  max=2^%.2f"
          % (c["L"], math.log2(c["L"]), c["Q"], c["E"], lg(c["sum"]), lg(c["max"])))
    print("    prover encode mults ~%.3g   proof-dependent verifier mults ~%.3g" % (c["enc"], c["vproof"]))


def part_c():
    print("=" * 100)
    print("PART C: CS-route vs B0, common convention (rate <= 1/4 per code, relUDR radius, kappa = t, MCA M/|F|")
    print("        per challenge; per-query-round target: B0 2^-101, CS least >= 101 with sum kappa <= 2^-100).")
    print("        Illustrative only.  n_x = 64 public inputs.")
    rows = []
    for e in (16, 20, 24):
        p, q = 64, 2 ** e - 64
        b = b0_profile(p, q)
        c = cs_budgeted(p, q, k0=4, k=4, Tmax=512)
        print("-" * 100)
        print(" N = 2^%d (p=%d, q=%d, k=%d)" % (e, p, q, b["ell"]))
        print("  B0: n1=2^%d K1=%d t1=%d | proof cells L=%d (2^%.2f) reads Q=%d full-read E=%d rounds=%d sum=2^%.2f"
              % (clog2(b["n1"]), b["K1"], b["t1"], b["L"], math.log2(b["L"]), b["Q"], b["E"], b["R"], lg(b["sum"])))
        print("      prover encode mults ~%.3g   proof-dependent verifier mults ~%.3g" % (b["enc"], b["vproof"]))
        show_cs("CS(k0=4,k=4,Tmax=512)", c)
        ratio = b["Q"] / c["Q"]
        print("  read ratio B0/CS = %.1f   full-read ratio = %.1f   proof-cell ratio CS/B0 = %.3f   "
              "verifier proof-work ratio B0/CS = %.1f"
              % (ratio, b["E"] / c["E"], c["L"] / b["L"], b["vproof"] / c["vproof"]))
        rows.append((e, b, c, ratio))
    print("-" * 100)
    print("  E00 FC-11 check (proposed): for N >= 2^20, Q(CS) <= Q(B0)/32 and T <= 512 and sum kappa <= 2^-100:")
    for (e, b, c, ratio) in rows:
        ok = (e < 20 or ratio >= 32) and c["T"] <= 512 and c["sum"] <= Fr(1, 2 ** 100)
        print("    N=2^%d: ratio %.1f, T=%d, sum=2^%.2f -> %s" % (e, ratio, c["T"], lg(c["sum"]),
              "meets" if ok else "FAILS"))


def part_u():
    print("=" * 100)
    print("PART U: unified formulas -- B0 is the CS family at (k0 = 0, r = 0, omega = 1, T = K1)")
    for e in (16, 20, 24):
        p, q = 64, 2 ** e - 64
        b = b0_profile(p, q)
        c = cs_route(p, q, k0=0, k=4, Tmax=10 ** 12, lam_q=101, max_levels=1)
        same = (b["Q"], b["E"], b["L"], b["R"]) == (c["Q"], c["E"], c["L"], c["R"]) and c["T"] == b["K1"]
        print("  N=2^%d: B0 (Q,E,L,R)=(%d,%d,%d,%d)  CS(k0=0,r=0)=(%d,%d,%d,%d)  T=%d=K1 -> %s"
              % (e, b["Q"], b["E"], b["L"], b["R"], c["Q"], c["E"], c["L"], c["R"], c["T"],
                 "IDENTICAL" if same else "DIFFERENT"))


def part_s():
    print("=" * 100)
    print("PART S: Rust-shaped fixed schedule (level0 fold 2^3 + full mask, one switch fold 2^4, clear")
    print("        terminal) at growing N: terminal grows linearly (~ s0/128); r must grow for FC-3.")
    for e in (16, 17, 20, 24):
        p, q = 64, 2 ** e - 64
        c = cs_budgeted(p, q, k0=3, k=4, Tmax=1, max_levels=2)
        b = b0_profile(p, q)
        print("  N=2^%d: T=%d (s0/T=%.1f)  Q=%d  E=%d  Q(B0)/Q=%.1f  sum=2^%.2f (lam_q=%d)"
              % (e, c["T"], c["s0"] / c["T"], c["Q"], c["E"], b["Q"] / c["Q"], lg(c["sum"]), c["lam_q"]))


if __name__ == "__main__":
    part_r()
    part_b()
    part_u()
    part_c()
    part_s()
    print("=" * 100)
    print("END (paper calculations; V04/B01 must re-derive frozen profiles exactly)")
