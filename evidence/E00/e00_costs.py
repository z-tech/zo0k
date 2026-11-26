#!/usr/bin/env python3
"""E00 v2 cost tables -- ILLUSTRATIVE PAPER CALCULATIONS ONLY (not Lean, not measurements, not proofs).

Run:  python3 -I evidence/E00/e00_costs.py > evidence/E00/e00_costs.out

Stdlib only, deterministic.  Counts are exact integers; error terms are exact Fractions; floats are used
only to print log2 values and, in part R, to mirror the Rust f64 query formula.

Every CS-route number below evaluates a knowledge-error ledger whose recursive rows are UNPROVED
(SPEC v2 section 19.1 T1a-T1d) and whose MCA term assumes interleaving factor 1 (ArkLib
mcaError_interleaved_eq plus the bridges of SPEC T2).  The primitive-cost clause also needs O1
(normalizers).  Nothing here is a compiled-size or wall-clock figure.

Parts
  R   rust/bizook (bizook3) layout and proof sections recomputed from protocol.rs/merkle.rs/code.rs.
  B   B0 cost formulas (SPEC v1/v2 B0 instance) -- regression against G03 Profile M rows.
  U   B0 is the CS family's degenerate point (m0 = 1, one stage, terminal = K1).
  C   Headline: CS-route on FC-7-compatible layouts (exact E-pow2 = SPEC Profile E' type; zero-padded
      E'zp type), SPEC v2 ledger, factor 1; plus the superseded v1 headline (layout 'none', NOT FC-7).
  X   Sensitivity: interleaved MCA column factor (U-E4).
  M   Admissible-N range over GF(2^128) at m0 = m_s = 16 (U-E7).
  V   Proof-dependent verifier work with and without the factored kernel (FC-7).
  F   FC-1 inequality check (v1 constant 2 versus v2 statement).
  S   Rust-shaped fixed two-stage schedule at growing N (linear terminal).

Conventions (E00 section 7): F = GF(2^128); unique-decoding radius delta = floor((n-K)/2)/n (relUDR);
rate <= 1/4 per code (n = 2^ceil(log2(4K))); pads: least kappa with t(kappa) <= kappa (SPEC g03_params
iterates kappa := t instead; reads differ by <= 39 cells, no verdict changes); queries t = least t with
(1-delta)^t <= 2^-lam_q; lam_q = least value >= 101 meeting sum kappa <= 2^-100.
"""
from fractions import Fraction as Fr
import math

FIELD = 2 ** 128
BUDGET = Fr(1, 2 ** 100)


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
    t = max(1, int(lam / -math.log2(float(base))) - 2)
    while base ** t > target:
        t += 1
    while t > 1 and base ** (t - 1) <= target:
        t -= 1
    return t


def pad_fixpoint(base, rate_inv, lam, pow2=False):
    """Least kappa with t(kappa) <= kappa, where the code has K = base + kappa message cells (pad-first;
    rounded up to a power of two if pow2), block length n = 2^ceil(log2(rate_inv*K)), relUDR radius and
    t = min_queries.  kappa >= t is the ZK read budget (G02 review C1)."""
    kappa = max(1, lam // 2)
    while True:
        K = base + kappa
        if pow2:
            K = 2 ** clog2(K)
        M = 2 ** clog2(rate_inv * K)
        delta = ud_delta(M, K)
        t = min_queries(delta, lam)
        if t <= kappa:
            return kappa, t, K, M, delta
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
    cells = (1 + general) + 1 + 2 * ROUNDS0 + t0 * 2 * WCOLS + 2 * ROUNDS1 + l1 + t1 * COLS1
    # Fiat-Shamir challenge phases in verify_inner: (t,mu) | z->eta | c_r->lambda | 3 x sc0->g |
    # root1->q0 | open0->zeta | 4 x sc1->g' | v2->q1.  As an ideal IOP, q0 and zeta need no prover
    # message between them (the openings are oracle reads), so they merge into one round.
    fs_phases = 1 + 1 + 1 + ROUNDS0 + 1 + 1 + ROUNDS1 + 1
    iop_rounds = fs_phases - 1
    # accumulate_points (code.rs) multiplication count: lg = ceil_log2(m0); per touched block of 2^lg
    # cells, (lg - LOW) transposed-butterfly levels of 2^lg/2 mults; per point what() (2 mults per
    # level, LOW levels) + basis_values on 2^LOW cells (2^LOW - 1 mults).  Worst case: every block touched.
    LOW = 6
    lg0 = clog2(m0)
    blocks = (1 << d0) >> lg0
    acc_mults = min(blocks, t0) * (lg0 - LOW) * ((1 << lg0) // 2) + t0 * (2 * LOW + (1 << LOW) - 1)
    return dict(used=used, l0=l0, p0=p0, m0=m0, d0=d0, t0=t0, l1=l1, d1=d1, t1=t1,
                rate0=m0 / 2 ** d0, rate1=l1 / 2 ** d1, sections=sections,
                bytes=sum(s[1] for s in sections), cells=cells, fs_phases=fs_phases,
                iop_rounds=iop_rounds, squares=squares, relations=3 + 2 * general,
                acc_mults=acc_mults, acc_v1=(1 << d0) // 2 * math.log2(m0),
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
    print("  Fiat-Shamir challenge phases = %d; ideal-IOP rounds = %d (q0 and zeta merge)"
          % (L["fs_phases"], L["iop_rounds"]))
    print("  accumulate_points mults (code.rs structure, worst case) = %d  [v1 estimate (D0/2)log2(m0) = %d]"
          % (L["acc_mults"], int(L["acc_v1"])))
    print("  terminal v2 length l1 = ceil((L0+P0)/16) = %d cells = used/%.1f = n/%.1f (fold 8*16=128)"
          % (L["l1"], L["used"] / L["l1"], 80724 / L["l1"]))
    return L


# ---------------------------------------------------------------------------------------------
# Part B: B0 cost formulas (G03 SPEC B0 instance)
# ---------------------------------------------------------------------------------------------
def b0(p, q, kappa1, t1, kappa2, t2, d1, d2, delta1=None, delta2=None):
    ell = clog2(p + q)
    K1 = kappa1 + q + 3 * ell + 1
    K2 = kappa2 + 4
    n1, n2 = 2 ** d1, 2 ** d2
    L_tot = 2 * n1 + 2 * n2 + K1 + K2 + 3 * ell + 4
    Q_tot = t1 + 1 + 3 * ell + t2 + 2 + (1 + t1 + t2) + K1 + K2
    E_tot = 1 + 3 * ell + 2 + 1 + K1 + K2
    rounds = ell + 6
    enc = 2 * (n1 // 2) * clog2(K1) + 2 * (n2 // 2) * clog2(K2)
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
    print("PART B: B0 formulas (G03 SPEC B0 instance) -- regression against G03 Profile M rows")
    for (p, q, Lexp, Qexp) in [(1001, 1046576, 9439921, 1048241), (2 ** 20, 2 ** 20, 17830535, 1050247)]:
        K1 = 256 + q + 3 * clog2(p + q) + 1
        r = b0(p, q, 256, 256, 256, 256, clog2(4 * K1), 11)
        print("  (p,q)=(%d,%d): proof cells %d (G03 %d) %s ; max reads %d (G03 %d) %s"
              % (p, q, r["L"], Lexp, "OK" if r["L"] == Lexp else "MISMATCH",
                 r["Q"], Qexp, "OK" if r["Q"] == Qexp else "MISMATCH"))


def b0_profile(p, q, rate_inv=4, lam_q=101):
    """B0 at the common E00 convention (relUDR radius, least pads)."""
    ell = clog2(p + q)
    kap1, t1, K1, n1, delta1 = pad_fixpoint(q + 3 * ell + 1, rate_inv, lam_q)
    kap2, t2, K2, n2, delta2 = pad_fixpoint(4, rate_inv, lam_q)
    return b0(p, q, kap1, t1, kap2, t2, clog2(n1), clog2(n2), delta1, delta2)


# ---------------------------------------------------------------------------------------------
# CS-route = SPEC v2 family B[Sigma] (full mask; W2 mini terminal; u2 in the first post-gamma string)
# ---------------------------------------------------------------------------------------------
def cs_route(p, q, k0, k, Tmax, rate_inv=4, lam_q=101, max_levels=None,
             layout="none", ledger="e00", colfactor=None):
    """Stage 0: m0 = 2^k0 columns of K0 = (message chunk + kappa0 pads [+ zero slack]) coefficients,
    full blinder G1 beside W1 (read width 2*m0).  Stages s >= 1: m_s = 2^k columns, no pads.  Stop at the
    first stage with column dimension K_s <= Tmax; terminal N_S = that K_s.
      layout 'none'  : K_s = ceil(K_{s-1}/m_s)                       (v1 headline; NOT FC-7)
      layout 'zp'    : K_s = 2^ceil(log2 ceil(K_{s-1}/m_s))           (E'zp type: zero-padded 0->1 reshape)
      layout 'exact' : K0 a power of two (zero slack), K_s = K_{s-1}/m_s  (E' type: exact E-pow2)
      ledger 'e00'   : line (n0+n2+2)/|F|, terminal SUM                (v1 conservative ledger)
      ledger 'spec'  : line (1+n0+n2)/|F|, terminal MAX                (SPEC v2 section 8.5)
      colfactor None : interleaving factor 1 (ArkLib mcaError_interleaved_eq)
      colfactor 'spec': fold round j of stage s on C_s^{m_s/2^j} (post-fold width), line factor m0
      colfactor 'e00' : fold round j on C_s^{m_s/2^(j-1)} (v1 section 4.3 index), line factor m0
    Defaults reproduce the v1 cs_route exactly (another worker imports cs_budgeted)."""
    ell = clog2(p + q)
    s0 = q + 3 * ell + 1
    c0 = 2 ** k0
    kappa0, t0, l0, M0, d0 = pad_fixpoint(-(-s0 // c0), rate_inv, lam_q, pow2=(layout == "exact"))
    levels = [dict(i=0, c=c0, k=k0, ell=l0, M=M0, delta=d0, t=t0, w=2 * c0, kappa=kappa0)]
    while levels[-1]["ell"] > Tmax and (max_levels is None or len(levels) < max_levels):
        prev = levels[-1]
        c = 2 ** k
        if layout == "exact":
            li = prev["ell"] // c
        elif layout == "zp":
            li = 2 ** clog2(-(-prev["ell"] // c))
        else:
            li = -(-prev["ell"] // c)
        Mi = 2 ** clog2(rate_inv * li)
        di = ud_delta(Mi, li)
        ti = min_queries(di, lam_q)
        levels.append(dict(i=len(levels), c=c, k=k, ell=li, M=Mi, delta=di, t=ti, w=c, kappa=0))
    r = len(levels) - 1
    T = levels[-1]["ell"]
    kap2, t2, K2, n2, delta2 = pad_fixpoint(4, rate_inv, lam_q)
    K = sum(L["k"] for L in levels)
    Q_front = 1 + 3 * ell + 2
    Q = (Q_front + 1 + sum(2 * L["k"] + L["t"] * L["w"] for L in levels) + T + (2 * t2 + K2))
    E = Q_front + 1 + 2 * K + T + K2
    Ltot = (2 * c0 * levels[0]["M"] + Q_front + n2 + 1 + 2 * K
            + sum(L["c"] * L["M"] for L in levels[1:]) + T + n2 + K2)
    rounds = ell + 6 + r + K
    # ---- ledger (exact rationals) ----
    line_f = c0 if colfactor else 1
    front = [Fr(ell, FIELD), Fr(1, FIELD)] + [Fr(3, FIELD)] * ell + [Fr(2, FIELD), Fr(2, FIELD)]
    if ledger == "spec":
        line = Fr(1 + line_f * levels[0]["M"] + n2, FIELD)
    else:
        line = Fr(line_f * levels[0]["M"] + 1 + n2 + 1, FIELD)
    nonq = list(front) + [line]          # terms not controlled by the query target
    mca = Fr(line_f * levels[0]["M"], FIELD)  # MCA mass of the W1/G1 line and all fold rounds
    qterms = []
    for L in levels:
        for j in range(1, L["k"] + 1):
            if colfactor == "spec":
                f = L["c"] // 2 ** j
            elif colfactor == "e00":
                f = L["c"] // 2 ** (j - 1)
            else:
                f = 1
            nonq.append(Fr(2 + f * L["M"], FIELD))
            mca += Fr(f * L["M"], FIELD)
        if L["i"] < r:
            nonq.append(Fr(1, FIELD))
            qterms.append((1 - L["delta"]) ** L["t"])
    term_last = (1 - levels[-1]["delta"]) ** levels[-1]["t"]
    term_w2 = (1 - delta2) ** t2
    if ledger == "spec":
        qterms.append(max(term_last, term_w2))
    else:
        qterms.append(term_last + term_w2)
    nonq_sum = sum(nonq)
    total = nonq_sum + sum(qterms)
    enc = (2 * c0 * (levels[0]["M"] // 2) * clog2(levels[0]["ell"])
           + sum(L["c"] * (L["M"] // 2) * clog2(L["ell"]) for L in levels[1:])
           + 2 * (n2 // 2) * clog2(K2))
    # proof-dependent verifier mults with the factored kernel (FC-7 / section 4.5)
    vproof = (sum(L["t"] * (2 * L["w"] + 2 * clog2(L["M"])) for L in levels)
              + 2 * T * (1 + sum(L["t"] for L in levels)) + 2 * (K + ell)
              + K2 + 2 * t2 * K2)
    # ... and with a materialized kernel (no shortcut): each switch builds k-hat of length K_s
    # (t_s point evaluations or one transposed transform) and the stage-(s+1) folds touch it.
    vdense = (sum(L["t"] * (2 * L["w"] + 2 * clog2(L["M"])) for L in levels)
              + sum(min(2 * L["t"] * L["ell"], (L["M"] // 2) * clog2(L["ell"])) + 2 * L["ell"]
                    for L in levels[:-1])
              + 2 * T * (1 + levels[-1]["t"]) + 2 * (K + ell) + K2 + 2 * t2 * K2)
    pow2_ok = all(L["ell"] & (L["ell"] - 1) == 0 for L in levels[1:])
    return dict(ell=ell, s0=s0, levels=levels, r=r, T=T, K=K, Q=Q, E=E, L=Ltot, R=rounds,
                sum=total, nonq=nonq_sum, mca=mca, max=max(nonq + qterms), enc=enc, vproof=vproof,
                vdense=vdense, t2=t2, K2=K2, n2=n2, pow2=pow2_ok, layout=layout)


def cs_budgeted(p, q, k0, k, Tmax, budget_bits=100, max_levels=None, lam_max=200, **kw):
    """Least uniform per-query-round target lam_q >= 101 with sum kappa <= 2^-budget_bits.
    Returns None if the non-query terms alone exceed the budget (infeasible for every lam_q)."""
    budget = Fr(1, 2 ** budget_bits)
    for lam_q in range(101, lam_max + 1):
        c = cs_route(p, q, k0, k, Tmax, lam_q=lam_q, max_levels=max_levels, **kw)
        if c["nonq"] > budget:
            c["lam_q"] = None
            c["infeasible"] = True
            return c
        if c["sum"] <= budget:
            c["lam_q"] = lam_q
            c["infeasible"] = False
            return c
    raise RuntimeError("budget not reached up to lam_q = %d" % lam_max)


def stages(c):
    return " ".join("(%d,2^%d,%d)" % (L["ell"], clog2(L["M"]), L["t"]) for L in c["levels"])


def row(name, c, bq=None):
    if c.get("infeasible"):
        return "  %-34s INFEASIBLE: non-query terms alone 2^%.2f > 2^-100 (MCA 2^%.2f); no lam_q helps" % (
            name, lg(c["nonq"]), lg(c["mca"]))
    s = ("  %-34s S=%d R=%d Q=%6d E=%4d T=%4d L=%10d sum=2^%.2f (MCA 2^%.2f) lam_q=%d pow2>=1:%s  %s"
         % (name, c["r"] + 1, c["R"], c["Q"], c["E"], c["T"], c["L"], lg(c["sum"]), lg(c["mca"]),
            c["lam_q"], "yes" if c["pow2"] else "NO", stages(c)))
    if bq is not None:
        s += "  ratio=%.1f" % (bq / c["Q"])
    return s


def part_u():
    print("=" * 100)
    print("PART U: unified formulas -- B0 is the CS family at (m0 = 1, one stage, terminal = K1)")
    for e in (16, 20, 24):
        p, q = 64, 2 ** e - 64
        b = b0_profile(p, q)
        c = cs_route(p, q, k0=0, k=4, Tmax=10 ** 12, lam_q=101, max_levels=1)
        same = (b["Q"], b["E"], b["L"], b["R"]) == (c["Q"], c["E"], c["L"], c["R"]) and c["T"] == b["K1"]
        print("  N=2^%d: B0 (Q,E,L,R)=(%d,%d,%d,%d)  CS(m0=1,S=1)=(%d,%d,%d,%d)  T=%d=K1 -> %s"
              % (e, b["Q"], b["E"], b["L"], b["R"], c["Q"], c["E"], c["L"], c["R"], c["T"],
                 "IDENTICAL" if same else "DIFFERENT"))


def b0_spec(p, q):
    """B0 under the same budgeted convention (least lam_q >= 101 with sum <= 2^-100)."""
    for lam_q in range(101, 140):
        b = b0_profile(p, q, lam_q=lam_q)
        if b["sum"] <= BUDGET:
            b["lam_q"] = lam_q
            return b
    raise RuntimeError


def part_c():
    print("=" * 100)
    print("PART C: ILLUSTRATIVE CS-route profiles (m0 = m_s = 16, stop at K <= 512, rate <= 1/4, relUDR,")
    print("        least pads, SPEC v2 ledger, interleaving factor 1).  Conditional on SPEC v2 T1a-T1d")
    print("        (unproved), T2 bridges (factor 1) and O1.  Ratios against B0 under the same convention.")
    for e in (16, 20, 24):
        p, q = 64, 2 ** e - 64
        b = b0_spec(p, q)
        print("-" * 100)
        print(" N = 2^%d (p=%d, q=%d, k=%d)   B0: K1=%d t1=%d Q=%d E=%d L=%d R=%d sum=2^%.2f (lam_q=%d)"
              % (e, p, q, b["ell"], b["K1"], b["t1"], b["Q"], b["E"], b["L"], b["R"], lg(b["sum"]), b["lam_q"]))
        ce = cs_budgeted(p, q, 4, 4, 512, layout="exact", ledger="spec")
        cz = cs_budgeted(p, q, 4, 4, 512, layout="zp", ledger="spec")
        ce0 = cs_budgeted(p, q, 4, 4, 512, layout="exact", ledger="e00")
        cn = cs_budgeted(p, q, 4, 4, 512)  # v1 headline (layout none, e00 ledger)
        print(row("exact E-pow2 (E' type) [FC-7]", ce, b["Q"]))
        print(row("zero-padded (E'zp type) [FC-7*]", cz, b["Q"]))
        print(row("exact, v1 E00 ledger (sum,+1)", ce0, b["Q"]))
        print(row("v1 headline: no pow2 [NOT FC-7]", cn, b["Q"]))
        print("   oracle length L-E: exact %d, B0 %d ; prover encode mults: exact %.3g, B0 %.3g"
              % (ce["L"] - ce["E"], b["L"] - b["E"], ce["enc"], b["enc"]))
        print("   level-0 reads 2*m0*t0 (exact) = %d of %d" % (2 * 16 * ce["levels"][0]["t"], ce["Q"]))
    print("  [FC-7*] the zero-padded 0->1 reshape needs the two-piece factored kernel (E00_review Part K;")
    print("          regression only), not SPEC v2's O(K_1)-per-query correction.")
    print("-" * 100)
    print("  Proposed FC-11 check (PROPOSAL thresholds: sum<=2^-100, T<=512, E<=1024, ratio>=32 from 2^20), exact layout:")
    for e in (16, 20, 24):
        p, q = 64, 2 ** e - 64
        b = b0_spec(p, q)
        c = cs_budgeted(p, q, 4, 4, 512, layout="exact", ledger="spec")
        ratio = b["Q"] / c["Q"]
        ok = (e < 20 or ratio >= 32) and c["T"] <= 512 and c["E"] <= 1024 and c["sum"] <= BUDGET
        print("    N=2^%d: ratio %.1f, T=%d, E=%d, sum=2^%.2f -> %s (conditional, see header)"
              % (e, ratio, c["T"], c["E"], lg(c["sum"]), "meets" if ok else "FAILS"))


def part_x():
    print("=" * 100)
    print("PART X: U-E4 sensitivity -- interleaved MCA column factor (lam_q re-optimised up to 200)")
    for (name, kw) in [("factor 1, exact", dict(layout="exact", ledger="spec")),
                       ("col factor (post-fold width), exact", dict(layout="exact", ledger="spec", colfactor="spec")),
                       ("col factor (post-fold width), none", dict(layout="none", ledger="spec", colfactor="spec")),
                       ("col factor (v1 pre-fold index), none", dict(layout="none", ledger="spec", colfactor="e00")),
                       ("col factor (v1 pre-fold index), exact", dict(layout="exact", ledger="spec", colfactor="e00"))]:
        print("  -- " + name)
        for e in (16, 20, 24):
            p, q = 64, 2 ** e - 64
            c = cs_budgeted(p, q, 4, 4, 512, **kw)
            print(row("N=2^%d" % e, c, b0_spec(p, q)["Q"]))
    print("  -- column-factor repairs at N = 2^24 (exact layout): wider m0 and/or rate <= 1/2")
    p, q = 64, 2 ** 24 - 64
    for k0 in (4, 5, 6):
        for ri in (4, 2):
            c = cs_budgeted(p, q, k0, 4, 512, rate_inv=ri, layout="exact", ledger="spec", colfactor="spec")
            print(row("m0=2^%d rate<=1/%d" % (k0, ri), c))


def part_m():
    print("=" * 100)
    print("PART M: admissible N over GF(2^128), m0 = m_s = 16, rate <= 1/4, factor 1, SPEC ledger (U-E7)")
    for layout in ("none", "exact"):
        for e in (24, 25, 26, 27):
            p, q = 64, 2 ** e - 64
            c = cs_budgeted(p, q, 4, 4, 512, layout=layout, ledger="spec")
            print(row("layout=%s N=2^%d (n0=2^%d)" % (layout, e, clog2(c["levels"][0]["M"])), c))
    print("  -- with a column factor (post-fold width), exact layout")
    for e in (24, 25):
        p, q = 64, 2 ** e - 64
        c = cs_budgeted(p, q, 4, 4, 512, layout="exact", ledger="spec", colfactor="spec")
        print(row("colfactor N=2^%d" % e, c))


def part_v():
    print("=" * 100)
    print("PART V: proof-dependent verifier mults (rough leading terms) with / without the factored kernel")
    for e in (16, 20, 24):
        p, q = 64, 2 ** e - 64
        b = b0_spec(p, q)
        cn = cs_budgeted(p, q, 4, 4, 512)
        ce = cs_budgeted(p, q, 4, 4, 512, layout="exact", ledger="spec")
        print("  N=2^%d: B0 %.3g | v1 layout: claimed (shortcut) %.3g (x%.1f), as laid out %.3g (x%.1f) | "
              "exact E-pow2 with shortcut %.3g (x%.1f)"
              % (e, b["vproof"], cn["vproof"], b["vproof"] / cn["vproof"], cn["vdense"], b["vproof"] / cn["vdense"],
                 ce["vproof"], b["vproof"] / ce["vproof"]))


def part_f():
    print("=" * 100)
    print("PART F: FC-1 level>=1 oracle term:  sum_{s>=1} m_s n_s  vs  v1 bound 2*S0/(m0*rho_min) (S0 = least")
    print("        level-0 size) and v2 bound 2*K0/rho_min (exact E-pow2) / 4*K0/rho_min (any layout),")
    print("        with K0 the ACTUAL level-0 column dimension and rho_min = min_{s>=1} K_s/n_s")
    for layout in ("none", "zp", "exact"):
        for e in (16, 20, 24):
            p, q = 64, 2 ** e - 64
            c = cs_budgeted(p, q, 4, 4, 512, layout=layout, ledger="spec")
            Ls = c["levels"]
            lhs = sum(L["c"] * L["M"] for L in Ls[1:])
            rho_min = min(Fr(L["ell"], L["M"]) for L in Ls[1:])
            S0_least = c["s0"] + 16 * Ls[0]["kappa"]
            v1 = 2 * Fr(S0_least, 16) / rho_min
            K0 = Ls[0]["ell"]
            v2a = 2 * K0 / rho_min
            v2b = 4 * K0 / rho_min
            print("  %-5s N=2^%d: lhs %9d | v1 rhs %9d %s | 2K0/rho %9d %s | 4K0/rho %9d %s"
                  % (layout, e, lhs, int(v1), "holds" if lhs <= v1 else "VIOLATED",
                     int(v2a), "holds" if lhs <= v2a else "VIOLATED",
                     int(v2b), "holds" if lhs <= v2b else "VIOLATED"))


def part_s():
    print("=" * 100)
    print("PART S: Rust-shaped fixed schedule (stage 0 fold 2^3 + full mask, one switch, fold 2^4, clear")
    print("        terminal) at growing N: terminal grows linearly (~ s0/128); S must grow for FC-3.")
    for e in (16, 17, 20, 24):
        p, q = 64, 2 ** e - 64
        c = cs_budgeted(p, q, 3, 4, 1, max_levels=2)
        b = b0_profile(p, q)
        print("  N=2^%d: T=%d (s0/T=%.1f)  Q=%d  E=%d  Q(B0)/Q=%.1f  sum=2^%.2f (lam_q=%d)"
              % (e, c["T"], c["s0"] / c["T"], c["Q"], c["E"], b["Q"] / c["Q"], lg(c["sum"]), c["lam_q"]))


def part_v1_regression():
    print("=" * 100)
    print("PART V1: v1 numbers still reproduce with default arguments (compatibility for importers)")
    want = {16: (6611, 461, 264), 20: (8610, 474, 257), 24: (10744, 494, 257)}
    for e, (Qw, Ew, Tw) in want.items():
        c = cs_budgeted(64, 2 ** e - 64, 4, 4, 512)
        print("  N=2^%d: Q=%d E=%d T=%d -> %s" % (e, c["Q"], c["E"], c["T"],
              "OK" if (c["Q"], c["E"], c["T"]) == (Qw, Ew, Tw) else "MISMATCH"))


if __name__ == "__main__":
    part_r()
    part_b()
    part_u()
    part_v1_regression()
    part_c()
    part_x()
    part_m()
    part_v()
    part_f()
    part_s()
    print("=" * 100)
    print("END (illustrative paper calculations under an unproved ledger; V04/B01 must re-derive frozen profiles)")
