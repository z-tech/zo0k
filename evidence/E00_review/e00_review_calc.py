#!/usr/bin/env python3
"""Independent recomputation for the E00 review (written under evidence/E00_review/ only).

PAPER CALCULATIONS ONLY.  Not Lean, not measurements, and not a proof of any error ledger: every error
total below is an exact rational evaluation of a ledger that is itself unproved for the recursive levels
(E00 U-E3/U-E4; SPEC v2 section 19.1 T1/T2).  Stdlib only, deterministic.

Run from the repository root:
    python3 -I evidence/E00_review/e00_review_calc.py > evidence/E00_review/e00_review_calc.out

The code below is written from the formulas in the reviewed documents (E00.md sections 4.1-4.5,
SPEC.md v2 sections 5.2, 7.1, 7.3, 8.5, 12.2, 13; G03_soundness/ANALYSIS.md section 2; rust/bizook
protocol.rs, merkle.rs, code.rs).  It does not import or copy evidence/E00/e00_costs.py or
evidence/G03/checks/g03_params.py; reproducing their printed numbers is the regression target.

Parts
  R  rust/bizook (crate bizook3) layout, proof bytes, IOP-view reads, Fiat-Shamir challenge phases,
     query bits, accumulate_points cost; high-precision check of the f64 query formula.
  F  Formula reconciliation: E00 section 4.4 closed forms  vs  SPEC v2 section 12.2 closed forms  vs  a
     message-by-message enumeration of the SPEC v2 round table / read list (5.2, 7.1) and of the E00 4.1
     omega layout.  Random parameter tuples + the profile points.
  P  Profiles under named conventions.  P1 reproduces e00_costs.out Part C/U; P2 reproduces g03_params.out
     PART E (Profiles E, E'zp, E'); P3 reproduces two G03_soundness B0 rows.
  S  Sensitivity of the 2^-100 totals: interleaving column factor (U-E4 fallback), z-lean radius
     3*delta*n < d (hypothetical interleaved lift), exact spot-check probabilities, terminal max vs sum,
     layout (no pow2 / zero-padded pow2 / exact pow2), and a search for repairs if a column factor applies.
  V  Proof-dependent verifier work (rough E00 4.4 leading terms) with and without the factored kernel.
  FC1 E00 FC-1's level>=1 oracle-length inequality on the three layouts.
  M  GF(2^128) admissible N at m0 = 16 (E00 U-E7: "M_0 <~ 2^24" vs "about 2^23").
  K  Toy-field check over GF(2^8): factored code-switch kernel with a TRUNCATED level-0 reshape (two-piece
     factored form) versus the dense kernel (E00 section 4.5 / FC-7; SPEC E-pow2).
"""
from fractions import Fraction as Fr
from decimal import Decimal, getcontext
import math
import random

FIELD = 2 ** 128


# ----------------------------------------------------------------------------------------------------
# helpers
# ----------------------------------------------------------------------------------------------------
def clog2(n):
    k = 0
    while (1 << k) < n:
        k += 1
    return k


def cdiv(a, b):
    return -(-a // b)


def lg(x):
    x = Fr(x)
    if x == 0:
        return float("-inf")
    return math.log2(x.numerator) - math.log2(x.denominator)


def hr(title):
    print("=" * 110)
    print(title)


# ----------------------------------------------------------------------------------------------------
# PART R: rust/bizook (bizook3)
# ----------------------------------------------------------------------------------------------------
WCOLS, COLS1, ROUNDS0, ROUNDS1, MAX_PAD, CAP, MAX_LOG, LOW = 8, 16, 3, 4, 256, 7, 26, 6


def rust_t(sec, length, log):
    """protocol.rs queries(): ceil(sec / -log2((1+rate)/2)) + 1 with f64 arithmetic."""
    rate = length / float(1 << log)
    return math.ceil(sec / -math.log2((1.0 + rate) / 2.0)) + 1


def rust_t_hp(sec, length, log):
    """The same quantity sec / -log2((1+rate)/2) at 80 significant digits (before ceil)."""
    getcontext().prec = 80
    rate = Decimal(length) / Decimal(1 << log)
    x = (Decimal(1) + rate) / Decimal(2)
    return Decimal(sec) / (-(x.ln() / Decimal(2).ln()))


def part_r():
    hr("PART R: rust/bizook (bizook3) recomputed from protocol.rs / merkle.rs / code.rs formulas")
    n, n_sq, n_gen, members, sec = 80724, 120, 18, 64, 110   # DESIGN.md full-size credential shape
    gen_base = n + 15 * members
    sq_base = gen_base + 2 * n_gen
    used = sq_base + 2
    l0 = cdiv(cdiv(used, WCOLS), MAX_PAD) * MAX_PAD
    d0 = clog2(4 * (l0 + MAX_PAD))
    p0 = rust_t(sec, l0 + MAX_PAD, d0) + 8
    assert p0 <= MAX_PAD and d0 <= MAX_LOG
    m0 = l0 + p0
    l1 = cdiv(m0, COLS1)
    d1 = clog2(8 * l1)
    t0 = rust_t(sec, m0, d0)
    t1 = rust_t(sec, l1, d1)
    caplog = lambda d: min(CAP, d)
    pathlen = lambda d: 32 * (d - caplog(d))
    sections = [("magic", 4), ("product responses", 16 * (1 + n_gen)), ("c_r", 16),
                ("stage-0 sumcheck", 32 * ROUNDS0), ("stage-1 root", 32), ("stage-0 cap", 32 << caplog(d0)),
                ("stage-0 queries", t0 * (2 * WCOLS * 16 + pathlen(d0))), ("stage-1 sumcheck", 32 * ROUNDS1),
                ("final vector v2", 16 * l1), ("stage-1 cap", 32 << caplog(d1)),
                ("stage-1 queries", t1 * (COLS1 * 16 + pathlen(d1)))]
    design = [4, 304, 16, 96, 32, 4096, 76704, 128, 10400, 4096, 56000]
    total = sum(b for _, b in sections)
    expect = dict(used=81722, l0=10240, p0=150, m0=10390, d0=16, t0=141, l1=650, d1=13, t1=125, bytes=151876)
    got = dict(used=used, l0=l0, p0=p0, m0=m0, d0=d0, t0=t0, l1=l1, d1=d1, t1=t1, bytes=total)
    for k in expect:
        print("  %-6s recomputed=%-8d DESIGN.md/bench=%-8d %s" % (k, got[k], expect[k],
              "OK" if got[k] == expect[k] else "MISMATCH"))
    print("  sections vs DESIGN.md table: %s" % ("OK" if [b for _, b in sections] == design else "MISMATCH"))
    for (name, b), dv in zip(sections, design):
        print("    %-20s %7d  (DESIGN %7d)" % (name, b, dv))
    # f64 boundary check: distance of the pre-ceil value from an integer
    for lab, (ln, lgd) in (("P0 (pad t at l0+256)", (l0 + MAX_PAD, d0)), ("t0", (m0, d0)), ("t1", (l1, d1))):
        v = rust_t_hp(sec, ln, lgd)
        frac = v - int(v)
        print("  f64 check %-20s exact value %.12f ; distance to integer %.3e -> ceil unambiguous: %s"
              % (lab, float(v), float(min(frac, 1 - frac)), min(frac, 1 - frac) > Decimal("1e-9")))
    rate0, rate1 = Fr(m0, 1 << d0), Fr(l1, 1 << d1)
    print("  rates %.5f / %.5f ; query-round bits %.2f / %.2f (DESIGN 111.06 / 111.23)"
          % (float(rate0), float(rate1), -t0 * math.log2((1 + float(rate0)) / 2),
             -t1 * math.log2((1 + float(rate1)) / 2)))
    print("  batched squarings %d (DESIGN 1,144) ; relations %d (DESIGN 39)" % (n_sq + 16 * members, 3 + 2 * n_gen))
    explicit = (1 + n_gen) + 1 + 2 * ROUNDS0 + 2 * ROUNDS1 + l1
    rows = t0 * 2 * WCOLS + t1 * COLS1
    print("  IOP view (Merkle data and roots excluded): explicit cells %d (19 z + c_r + 6 + 8 + v2 %d) ;"
          " row cells <= %d ; reads <= %d (E00: 4,940)" % (explicit, l1, rows, explicit + rows))
    # Fiat-Shamir challenge derivation points in verify_inner (one transcript state each):
    fs = (["initial state -> t, mu", "after z -> eta", "after c_r -> lambda"]
          + ["after sc0[%d] -> g0" % i for i in range(ROUNDS0)]
          + ["after root1 -> q0", "after open0 -> zeta"]
          + ["after sc1[%d] -> g1" % i for i in range(ROUNDS1)] + ["after v2 -> q1"])
    print("  Fiat-Shamir challenge phases in verify_inner: %d (E00: 13).  As an ideal IOP the q0 and zeta"
          " phases need no prover message in between, so the IOP round count is %d." % (len(fs), len(fs) - 1))
    # BD-3 compiled-size formula of E00 section 5.2
    bd3 = 4 + 16 * explicit + t0 * (16 * 2 * WCOLS + 32 * (d0 - 7)) + t1 * (16 * COLS1 + 32 * (d1 - 7)) \
        + 32 * (1 + 2 * (1 << CAP))
    print("  E00 BD-3 formula: %d bytes -> %s" % (bd3, "OK" if bd3 == total else "MISMATCH"))
    # code.rs accumulate_points multiplication count (worst case: every block of size 2^lg hit)
    lgm = clog2(m0)
    blocks = (1 << d0) >> lgm
    acc = min(t0, blocks) * ((1 << lgm) // 2) * (lgm - LOW) + t0 * (1 << LOW)
    print("  verifier accumulate_points (code.rs): <= %d mults (blocks hit %d of %d, levels %d..%d, + t0*2^6);"
          " E00 estimate (D0/2)*log2(m0) = %d" % (acc, min(t0, blocks), blocks, LOW, lgm,
                                                   int((1 << d0) / 2 * math.log2(m0))))
    print("  terminal v2: %d cells = used/%.1f = n/%.1f (fold 2^3 * 2^4 = 128 per committed cell)"
          % (l1, used / l1, n / l1))


# ----------------------------------------------------------------------------------------------------
# PART F: formula reconciliation
# ----------------------------------------------------------------------------------------------------
def e00_closed(l, lev, w2, omega=1):
    """E00 section 4.4.  lev[i] = dict(mu, m, K, n, t): k_i = mu, c_i = m, ell_i = K, M_i = n."""
    K = sum(L["mu"] for L in lev)
    r = len(lev) - 1
    T = lev[-1]["K"]
    w = [(1 + omega) * lev[0]["m"]] + [L["m"] for L in lev[1:]]
    Ltot = ((1 + omega) * lev[0]["m"] * lev[0]["n"] + sum(L["m"] * L["n"] for L in lev[1:])
            + 2 * w2["n"] + w2["K"] + T + 2 * K + 3 * l + 4)
    Q = 3 * l + 4 + sum(2 * L["mu"] + L["t"] * wi for L, wi in zip(lev, w)) + T + 2 * w2["t"] + w2["K"]
    E = 3 * l + 4 + 2 * K + T + w2["K"]
    R = l + K + r + 6
    return Ltot, Q, E, R


def spec_closed(l, st, w2):
    """SPEC v2 section 12.2 (and g03_params explicit-cell formula)."""
    S = len(st)
    sm = sum(s["mu"] for s in st)
    NS = st[-1]["K"]
    Pi = (2 * st[0]["m"] * st[0]["n"] + 2 * w2["n"] + 3 * l + 4 + w2["K"] + 2 * sm
          + sum(s["m"] * s["n"] for s in st[1:]) + NS)
    Q = 4 + 3 * l + w2["K"] + 2 * sm + NS + 2 * st[0]["m"] * st[0]["t"] + sum(s["m"] * s["t"] for s in st[1:]) \
        + 2 * w2["t"]
    rounds = l + 5 + sum(s["mu"] + 1 for s in st)
    E = 3 * l + 4 + 2 * sm + NS + w2["K"]
    return Pi, Q, E, rounds


def spec_enumerate(l, st, w2):
    """Message-by-message from SPEC v2 5.2 (round table) and 7.1 (read list).  Returns totals of
    (string cells, cells read, cells read in full, rounds).  Distinct query positions assumed (worst case)."""
    m0, n0, t0 = st[0]["m"], st[0]["n"], st[0]["t"]
    msgs = []  # (cells, reads, explicit)
    msgs.append((m0 * n0, m0 * t0, 0))                       # 1: W1, rows at Q0
    msgs.append((1, 1, 1))                                     # 2: mu~
    for _ in range(l):
        msgs.append((3, 3, 3))                                 # 2+j: (c0,c2,c3)
    msgs.append((w2["n"], w2["t"], 0))                         # l+3: W2 at S2
    msgs.append((2, 2, 2))                                     # l+4: (T,U)
    msgs.append((m0 * n0 + w2["n"] + 1, m0 * t0 + w2["t"] + 1, 1))   # l+5: G1 || G2 || mu'
    first = True
    S = len(st)
    for s, stg in enumerate(st):
        for _ in range(stg["mu"]):
            extra = w2["K"] if first else 0
            msgs.append((2 + extra, 2 + extra, 2 + extra))     # fold (c0,c2) [|| u2 if first post-gamma]
            first = False
        if s < S - 1:
            nx = st[s + 1]
            extra = w2["K"] if first else 0
            # O_{s+1}: its rows are read at Q_{s+1}, sampled at stage s+1's switch / terminal round
            msgs.append((nx["m"] * nx["n"] + extra, nx["m"] * nx["t"] + extra, extra))
            first = False
        else:
            extra = w2["K"] if first else 0
            msgs.append((stg["K"] + extra, stg["K"] + extra, stg["K"] + extra))   # terminal v^(S)
            first = False
    return (sum(a for a, _, _ in msgs), sum(b for _, b, _ in msgs), sum(c for _, _, c in msgs), len(msgs))


def e00_enumerate(l, lev, w2):
    """E00 4.1 omega layout: Pi_1 = W || R (2 c0 M0); aggregate a + G2 at round k+5; u2 counted once."""
    c0, M0, t0 = lev[0]["m"], lev[0]["n"], lev[0]["t"]
    msgs = [(2 * c0 * M0, 2 * c0 * t0, 0), (1, 1, 1)] + [(3, 3, 3)] * l + [(w2["n"], w2["t"], 0), (2, 2, 2),
                                                                          (1 + w2["n"], 1 + w2["t"], 1)]
    r = len(lev) - 1
    for i, L in enumerate(lev):
        msgs += [(2, 2, 2)] * L["mu"]
        if i < r:
            nx = lev[i + 1]
            msgs.append((nx["m"] * nx["n"], nx["m"] * nx["t"], 0))
        else:
            msgs.append((L["K"] + w2["K"], L["K"] + w2["K"], L["K"] + w2["K"]))   # terminal: v and u2
    return (sum(a for a, _, _ in msgs), sum(b for _, b, _ in msgs), sum(c for _, _, c in msgs), len(msgs))


def part_f():
    hr("PART F: E00 4.4 closed forms vs SPEC v2 12.2 closed forms vs message enumeration (SPEC 5.2/7.1, E00 4.1)")
    rng = random.Random(20261119)
    bad = 0
    trials = 4000
    for _ in range(trials):
        l = rng.randint(1, 30)
        S = rng.randint(1, 5)
        st = []
        for s in range(S):
            mu = rng.randint(0 if s == 0 else 1, 6)
            st.append(dict(mu=mu, m=2 ** mu, K=rng.randint(1, 5000), n=2 ** rng.randint(1, 20),
                           t=rng.randint(1, 300)))
        w2 = dict(K=rng.randint(5, 300), n=2 ** rng.randint(3, 12), t=rng.randint(1, 300))
        a = e00_closed(l, st, w2)
        b = spec_closed(l, st, w2)
        c = spec_enumerate(l, st, w2)
        d = e00_enumerate(l, st, w2)
        if not (a == b == c == d):
            bad += 1
    print("  random tuples: %d ; (L, Q, E, R) identical across all four computations: %s (mismatches %d)"
          % (trials, bad == 0, bad))
    # B0 degenerate point: S = 1, mu0 = 0 (m0 = 1), terminal = K1
    l, K1 = 20, 1048695
    st = [dict(mu=0, m=1, K=K1, n=2 ** 23, t=122)]
    w2 = dict(K=129, n=1024, t=123)
    L_, Q_, E_, R_ = spec_closed(l, st, w2)
    q, kap1, kap2 = 2 ** 20 - 64, K1 - (2 ** 20 - 64) - 3 * l - 1, 125
    print("  B0 point (N=2^20, E00 numbers): Q=%d (= q+k1+k2+2t1+2t2+6k+9 = %d) E=%d (= q+k1+K2+6k+5 = %d) R=%d (k+6)"
          % (Q_, q + kap1 + kap2 + 2 * 122 + 2 * 123 + 6 * l + 9, E_, q + kap1 + 129 + 6 * l + 5, R_))


# ----------------------------------------------------------------------------------------------------
# PART P/S/M: profile builder with explicit conventions
# ----------------------------------------------------------------------------------------------------
def radius(n, K, kind):
    d = n - K + 1
    if kind == "udr_int":       # E00 / SPEC v2: largest integer-position delta with 2 delta n <= n - K
        return Fr((n - K) // 2, n)
    if kind == "udr_exact":     # G03_soundness route U: delta = (d-1)/(2n) exactly
        return Fr(n - K, 2 * n)
    if kind == "z":             # z-lean route Z: largest integer e with 3e < d
        return Fr(cdiv(d, 3) - 1, n)
    raise ValueError(kind)


def pass_p(n, delta, spot):
    """Per-query pass probability bound when the word is delta-far (agreement < (1-delta) n)."""
    if spot == "delta":
        return 1 - delta
    a = (1 - delta) * n
    return Fr(cdiv(a.numerator, a.denominator) - 1, n)


def min_t(p, lam):
    """Least t >= 1 with p^t <= 2^-lam (exact).  p > 1/2 always here, so t >= lam."""
    t = max(1, int(lam / -math.log2(float(p))) - 3)
    num, den = p.numerator, p.denominator
    while num ** t * 2 ** lam > den ** t:
        t += 1
    while t > 1 and num ** (t - 1) * 2 ** lam <= den ** (t - 1):
        t -= 1
    return t


def code(K, rate_inv, conv, lam):
    n = 2 ** clog2(rate_inv * K)
    dl = radius(n, K, conv["radius"])
    t = min_t(pass_p(n, dl, conv["spot"]), lam)
    return n, dl, t


def pad_fixpoint(base, rate_inv, conv, lam, reshape_to=None):
    """kappa >= t for a pad-first code with base message cells + kappa pads.
    rule 'least': least kappa (E00 e00_costs.py rule; starts at lam because t > lam always);
    rule 'iter' : kappa := 1; repeat kappa := t(kappa) until t <= kappa (g03_params rule).
    reshape_to = m1 enlarges K to m1 * 2^ceil(log2(ceil(K/m1))) (SPEC v2 exact E-pow2 at level 0)."""
    def K_of(kap):
        K = base + kap
        if reshape_to:
            K = reshape_to * 2 ** clog2(cdiv(K, reshape_to))
        return K
    if conv["kappa"] == "least":
        kap = lam
        while True:
            K = K_of(kap)
            n, dl, t = code(K, rate_inv, conv, lam)
            if t <= kap:
                return kap, K, n, dl, t
            kap += 1
    kap = 1
    while True:
        K = K_of(kap)
        n, dl, t = code(K, rate_inv, conv, lam)
        if t <= kap:
            return kap, K, n, dl, t
        kap = t


def mca_term(n, dl, width, conv):
    """MCA term for one affine-line challenge on an interleaved code of the given width."""
    base = Fr(n) if conv["mca"] == "n" else (max(n * dl, Fr(1)) + 1)    # 'n' (ArkLib relUDR) or 'z' (z-lean)
    return base * (width if conv["colfactor"] else 1)


def profile(p, q, mu0, mu, Tmax, lam, conv, rate_inv=4, rate_inv_w2=4):
    """B[Sigma] / E00 CS-route family.  mu0 = 0 and Tmax = inf gives B0."""
    l = clog2(p + q)
    s0 = q + 3 * l + 1
    m0 = 2 ** mu0
    reshape = (2 ** mu) if (conv["layout"] == "exact" and Tmax is not None) else None
    kap0, K0, n0, d0, t0 = pad_fixpoint(cdiv(s0, m0), rate_inv, conv, lam, reshape_to=reshape)
    st = [dict(mu=mu0, m=m0, K=K0, n=n0, delta=d0, t=t0, kappa=kap0)]
    while Tmax is not None and st[-1]["K"] > Tmax:
        K = cdiv(st[-1]["K"], 2 ** mu)
        if conv["layout"] in ("zp", "exact"):
            K = 2 ** clog2(K)
        n, dl, t = code(K, rate_inv, conv, lam)
        st.append(dict(mu=mu, m=2 ** mu, K=K, n=n, delta=dl, t=t, kappa=0))
    kap2, K2, n2, d2, t2 = pad_fixpoint(4, rate_inv_w2, conv, lam)
    w2 = dict(K=K2, n=n2, t=t2, delta=d2, kappa=kap2)
    S = len(st)
    # ledger
    kap = [Fr(l, FIELD), Fr(1, FIELD)] + [Fr(3, FIELD)] * l + [Fr(2, FIELD), Fr(2, FIELD)]
    line = mca_term(n0, d0, m0, conv) + mca_term(n2, d2, 1, conv) + 1 + conv["line_extra"]
    mca_only = mca_term(n0, d0, m0, conv) + mca_term(n2, d2, 1, conv)
    kap.append(Fr(line, FIELD))
    for s, stg in enumerate(st):
        for j in range(1, stg["mu"] + 1):
            width = stg["m"] // 2 ** j            # SPEC T1b: line (lo, lo+hi) on C^{m/2^j}
            if conv["colfactor"] == "e00":         # E00 4.3 indexing: C^{2^(k_i - h + 1)} = input width
                width = stg["m"] // 2 ** (j - 1)
            mt = mca_term(stg["n"], stg["delta"], width, conv)
            mca_only += mt
            kap.append(Fr(mt + 2, FIELD))
        if s < S - 1:
            kap.append(Fr(1, FIELD) + pass_p(stg["n"], stg["delta"], conv["spot"]) ** stg["t"])
    a = pass_p(st[-1]["n"], st[-1]["delta"], conv["spot"]) ** st[-1]["t"]
    b = pass_p(n2, d2, conv["spot"]) ** t2
    kap.append(max(a, b) if conv["terminal"] == "max" else a + b)
    Pi, Q, E, R = spec_closed(l, st, w2)
    assert R == len(kap)
    return dict(l=l, st=st, w2=w2, S=S, T=st[-1]["K"], Pi=Pi, Q=Q, E=E, R=R, sum=sum(kap),
                mca=Fr(mca_only, FIELD), lam=lam)


def budgeted(p, q, mu0, mu, Tmax, conv, bits=100, lam_max=200, **kw):
    """Least lam_q >= bits+1 with sum <= 2^-bits; None if the MCA terms alone exceed the budget."""
    for lam in range(bits + 1, lam_max + 1):
        P = profile(p, q, mu0, mu, Tmax, lam, conv, **kw)
        if P["sum"] <= Fr(1, 2 ** bits):
            return P
        if P["mca"] >= Fr(1, 2 ** bits):
            P["infeasible"] = True
            return P
    P["infeasible"] = True
    return P


CONV_E00_CS = dict(radius="udr_int", spot="delta", kappa="least", mca="n", colfactor=False, line_extra=1,
                   terminal="sum", layout="none")
CONV_E00_B0 = dict(CONV_E00_CS, line_extra=0, terminal="max")
CONV_G03 = dict(radius="udr_int", spot="delta", kappa="iter", mca="n", colfactor=False, line_extra=0,
                terminal="max", layout="none")
CONV_REF = dict(radius="udr_int", spot="delta", kappa="least", mca="n", colfactor=False, line_extra=0,
                terminal="max", layout="none")   # reviewer's neutral base: SPEC ledger, least pads


def stages_str(P):
    return " ".join("(%d,2^%d,%d)" % (s["K"], clog2(s["n"]), s["t"]) for s in P["st"])


def row(tag, P, B=None):
    if P.get("infeasible"):
        return ("  %-34s INFEASIBLE: MCA terms alone 2^%.2f > 2^-100 (no lam_q helps)"
                % (tag, lg(P["mca"])))
    ratio = ("%7.1f" % (B["Q"] / P["Q"])) if B else "      -"
    return ("  %-34s S=%d R=%d Q=%6d E=%4d T=%4d L=%10d sum=2^%.2f (MCA 2^%.2f) lam_q=%d ratio=%s  %s"
            % (tag, P["S"], P["R"], P["Q"], P["E"], P["T"], P["Pi"], lg(P["sum"]), lg(P["mca"]), P["lam"], ratio,
               stages_str(P)))


SIZES = (16, 20, 24)


def part_p():
    hr("PART P1: E00 conventions (relUDR integer radius, rate<=1/4, least pads, MCA n/|F| no column factor;\n"
       "         CS: line (n0+n2+2)/|F|, terminal SUM, lam_q least >= 101 with sum <= 2^-100;\n"
       "         B0: line (1+n1+n2)/|F|, terminal MAX, lam_q = 101 fixed)  -- target: e00_costs.out Part C/U")
    e00_out = {16: (66314, 6611, 461, 264, 31, 1083853), 20: (1049378, 8610, 474, 257, 40, 17336794),
               24: (16778042, 10744, 494, 257, 49, 277383662)}
    for e in SIZES:
        p, q = 64, 2 ** e - 64
        B = profile(p, q, 0, 0, None, 101, CONV_E00_B0)
        C = budgeted(p, q, 4, 4, 512, CONV_E00_CS)
        exp = e00_out[e]
        ok = (B["Q"], C["Q"], C["E"], C["T"], C["R"], C["Pi"]) == exp
        print("  N=2^%d: B0 Q=%d sum=2^%.2f | CS Q=%d E=%d T=%d R=%d L=%d sum=2^%.2f lam_q=%d | ratio %.1f -> %s"
              % (e, B["Q"], lg(B["sum"]), C["Q"], C["E"], C["T"], C["R"], C["Pi"], lg(C["sum"]), C["lam"],
                 B["Q"] / C["Q"], "REPRODUCED" if ok else "DIFFERENT from e00_costs.out"))
        print("           CS stages (K, n, t): %s ; K2=%d t2=%d ; K-values powers of two at levels >= 1: %s"
              % (stages_str(C), C["w2"]["K"], C["w2"]["t"],
                 all(s["K"] & (s["K"] - 1) == 0 for s in C["st"][1:])))

    hr("PART P2: G03 conventions (as P1 but iterative pad rule, line (1+n0+n2)/|F|, terminal MAX, B0 budgeted)\n"
       "         target: g03_params.out PART E (Profile E, E'zp, E'), SPEC v2 section 13")
    g03 = {"none": {16: 6623, 20: 8625, 24: 10760}, "zp": {16: 7287, 20: 9760, 24: 12196},
           "exact": {16: 8119, 20: 10656, 24: 13092}}
    g03b = {16: 66353, 20: 1049417, 24: 16778054}
    for lay, name in (("none", "Profile E"), ("zp", "Profile E'zp"), ("exact", "Profile E' (proposed)")):
        conv = dict(CONV_G03, layout=lay)
        for e in SIZES:
            p, q = 64, 2 ** e - 64
            B = budgeted(p, q, 0, 0, None, CONV_G03)
            C = budgeted(p, q, 4, 4, 512, conv)
            ok = C["Q"] == g03[lay][e] and B["Q"] == g03b[e]
            print(row("%s N=2^%d" % (name, e), C, B) + ("  [B0 Q=%d] %s" % (B["Q"], "REPRODUCED" if ok else "DIFF")))
    print("  Note: SPEC v2 12.5 quotes 'E00 8,611 reads' and 'B0 1,049,388'; e00_costs.out has 8,610 and 1,049,378.")
    print("  Decomposition of the E00 vs g03 gap at N=2^20 (CS 8,610 vs 8,625; B0 1,049,378 vs 1,049,417):")
    p, q = 64, 2 ** 20 - 64
    a = budgeted(p, q, 4, 4, 512, CONV_E00_CS)
    b = budgeted(p, q, 4, 4, 512, CONV_G03)
    print("    CS: K2 %d vs %d, t2 %d vs %d -> delta Q = (K2 diff) + 2*(t2 diff) = %d (observed %d)"
          % (a["w2"]["K"], b["w2"]["K"], a["w2"]["t"], b["w2"]["t"],
             (b["w2"]["K"] - a["w2"]["K"]) + 2 * (b["w2"]["t"] - a["w2"]["t"]), b["Q"] - a["Q"]))
    a = profile(p, q, 0, 0, None, 101, CONV_E00_B0)
    b = budgeted(p, q, 0, 0, None, CONV_G03)
    print("    B0: kappa1 %d vs %d, K2 %d vs %d, t2 %d vs %d -> delta Q = %d (observed %d)"
          % (a["st"][0]["kappa"], b["st"][0]["kappa"], a["w2"]["K"], b["w2"]["K"], a["w2"]["t"], b["w2"]["t"],
             (b["st"][0]["kappa"] - a["st"][0]["kappa"]) + (b["w2"]["K"] - a["w2"]["K"])
             + 2 * (b["w2"]["t"] - a["w2"]["t"]) + 2 * (b["st"][0]["t"] - a["st"][0]["t"]), b["Q"] - a["Q"]))

    hr("PART P3: G03_soundness B0 rows (route U exact relUDR, exact (A/n)^t not used for t; n1 = 4*2^k,\n"
       "         n2 = pow2 >= 8*K2, common t = kappa1 = kappa2, eps/lam/eta in F^x) -- target ANALYSIS.md section 7")
    for route, exp_t, exp_reads in (("U", 148, 1049529), ("Z", 241, 1050087)):
        N, nx, k = 2 ** 20, 64, 20
        nw = N - nx
        n1 = 4 * 2 ** k
        t = 1
        while True:
            K1, K2 = nw + 3 * k + 1 + t, 4 + t
            n2 = 2 ** clog2(8 * K2)
            kind = "udr_exact" if route == "U" else "z"
            dl1, dl2 = radius(n1, K1, kind), radius(n2, K2, kind)
            tn = max(t, min_t(1 - dl1, 100), min_t(1 - dl2, 100))
            if tn == t:
                break
            t = tn
        reads = nw + 6 * t + 6 * k + 9
        print("  route %s N=2^20 rate 1/4: t=%d (ANALYSIS %d) reads=%d (ANALYSIS %d) delta1=%s -> %s"
              % (route, t, exp_t, reads, exp_reads, dl1, "REPRODUCED" if (t, reads) == (exp_t, exp_reads) else "DIFF"))


def part_s():
    hr("PART S: do the 2^-100 totals survive?  Reviewer base = SPEC v2 ledger (line (1+n0+n2)/|F|, terminal MAX),\n"
       "         least pads, rate<=1/4, relUDR integer radius, m0 = m_s = 16, T_max = 512.  Ratios vs B0 under the\n"
       "         SAME variant.  'no-pow2' rows do not meet E00 4.5/FC-7 (no tensor shortcut).")
    variants = [
        ("base, no-pow2 (E00 Part C type)", dict(CONV_REF, layout="none")),
        ("base, zp-pow2 (E'zp type)", dict(CONV_REF, layout="zp")),
        ("base, exact-pow2 (E' type)", dict(CONV_REF, layout="exact")),
        ("E00 ledger (line +1, SUM), exact-pow2", dict(CONV_REF, layout="exact", line_extra=1, terminal="sum")),
        ("exact spot (A/n)^t, exact-pow2", dict(CONV_REF, layout="exact", spot="exact")),
        ("COLUMN FACTOR, no-pow2", dict(CONV_REF, layout="none", colfactor=True)),
        ("COLUMN FACTOR, exact-pow2", dict(CONV_REF, layout="exact", colfactor=True)),
        ("COLUMN FACTOR with E00 4.3 width index, no-pow2", dict(CONV_REF, layout="none", colfactor="e00")),
        ("z-lean radius 3dn<d (hyp. lift), exact", dict(CONV_REF, layout="exact", radius="z", mca="z")),
    ]
    for name, conv in variants:
        print("  -- %s" % name)
        for e in SIZES:
            p, q = 64, 2 ** e - 64
            Bc = dict(conv, colfactor=False)  # B0 is single-column: no column factor either way
            B = budgeted(p, q, 0, 0, None, Bc)
            C = budgeted(p, q, 4, 4, 512, conv)
            fc11 = (not C.get("infeasible")) and C["T"] <= 512 and C["E"] <= 1024 and (e < 20 or B["Q"] >= 32 * C["Q"])
            print(row("N=2^%d" % e, C, B) + ("  FC-11(prop.): %s" % ("meets" if fc11 else "FAILS")))
    print("  -- repairs if a column factor applied (N = 2^24; m0, rate_inv searched; exact-pow2; else as base):")
    p, q = 64, 2 ** 24 - 64
    conv = dict(CONV_REF, layout="exact", colfactor=True)
    B = budgeted(p, q, 0, 0, None, dict(conv, colfactor=False))
    for mu0 in (4, 5, 6):
        for ri in (4, 2):
            C = budgeted(p, q, mu0, 4, 512, conv, rate_inv=ri)
            print(row("m0=2^%d rate<=1/%d" % (mu0, ri), C, B))
    print("  Level-0 MCA mass with a column factor ~ (2 m0 - 1) n0/|F| ~ 2 * S_0/(rho_0 |F|): independent of m0.")


def vpf(P, shortcut):
    """Rough proof-dependent verifier multiplications, E00 4.4 / e00_costs.py leading terms.
    shortcut=True : factored code-switch kernels (E00 4.5), O(T) per query point at the terminal.
    shortcut=False: dense kernel accumulation at every switch (transposed encode or point-by-point,
                    whichever is cheaper, as Rust does), then dense folds."""
    st, w2, l = P["st"], P["w2"], P["l"]
    K = sum(s["mu"] for s in st)
    T = P["T"]
    widths = [2 * st[0]["m"]] + [s["m"] for s in st[1:]]
    rows = sum(s["t"] * (2 * w + 2 * clog2(s["n"])) for s, w in zip(st, widths))
    tail = 2 * (K + l) + w2["K"] + 2 * w2["t"] * w2["K"]
    if shortcut:
        return rows + 2 * T * (1 + sum(s["t"] for s in st)) + tail
    acc = sum(min(2 * s["t"] * s["K"], (s["n"] // 2) * clog2(s["K"])) + 2 * s["K"] for s in st[:-1])
    return rows + acc + 2 * T * (1 + st[-1]["t"]) + tail


def vpf_b0(B):
    s, w2, l = B["st"][0], B["w2"], B["l"]
    return (s["K"] + min(2 * s["t"] * s["K"], (s["n"] // 2) * clog2(s["K"])) + w2["K"]
            + min(2 * w2["t"] * w2["K"], (w2["n"] // 2) * clog2(w2["K"])) + 3 * l)


def part_v():
    hr("PART V: proof-dependent verifier work (rough E00 4.4 leading-term multiplications) -- the 25x..5182x\n"
       "         ratios of E00 section 6 assume the factored kernel, which the Part C layouts do not admit")
    for e in SIZES:
        p, q = 64, 2 ** e - 64
        B = profile(p, q, 0, 0, None, 101, CONV_E00_B0)
        C = budgeted(p, q, 4, 4, 512, CONV_E00_CS)
        Z = budgeted(p, q, 4, 4, 512, dict(CONV_REF, layout="zp"))
        X = budgeted(p, q, 4, 4, 512, dict(CONV_REF, layout="exact"))
        b = vpf_b0(B)
        print("  N=2^%d: B0 %.3g | E00 Part C layout: with shortcut %.3g (ratio %.1f, E00's figure), as laid out"
              " (no shortcut) %.3g (ratio %.1f) | E'zp two-piece %.3g (ratio %.1f) | E' exact %.3g (ratio %.1f)"
              % (e, b, vpf(C, True), b / vpf(C, True), vpf(C, False), b / vpf(C, False),
                 vpf(Z, True), b / vpf(Z, True), vpf(X, True), b / vpf(X, True)))


def part_fc1():
    hr("PART FC1: E00 FC-1 inequality  sum_{i>=1} c_i M_i <= 2*S_0/(c_0*rho_min)  (the level>=1 oracle term)")
    for name, conv in (("E00 Part C layout", CONV_E00_CS), ("E'zp layout", dict(CONV_REF, layout="zp")),
                       ("E' exact layout", dict(CONV_REF, layout="exact"))):
        for e in SIZES:
            p, q = 64, 2 ** e - 64
            P = budgeted(p, q, 4, 4, 512, conv)
            st = P["st"]
            S0 = st[0]["m"] * st[0]["K"]
            rho_min = min(Fr(s["K"], s["n"]) for s in st[1:])
            lhs = sum(s["m"] * s["n"] for s in st[1:])
            rhs = 2 * S0 / (st[0]["m"] * rho_min)
            print("  %-18s N=2^%d: lhs %d  rhs %.0f  -> %s (lhs/rhs %.3f)"
                  % (name, e, lhs, float(rhs), "holds" if lhs <= rhs else "VIOLATED", float(lhs / rhs)))


def part_m():
    hr("PART M: GF(2^128) admissible N at m0 = m_s = 16 under the reviewer base ledger (E00 U-E7)")
    for lay in ("none", "exact"):
        for e in (24, 25, 26, 27):
            p, q = 64, 2 ** e - 64
            C = budgeted(p, q, 4, 4, 512, dict(CONV_REF, layout=lay))
            tag = "layout=%s N=2^%d (n0=2^%d)" % (lay, e, clog2(C["st"][0]["n"]))
            print(row(tag, C))


# ----------------------------------------------------------------------------------------------------
# PART K: GF(2^8) toy check of the factored kernel with a truncated level-0 reshape
# ----------------------------------------------------------------------------------------------------
POLY = 0x11B   # x^8 + x^4 + x^3 + x + 1 (AES; irreducible)


def gmul(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        b >>= 1
        a <<= 1
        if a & 0x100:
            a ^= POLY
    return r


def ginv(a):
    r, e = 1, 254
    while e:
        if e & 1:
            r = gmul(r, a)
        a = gmul(a, a)
        e >>= 1
    return r


def novel_W(levels):
    """W_j(beta_j) for beta_j = bit j, W_0 = X, W_{j+1} = W_j (W_j + W_j(beta_j))."""
    wb = []
    for j in range(levels):
        v = 1 << j
        for k in range(j):
            v = gmul(v, v ^ wb[k])
        wb.append(v)
    return wb


def what(x, levels, wb):
    out, v = [], x
    for j in range(levels):
        out.append(gmul(v, ginv(wb[j])))
        v = gmul(v, v ^ wb[j])
    return out


def basis_vec(x, length, wb):
    levels = max(1, clog2(length))
    wh = what(x, levels, wb)
    b = []
    for i in range(length):
        v = 1
        for j in range(levels):
            if (i >> j) & 1:
                v = gmul(v, wh[j])
        b.append(v)
    return b


def eqw(thetas, mu):
    """Top-bit-first weights: eqw_c = prod_j (bit_{mu-j}(c) ? theta_j : 1 + theta_j)."""
    w = []
    for c in range(2 ** mu):
        v = 1
        for j, th in enumerate(thetas, start=1):
            v = gmul(v, th if (c >> (mu - j)) & 1 else 1 ^ th)
        w.append(v)
    return w


def part_k():
    hr("PART K: GF(2^8) check -- code-switch kernel parts with a TRUNCATED level-0 reshape keep an O(1)\n"
       "         'two-piece' factored form (E00 4.5 says the factorization fails without power-of-two lengths;\n"
       "         SPEC v2 E-pow2 says the zero-padded 0->1 reshape costs O(K_{s+1}) per query)")
    wb = novel_W(8)
    rng = random.Random(7)
    # sanity: b_{c 2^a + j}(x) = S_c(x) b_j(x)
    ok_fact = True
    for _ in range(50):
        x = rng.randrange(256)
        b = basis_vec(x, 128, wb)
        wh = what(x, 8, wb)
        for a in (2, 3, 4):
            for c in range(128 >> a):
                Sc = 1
                for h in range(8):
                    if (c >> h) & 1:
                        Sc = gmul(Sc, wh[a + h])
                for j in range(1 << a):
                    ok_fact &= b[c * (1 << a) + j] == gmul(Sc, b[j])
    print("  identity b_{c*2^a+j} = S_c * b_j over GF(2^8) (50 points, a = 2..4): %s" % ok_fact)
    trials, ok_all, max_pieces = 0, True, 0
    for K0 in (27, 29, 31, 32, 20, 17):
        for _ in range(40):
            trials += 1
            mu1, a1 = 2, 3                     # level 1: 4 columns of 2^3 = 8  (4*8 = 32 >= K0)
            mu2, a2 = 1, 2                     # level 2: 2 columns of 2^2 = 4  (exact reshape of 8)
            pts = [rng.randrange(256) for _ in range(3)]
            zeta = [rng.randrange(1, 256) for _ in pts]
            th1 = [rng.randrange(256) for _ in range(mu1)]
            th2 = [rng.randrange(256) for _ in range(mu2)]
            v = [rng.randrange(256) for _ in range(1 << a2)]
            e1, e2 = eqw(th1, mu1), eqw(th2, mu2)
            # dense: kernel = sum_q zeta_q Bas_0(x_q) truncated to K0, zero-padded to 4*8
            dense = [0] * ((1 << mu1) << a1)
            for x, z in zip(pts, zeta):
                bx = basis_vec(x, K0, wb)
                for i in range(K0):
                    dense[i] ^= gmul(z, bx[i])
            f1 = [0] * (1 << a1)
            for c in range(1 << mu1):
                for j in range(1 << a1):
                    f1[j] ^= gmul(e1[c], dense[c * (1 << a1) + j])
            f2 = [0] * (1 << a2)
            for c in range(1 << mu2):
                for j in range(1 << a2):
                    f2[j] ^= gmul(e2[c], f1[c * (1 << a2) + j])
            want = 0
            for j in range(1 << a2):
                want ^= gmul(f2[j], v[j])
            # factored: per point, pieces [(start, end, scalar)] over the current column index range
            got = 0
            for x, z in zip(pts, zeta):
                wh = what(x, 8, wb)
                S = lambda c, a: (lambda acc: acc)(_prod([wh[a + h] for h in range(8) if (c >> h) & 1]))
                # level 1: index c*8 + j < K0
                pieces = []
                bps = sorted(set([0, 1 << a1] + ([K0 % (1 << a1)] if 0 < K0 % (1 << a1) < (1 << a1)
                                                  and K0 < ((1 << mu1) << a1) else [])))
                for s_, e_ in zip(bps, bps[1:]):
                    sc = 0
                    for c in range(1 << mu1):
                        if c * (1 << a1) + s_ < K0:
                            sc ^= gmul(e1[c], S(c, a1))
                    pieces.append((s_, e_, gmul(z, sc)))
                # level 2: exact reshape 8 -> 2 columns of 4; map pieces
                newb = sorted(set([0, 1 << a2] + [s_ % (1 << a2) for s_, _, _ in pieces if s_ % (1 << a2)]))
                pieces2 = []
                for s_, e_ in zip(newb, newb[1:]):
                    sc = 0
                    for c in range(1 << mu2):
                        idx = c * (1 << a2) + s_
                        val = next(pc for (ps, pe, pc) in pieces if ps <= idx < pe)
                        sc ^= gmul(gmul(e2[c], S(c, a2)), val)
                    pieces2.append((s_, e_, sc))
                max_pieces = max(max_pieces, len(pieces2), len(pieces))
                bx = basis_vec(x, 1 << a2, wb)
                for s_, e_, sc in pieces2:
                    part = 0
                    for j in range(s_, e_):
                        part ^= gmul(bx[j], v[j])
                    got ^= gmul(sc, part)
            ok_all &= got == want
    print("  dense kernel vs two-piece factored kernel at the terminal: %d trials, all equal: %s ; max pieces = %d"
          % (trials, ok_all, max_pieces))
    print("  (K0 in {27,29,31,17,20} leaves a partial level-1 column; K0 = 32 is the exact-reshape control.)")
    print("  Reading: with power-of-two column lengths at levels >= 1, a truncated 0->1 reshape costs O(1) extra")
    print("  scalars per query point per level plus one partial sum at the terminal -- not O(K_{s+1}).")


def _prod(xs):
    v = 1
    for x in xs:
        v = gmul(v, x)
    return v


if __name__ == "__main__":
    part_r()
    part_f()
    part_p()
    part_s()
    part_v()
    part_fc1()
    part_m()
    part_k()
    hr("END (paper calculations; no Lean; no measurement)")
