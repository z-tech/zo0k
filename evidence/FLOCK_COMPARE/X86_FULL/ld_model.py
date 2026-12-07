#!/usr/bin/env python3
"""List-decoding (Johnson-regime) sizing model for Zook's opening.  MODELED BOUND, NOT A PROOF.

Extends (does not modify) ../X86_REASSESS/parameter-model/model.py: its functions are executed from the part
before "baseline = [" exactly as X86_TASKS/src/t3_queries.py does, and reused for level shapes, W2, the
unique-decoding (UD) control and the proof-byte serializer model.

Sources (see LIST_DECODING.md for versions, URLs and statements):
  [Z]     Chiesa-Fenzi-Weissenberg, ePrint 2026/391, revision of 2026-11-16 (PDF creation date), 102 pp.
  [BCHKS] Ben-Sasson-Carmon-Haboeck-Kopparty-Saraf, "On Proximity Gaps for Reed-Solomon Codes",
          ePrint 2025/2055 = ECCC TR25-169 (PDF dated 2025-11-07).
  [Jo26]  S. Jo, ePrint 2026/891 (revised 2026-08-19), interleaving stability of mutual correlated agreement.
  [FL]    Flock, arXiv 2607.27491v1, App. C (C.1 Eq. 10, C.3 Thm 8 / Lemma 9 / Remarks 10-11), and its
          code crates/flock-core/src/pcs/ligerito.rs + configs/ligerito/m32_fast.toml.

Every error term below is labelled with the statement it comes from.  "[ours]" marks our composition step
(packed front end, W2 oracle, grinding credit, sum-of-errors ledger), which no paper proves for packed Zook.

Ledger convention (same as model.py): the SUM of all round errors, each divided by the proof-of-work bits ground
immediately before that round's verifier challenge, must be below 2^-100.5.  Query rounds get POW_BITS = 19 as in
model.py; fold rounds of a list-decoded level may get `gf` bits (new; today's implementation grinds before query
rounds only).

Run: python3 -I -B ld_model.py            (prints tables; writes ld_model_output.json next to this file)
"""
import itertools
import json
import math
import pathlib
from dataclasses import asdict, dataclass, field
from fractions import Fraction as Q

HERE = pathlib.Path(__file__).resolve().parent
MODEL = HERE.parent / "X86_REASSESS" / "parameter-model" / "model.py"
M = {"__name__": "m"}
exec(compile(MODEL.read_text().split("\nbaseline = [")[0], str(MODEL), "exec"), M)

FIELD_BITS = 128
FIELD = M["FIELD"]
POW = M["POW_BITS"]                  # 19-bit grinding before each query round [ours, as model.py]
FRONT = M["FRONT"]                   # packed front-end error numerator (model.py)
TARGET_BITS = 100.5                  # model.py acceptance margin
CAP = 500_000
GRIND_MS_19 = 0.48                   # measured mean of one 19-bit grinding round on the x86 host (B1-sweep.md)
FOLD_TERM_CAP_BITS = 106             # fold grinding is chosen so each level's fold errors are <= 2^-106 ...
GF_MAX = 19                          # ... but never above this many bits per fold round (Flock's L0 uses 19)
ETAS = (0.01, 0.015, 0.02, 0.025, 0.03, 0.035, 0.04, 0.05, 0.075, 0.10, 0.15)


def log2(x):
    return math.log2(x) if x > 0 else -math.inf


# ----------------------------------------------------------------------------------------------------------
# Code-level quantities
# ----------------------------------------------------------------------------------------------------------
def rho_bchks(n, K):
    """[BCHKS] Thm 4.6: RS code of dimension k+1 has rho = k/n ("slightly reduced rate").  Our dimension K -> (K-1)/n."""
    return (K - 1) / n


def ud_radius(n, K):
    """model.py's unique-decoding radius floor((n-K)/2) positions."""
    return (n - K) // 2


def johnson_radius(n, K, eta):
    """Largest e with e/n <= 1 - sqrt(rho) - eta (rho per [BCHKS]); returns None if not above the UD radius
    or not strictly inside the pairwise-Johnson range A^2 > n D."""
    rho = rho_bchks(n, K)
    e = math.floor(n * (1 - math.sqrt(rho) - eta))
    D = K - 1
    while e > 0 and (n - e) ** 2 <= n * D:
        e -= 1
    return e if e > ud_radius(n, K) else None


def list_size(n, K, e):
    """Johnson bound, alphabet-independent ("pairwise") form: if distinct codewords agree on <= D = K-1
    coordinates, at most floor(n (A - D) / (A^2 - n D)) codewords agree with any word on >= A = n - e coordinates,
    provided A^2 > n D.  It depends only on agreements, so it bounds the INTERLEAVED code's list too
    (alphabet F^m).  Standard Johnson bound; formalized as ArkLib Code.finset_card_le_pairwiseJohnson (checked in
    our deleted LD_STUDY, git 46ef064).  [FL] App. C.1 Eq. 10 uses the looser 1/(2 eta sqrt(rho)).
    Within the UD radius the list has size 1."""
    if e <= ud_radius(n, K):
        return 1
    D, A = K - 1, n - e
    assert A * A > n * D
    return max(1, (n * (A - D)) // (A * A - n * D))


def a46(n, K, e, m_rule="printed"):
    """[BCHKS] Thm 4.6 (list = mutual correlated agreement up to Johnson), M = 1 (lines z -> u0 + z u1):
    |E| <= (2 T^5 + 3 T gamma rho) / (3 rho^{3/2}) * n + T / sqrt(rho),  T = m + 1/2,
    m = max(ceil(sqrt(rho)/(1 - sqrt(rho) - gamma)), 3)  as printed in Thm 4.6 ("printed"), or
    m = max(ceil(sqrt(rho)/(2 eta)), 3)  as in Thm 1.5 / Sec. 3.2 and Flock's code ("half").
    Error of the uniform-challenge MCA game = |E| / |F|.  Valid in every characteristic and any domain D subset F_q
    (no hypothesis on either in the statement)."""
    rho = rho_bchks(n, K)
    gamma = e / n
    eta = 1 - math.sqrt(rho) - gamma
    assert eta > 0
    ratio = math.sqrt(rho) / eta if m_rule == "printed" else math.sqrt(rho) / (2 * eta)
    m = max(math.ceil(ratio - 1e-12), 3)
    T = m + 0.5
    val = (2 * T**5 + 3 * T * gamma * rho) / (3 * rho**1.5) * n + T / math.sqrt(rho)
    return val * (1 + 1e-12)


def min_t(n, e, lam):
    """least t with ((n-e)/n)^t <= 2^-lam, decided exactly in integers."""
    a = n - e
    t = max(1, math.ceil(lam / (math.log2(n) - math.log2(a))) - 2)
    while a**t * 2**lam > n**t:
        t += 1
    while t > 1 and a ** (t - 1) * 2**lam <= n ** (t - 1):
        t -= 1
    return t


# ----------------------------------------------------------------------------------------------------------
# Levels
# ----------------------------------------------------------------------------------------------------------
@dataclass
class LDLevel:
    mu: int
    b: int
    c: int
    kap: int
    t: int
    n: int
    k: int
    eta: float = None        # None = unique decoding (model.py radius)
    e: int = 0
    L: int = 1
    tood_in: int = 0         # OOD samples of the code switch INTO this level (0 for level 0)
    gf: int = 0              # fold grinding bits for this level's fold rounds

    def plain(self):
        return M["Level"](self.mu, self.b, self.c, self.kap, self.t, self.n, self.k)


def make_level(b, c, n, mu, lam, eta, force_rule2=False):
    """model.level() with the radius chosen by eta (None -> UD).  Pads kap >= t (Zook seeds r_i >= t_i,
    [Z] Lemma 3.29 / Sec. 11); pad rule 1/2 exactly as model.py."""
    kap = 1
    while True:
        rule2 = force_rule2 or kap > (b & -b)
        pad_at = M["next_power_two"](b + c) if rule2 else b + c
        if rule2 and kap > pad_at:
            return None
        k = pad_at + kap
        if k >= n:
            return None
        e = ud_radius(n, k) if eta is None else johnson_radius(n, k, eta)
        if e is None:
            return None
        t = min_t(n, e, lam)
        if t <= kap:
            return LDLevel(mu, b, c, kap, t, n, k, eta, e, list_size(n, k, e))
        kap = t


def build(lanes, six, eta0, eta_r, tood, lam, domains=None):
    """lane_profile()-style shape.  Level i+1's per-row aux c = ceil((k_i - b_i + r_ood)/m), r_ood = tood if
    level i+1 is list-decoded: [Z] Sec. 11 Eq. (10) a_i + p + r_i + r_ood,i = 2^{k_{i+1}} a_{i+1}, with
    r_ood >= t_ood for a (r_ood, 0)-private OOD zero-evader ([Z] Lemma 9.4 with d_M = 1)."""
    mu0 = lanes.bit_length() - 1
    n0 = six * 65536 * 64 // lanes
    lv = make_level(25165824 // lanes, 6, n0, mu0, lam, eta0)
    if lv is None:
        return None
    levels = [lv]
    i = 0
    while levels[-1].k > 512:
        i += 1
        if domains is not None and i >= len(domains):
            break
        prev = levels[-1]
        rood = tood if eta_r is not None else 0
        chosen = None
        for mu in range(4, 0, -1):
            m = 1 << mu
            if prev.b % m:
                continue
            b, c = prev.b // m, math.ceil((prev.k - prev.b + rood) / m)
            if domains is not None:
                chosen = make_level(b, c, domains[i], mu, lam, eta_r, i == 3)
            else:
                n = M["next_power_two"](4 * (b + c + 1))
                for _ in range(20):
                    chosen = make_level(b, c, n, mu, lam, eta_r)
                    if chosen is None or n >= 4 * chosen.k:
                        break
                    n *= 2
            if chosen:
                chosen.tood_in = rood
                break
        if chosen is None:
            break
        levels.append(chosen)
    if domains is not None and len(levels) != len(domains):
        return None
    w2 = M["w2_for"]([x.plain() for x in levels], lam, 2048 if domains else None)
    return levels, w2


# ----------------------------------------------------------------------------------------------------------
# Ledger: [Z] Thm 10.2 (stages i < n via Thm 9.12) and Thm 8.1 (last stage), Thm 12.2 pattern for the front end
# ----------------------------------------------------------------------------------------------------------
def fold_terms(x, m_rule):
    """[Z] Thm 9.12 / 10.2 eps_i components 1-2 (and Thm 8.1 for the last stage), masking degree d_s = 3:
         Lambda(C^{=2^k}, d) * eps_pil(C,1,2)                         = L / |F|          ([Z] Lemma 3.10)
       + sum_{j=1..k} [ eps_mca(C^{=2^{k-j}}, d) + Lambda(C^{=2^{k-j+1}}, d) * eps_pil(C,1,3) ]
                                                                      = k (2 a46/|F| + 2L/|F|)
       eps_mca(C^{=s}) <= 2 eps_mca(C)  ([Z] Sec. 3.3 citing [Jo26]; Jo26 gives factor < q/(q-1)).
       UD levels keep model.py's terms ((2^mu/2^j) n + 2)/|F| ([Z] Lemma 3.20 with a <= n)."""
    if x.eta is None:
        return sum(((1 << x.mu) // (1 << j)) * x.n + 2 for j in range(1, x.mu + 1)) / FIELD
    a = a46(x.n, x.k, x.e, m_rule)
    return (x.L + x.mu * (2 * a + 2 * x.L)) / FIELD


def ground_terms(x, m_rule, last):
    """Errors of the rounds that fold grinding covers: the level's fold rounds and, for a list-decoded LAST level,
    also the base-case challenge gamma* ([Z] Thm 8.1 / Thm 7.1 term eps_mca(C, d) = a46/|F|)."""
    f = fold_terms(x, m_rule)
    if last and x.eta is not None:
        f += a46(x.n, x.k, x.e, m_rule) / FIELD
    return f


def ground_rounds(x, last):
    return x.mu + (1 if last and x.eta is not None else 0)


def choose_gf(levels, m_rule):
    for i, x in enumerate(levels):
        x.gf = 0
        if x.eta is not None:
            while (log2(ground_terms(x, m_rule, i + 1 == len(levels))) - x.gf > -FOLD_TERM_CAP_BITS
                   and x.gf < GF_MAX):
                x.gf += 1


def ood_term(prev, nxt):
    """[Z] Lemma 9.1 / Lemma 9.11 OOD round: Lambda(C', d')^2 / 2 * eps_ood, with t_ood independent RS
    generator rows ([Z] Sec. 11): eps <= ((N-1)/|F|)^t_ood, N = message length of the next interleaved code
    (bounded by 2^mu' k'), and the private extension of [Z] Lemma 9.4/9.5: max(eps, 1/(|F|^t_ood - 1)).
    No OOD sample is needed when the next code is uniquely decoded (list size 1; the event is empty)."""
    if nxt.eta is None:
        return 0.0
    N = (1 << nxt.mu) * nxt.k
    eps = max(((N - 1) / FIELD) ** nxt.tood_in, 1 / (FIELD ** nxt.tood_in - 1))
    return nxt.L**2 / 2 * eps


def ledger(levels, w2, m_rule="printed"):
    terms = {}
    L0 = levels[0].L
    # [Z] Thm 12.2 multiplies every reduction error by Lambda(C, delta) of the input code; applied to the packed
    # front end's FRONT numerator [ours].
    terms["front"] = FRONT * L0 / FIELD
    tot = terms["front"]
    for i, x in enumerate(levels):
        f = ground_terms(x, m_rule, i + 1 == len(levels)) / 2**x.gf
        terms[f"fold{i}"] = f
        tot += f
        if i + 1 < len(levels):
            nxt = levels[i + 1]
            o = ood_term(x, nxt)
            terms[f"ood{i}"] = o
            # [Z] Lemma 9.11: (1-delta)^t + Lambda(C',d') eps_zero; batching by powers of rho: eps_zero <= (t+t_ood+1)/|F|
            qerr = 2 ** (x.t * log2((x.n - x.e) / x.n)) / 2**POW + nxt.L * (x.t + nxt.tood_in + 1) / FIELD
            terms[f"query{i}"] = qerr
            tot += o + qerr
    last = levels[-1]
    d2 = Q((w2.n - w2.k) // 2, w2.n)
    # Last stage: [Z] Thm 8.1 base terms eps_mca(C,d) + Lambda(C^{=2},d)/|F|, plus model.py's W2 terms [ours].
    # (for a list-decoded last level its a46 term sits in fold{last}, ground by its gf)
    base_mca = last.n if last.eta is None else 0
    terms["base"] = (base_mca + last.L + w2.n + 1) / FIELD
    lastq = 2 ** (last.t * log2((last.n - last.e) / last.n))
    terms["query_last_w2"] = max(lastq, float((1 - d2) ** w2.t)) / 2**POW
    tot += terms["base"] + terms["query_last_w2"]
    return -log2(tot), terms


def proof_bytes(levels, w2):
    """model.proof_bytes on the plain shapes, plus 16 B per OOD answer and 8 B per ground fold round [ours]."""
    e, mx = M["proof_bytes"]([x.plain() for x in levels], w2)
    nl = len(levels)
    extra = 16 * sum(x.tood_in for x in levels) + 8 * sum(ground_rounds(x, i + 1 == nl)
                                                         for i, x in enumerate(levels) if x.gf > 0)
    return e + extra, mx + extra


def grind_ms(levels):
    """ESTIMATE: 0.48 ms per 19-bit round, doubling per bit; query rounds + fold rounds."""
    q = len(levels) * GRIND_MS_19
    f = sum(ground_rounds(x, i + 1 == len(levels)) * GRIND_MS_19 * 2.0 ** (x.gf - 19)
            for i, x in enumerate(levels) if x.gf > 0)
    return q + f


def solve(lanes, six, eta0, eta_r, tood, m_rule="printed", domains=None):
    for lam in range(78, 101):
        r = build(lanes, six, eta0, eta_r, tood, lam, domains)
        if r is None:
            continue
        levels, w2 = r
        choose_gf(levels, m_rule)
        bits, terms = ledger(levels, w2, m_rule)
        if bits > TARGET_BITS:
            e, mx = proof_bytes(levels, w2)
            return dict(lanes=lanes, sixteenths=six, l0_rate=round(levels[0].k / levels[0].n, 4),
                        eta0=eta0, eta_later=eta_r, tood=tood if eta_r is not None else 0, m_rule=m_rule,
                        lam_q=lam, bits=round(bits, 3), expected=round(e), maximum=mx,
                        queries=[x.t for x in levels], w2_t=w2.t, domains=[x.n for x in levels],
                        dims=[x.k for x in levels], lists=[x.L for x in levels],
                        radii=[round(x.e / x.n, 5) for x in levels], fold_grind=[x.gf for x in levels],
                        grind_ms_est=round(grind_ms(levels), 2),
                        l0_cells=levels[0].n * (1 << levels[0].mu),
                        later_cells=sum(x.n * (1 << x.mu) for x in levels[1:]),
                        terms_log2={k: round(log2(v), 2) for k, v in terms.items()})
    return None


def control_rows():
    """model.py's own all-UD numbers (unchanged functions), and this script's ledger on the same shapes."""
    rows = []
    for name, f in [("model.py control: today's x86 profile (fixed domains, 9/16)",
                     lambda: M["fixed_domains"]([1179648, 262144, 16384, 2048]))]:
        lv, w2 = f()
        e, mx = M["proof_bytes"](lv, w2)
        rows.append(dict(name=name, bits=round(M["ledger_bits"](lv, w2), 3), expected=round(e), maximum=mx,
                         queries=[x.t for x in lv], w2_t=w2.t, domains=[x.n for x in lv]))
    return rows


def fmt(r):
    def eta(v):
        return "UD" if v is None else f"{v:g}"
    return (f"{r['lanes']:>3} {r['sixteenths']:>3} {r['l0_rate']:>6.3f} {eta(r['eta0']):>5} {eta(r['eta_later']):>5} "
            f"{r['tood']:>2} {str(r['queries']):<22} {r['w2_t']:>3} {str(r['lists']):<16} {str(r['fold_grind']):<16} "
            f"{r['bits']:>8.3f} {r['expected']:>8} {r['maximum']:>8} {'ok' if r['maximum'] < CAP else 'OVER':>4} "
            f"{r['l0_cells'] / 1e6:>6.2f}M {r['later_cells'] / 1e6:>5.2f}M {r['grind_ms_est']:>7.2f}")


HDR = (f"{'ln':>3} {'16t':>3} {'rate0':>6} {'eta0':>5} {'etaL':>5} {'od':>2} {'queries per level':<22} {'W2':>3} "
       f"{'list sizes':<16} {'fold grind bits':<16} {'bits':>8} {'exp B':>8} {'max B':>8} {'cap':>4} "
       f"{'L0 cells':>7} {'later':>6} {'PoW ms':>7}")


def main():
    out = dict(status="MODELED BOUND (sizing model), not a proof; no prover or serializer was run",
               gf_max=GF_MAX, fold_cap_bits=FOLD_TERM_CAP_BITS, etas=ETAS, controls=control_rows(), best=[])
    print("MODELED BOUND, NOT A PROOF.  CONTROL (model.py, unique decoding, unchanged functions):")
    for r in out["controls"]:
        print(" ", r)
    s = solve(32, 9, None, None, 1, domains=[1179648, 262144, 16384, 2048])
    print("  ld_model.py ledger, all-UD, same fixed domains:", s["queries"], s["w2_t"], s["bits"], s["expected"],
          s["maximum"])
    out["controls"].append(dict(name="ld_model.py all-UD on the fixed-domain shape (ledger cross-check)", **s))

    grid = [None] + list(ETAS)
    sweep = {}
    for m_rule in ("printed", "half"):
        for lanes, six in itertools.product((16, 32, 64), range(8, 17)):
            cands = []
            for eta0, eta_r in itertools.product(grid, grid):
                if m_rule == "half" and eta0 is None and eta_r is None:
                    continue
                for tood in ((1, 2) if eta_r is not None else (1,)):
                    r = solve(lanes, six, eta0, eta_r, tood, m_rule)
                    if r:
                        cands.append(r)
            sweep[(m_rule, lanes, six)] = cands
            pick = {}
            ud = [r for r in cands if r["eta0"] is None and r["eta_later"] is None]
            if ud:
                pick["all-UD"] = ud[0]
            hyb = [r for r in cands if r["eta0"] is None and r["eta_later"] is not None]
            if hyb:
                pick["L0 UD + later LD"] = min(hyb, key=lambda r: (r["maximum"], r["grind_ms_est"]))
            full = [r for r in cands if r["eta0"] is not None]
            if full:
                pick["L0 LD (+any later)"] = min(full, key=lambda r: (r["maximum"], r["grind_ms_est"]))
            for k, r in pick.items():
                out["best"].append(dict(choice=k, **r))
    out["n_candidates"] = {"%s/%d/%d" % k: len(v) for k, v in sweep.items()}
    fixed = []
    for doms in ([1179648, 262144, 16384, 2048], [1179648, 131072, 8192, 2048]):
        for m_rule in ("printed", "half"):
            for eta_r in [None] + list(ETAS):
                for tood in ((1, 2) if eta_r is not None else (1,)):
                    r = solve(32, 9, None, eta_r, tood, m_rule, domains=doms)
                    if r:
                        fixed.append(r)
    out["fixed_domains_hybrid_32_9"] = fixed

    for m_rule, label in (("printed", "Thm 4.6 m as printed: max(ceil(sqrt(rho)/eta), 3)"),
                          ("half", "SENSITIVITY m = max(ceil(sqrt(rho)/(2 eta)), 3) (Thm 1.5 / Sec 3.2; Flock's code)")):
        print(f"\nBEST PER PROFILE, {label}; fold grinding <= {GF_MAX} bits; sum ledger > {TARGET_BITS} bits")
        print("   choice              " + HDR)
        for r in out["best"]:
            if r["m_rule"] == m_rule:
                print(f"   {r['choice']:<20}" + fmt(r))
    for d1 in (262144, 131072):
        print(f"\nFIXED DOMAINS (32 lanes, 9/16, level-1 domain {d1}): L0 UD, later levels UD or LD (best 4 per m rule):")
        print("   m rule  " + HDR)
        for m_rule in ("printed", "half"):
            sel = [r for r in fixed if r["m_rule"] == m_rule and r["domains"][1] == d1]
            for r in sorted(sel, key=lambda r: r["maximum"])[:4]:
                print(f"   {m_rule:<8}" + fmt(r))
    (HERE / "ld_model_output.json").write_text(json.dumps(out, indent=1, default=str))


if __name__ == "__main__":
    main()
