#!/usr/bin/env python3
"""T7: affine-combiner (arXiv 2611.15128v2) opening ledger for Zook x86.  MODEL ARITHMETIC, NOT A PROOF, NOT A MEASUREMENT.

Reuses (does not modify) X86_REASSESS/parameter-model/model.py and X86_FULL/ld_model.py.  Every term is labelled:
  [P]  published statement (paper/theorem number given),
  [Z]  Zook ePrint 2026/391 rev. 2026-11-16 (as used in LIST_DECODING.md / LD_IMPL.md),
  [ours] our composition / protocol step (unreviewed),
  [E]  time estimate scaled from measured stage medians (logs/hash_geom/abba_summary.txt, logs/ld, logs/final2).

Affine combiner, equal-degree form (paper eq. 5.1): w = g + (alpha + beta z)(f + theta g), challenges theta, alpha, beta.
Per fold round, Thm 5.1 / (5.4)-(5.5) and Thm 5.2 (interleaving, no factor in the number of rows, r * eps per level):
  eps_aff = 4/(eta q) + 2^14 n^2/(rho^3 eta^10 q^2)                  [P Thm 1.1; needs n eta^2 >= 4/rho, A = ceil((sqrt rho + eta) n)]
  + l0/q   (degree test in theta, (5.4))                             [P Thm 5.1]
  + 3 l0/q (claim binding of OUR 8-value lane-dependent-kernel round, degree-3 residual in (theta, alpha, beta, omega)) [ours]
  + 2L/q   ([Z] masked-sumcheck eps_pil term, kept for the masks)     [Z, conservative]
Agreement loss: one coordinate per round (s = 1), so a level with mu affine rounds is queried at threshold A + mu [P Thm 5.2].
Degree growth: one per round, the folded message has K + mu coefficients; the next level's carried rows absorb it [ours].

Run: python3 -I -B affine_ledger.py   (writes affine_ledger_output.json and prints the tables)
"""
import importlib.util
import itertools
import json
import math
import pathlib
from dataclasses import dataclass, asdict
from fractions import Fraction as Q

HERE = pathlib.Path(__file__).resolve().parent
X86 = HERE.parents[1]
spec = importlib.util.spec_from_file_location("ld_model", X86 / "ld_model.py")
ld = importlib.util.module_from_spec(spec)
spec.loader.exec_module(ld)
M = ld.M
q = 2.0**128
FIELD = 2**128
CAP = 500_000
TARGET = 100.5
NODE = 28

# ---------------------------------------------------------------------------------------------------- measured anchors [M]
# zx6-hg / zx6-comb opening detail (logs/hash_geom/abba_summary.txt, H column), LD build (L column), final2 stage medians.
GRIND19 = 0.39          # ms per 19-bit query-grinding round (H: 0.39/0.39/0.43/0.36)
L0_COMMIT = 29.6 + 2.7  # ms, commitment transform + leaves (final2, zx6-comb); scaled by L0 cells [E]
KUPD1_320 = 3.23        # ms, L1 kernel update for 320 L0 queries; scaled by t0 [E]
OANS0_320 = 0.20        # ms, O_0 query answers for 320 queries
L1_ENC = 2.95           # ms, L1 encode 16 lanes n = 2^17 (H); scaled by n*m [E]
L1_TREE = 0.40          # ms, L1 leaves+tree n = 2^17 (H)
L1_FOLD = 1.89          # ms, L1 fold stage 49,329 x 16 (H)
L2_ENC = {16384: 0.61, 8192: 0.30}   # ms (H at 2^14 C=12; L at 2^13)
L2_TREE = {16384: 0.40, 8192: 0.20}
KUPD2_156 = 0.80        # ms, L2 kernel update over 156 L1 queries on 2^17 (H)
L2_FOLD = 0.50
KUPD3_114 = 0.30
L3_FOLD = 0.10
OOD_MS = {1: 0.66, 2: 0.20, 3: 0.02}  # ms, OOD answer + kernel term at the switch into level i (L column; L3 ~0)
AFFINE_FOLD_FACTOR = (1.5, 2.0, 2.5)  # [E] fold-stage cost multiplier for an affine level (8 inner products + S-shift vs 3)


def log2(x):
    return math.log2(x) if x > 0 else -math.inf


@dataclass
class Lv:
    mu: int
    b: int
    c: int
    kap: int
    t: int
    n: int
    k: int
    eta: float = None      # None = unique decoding radius
    e: int = 0
    L: int = 1
    tood_in: int = 0
    affine: bool = False
    gf: int = 0            # fold grinding (scalar LD only; affine never needs it here)

    @property
    def g(self):           # agreement loss / degree growth of this level's folds
        return self.mu if self.affine else 0

    def plain(self):
        return M["Level"](self.mu, self.b, self.c, self.kap, self.t, self.n, self.k)


# ---------------------------------------------------------------------------------------------------- affine round error
def johnson_list(n, A, d):
    """|{codewords of degree <= d agreeing with a word on >= A coords}| <= floor(n (A - d)/(A^2 - n d)) (pairwise Johnson)."""
    if A * A <= n * d:
        return None
    return max(1, (n * (A - d)) // (A * A - n * d))


def affine_round(n, A, d):
    """[P Thm 1.1, Thm 5.1] for one equal-degree affine round with output degree bound d, agreement threshold A.
    Returns (eps_aff, l0, eta, ok) where ok checks 0 < eta < 1 - sqrt(rho) and n eta^2 >= 4/rho."""
    rho = d / n
    eta = A / n - math.sqrt(rho)   # largest eta with ceil((sqrt rho + eta) n) <= A
    ok = 0 < eta < 1 - math.sqrt(rho) and n * eta * eta >= 4 / rho
    if eta <= 0:
        return math.inf, None, eta, False
    eps = 4 / (eta * q) + 2**14 * n * n / (rho**3 * eta**10 * q * q)
    l0 = johnson_list(n, A - 1, d)
    return eps, l0, eta, ok and l0 is not None


def fold_terms(x, mode):
    """Error of one level's mu fold rounds (before fold grinding).
    scalar UD, mode 'model': model.py's ((2^mu/2^j) n + 2)/q ([Z] Lemma 3.20, K-factor).
    scalar UD, mode 'jo26' : (2 n + 2)/q per round ([Z] Lemma 3.20 remark, factor 2 via [Jo26]) [ledger tightening only].
    scalar LD              : ld_model ([BCHKS] Thm 4.6, printed m).
    affine                 : see module docstring."""
    if not x.affine:
        if x.eta is None:
            if mode == "jo26":
                return sum(2 * x.n + 2 for _ in range(x.mu)) / FIELD, {}
            return sum(((1 << x.mu) // (1 << j)) * x.n + 2 for j in range(1, x.mu + 1)) / FIELD, {}
        a = ld.a46(x.n, x.k, x.e, "printed")
        return (x.L + x.mu * (2 * a + 2 * x.L)) / FIELD, {}
    A = x.n - x.e
    tot = x.L / FIELD
    info = dict(A=A, rounds=[])
    for j in range(1, x.mu + 1):
        d = x.k - 1 + j
        eps, l0, eta, ok = affine_round(x.n, A, d)
        if not ok:
            return math.inf, dict(A=A, fail=f"round {j}: eta {eta:.4f} or n eta^2 < 4/rho or no Johnson list")
        tot += eps + l0 / FIELD + 3 * l0 / FIELD + 2 * x.L / FIELD
        info["rounds"].append(dict(eta=round(eta, 5), l0=l0, log2_eps_aff=round(log2(eps), 2)))
    return tot, info


# ---------------------------------------------------------------------------------------------------- shapes
def make_level(b, c, n, mu, lam, eta, rule2, affine):
    kap = 1
    while True:
        r2 = rule2 or kap > (b & -b)
        pad_at = M["next_power_two"](b + c) if r2 else b + c
        if r2 and kap > pad_at:
            return None
        k = pad_at + kap
        if k >= n:
            return None
        e = ld.ud_radius(n, k) if eta is None else ld.johnson_radius(n, k, eta)
        if e is None:
            return None
        g = mu if affine else 0
        if e - g <= 0:
            return None
        t = ld.min_t(n, e - g, lam)      # queries test the threshold A + g (agreement loss) [P Thm 5.2]
        if t <= kap:
            return Lv(mu, b, c, kap, t, n, k, eta, e, ld.list_size(n, k, e), 0, affine)
        kap = t


@dataclass
class Cfg:
    name: str
    b0: int                   # level-0 body rows (32 lanes)
    c0: int                   # level-0 carried rows
    domains: tuple
    eta_later: tuple = (None, None, None)   # per level 1..3; None = UD
    tood: int = 1             # OOD samples per switch into an LD level (0 = our no-OOD variant)
    affine: tuple = (False, False, False, False)
    fold_mode: str = "model"  # scalar UD fold-term convention
    front: int = 247 + 2**12 + 19
    front_cells: int = 257
    pow_bits: int = 19


def build(cfg, lam):
    levels = []
    for i, n in enumerate(cfg.domains):
        mu = 5 if i == 0 else 4
        aff = cfg.affine[i]
        eta = None if i == 0 else cfg.eta_later[i - 1]
        if i == 0:
            b, c = cfg.b0, cfg.c0
        else:
            p = levels[-1]
            rood = cfg.tood if eta is not None else 0
            b = p.b // 16
            c = math.ceil((p.k + p.g - p.b + rood) / 16)   # degree growth p.g lands in the carried rows [ours]
        lv = make_level(b, c, n, mu, lam, eta, i == len(cfg.domains) - 1, aff)
        if lv is None:
            return None
        if i > 0 and eta is not None:
            lv.tood_in = cfg.tood
        levels.append(lv)
    extra_coins = sum(5 * x.mu for x in levels if x.affine)   # 7 masked values per affine round instead of 2 [ours]
    kap = 1
    while True:                                              # model.w2_for with the extra mask coins
        k = kap + 129 + 2 * sum(x.mu for x in levels) + extra_coins
        n = 2048
        if k >= n:
            return None
        t = M["min_queries"](n, k, lam)
        if t <= kap:
            w2 = M["W2"](k, n, t)
            break
        kap = t
    return levels, w2


def ledger(cfg, levels, w2, pow_bits):
    terms = {"front": cfg.front * levels[0].L / FIELD}
    tot = terms["front"]
    info = {}
    for i, x in enumerate(levels):
        f, inf = fold_terms(x, cfg.fold_mode)
        if x.gf:
            f /= 2**x.gf
        terms[f"fold{i}"] = f
        info[f"fold{i}"] = inf
        tot += f
        if i + 1 < len(levels):
            nx = levels[i + 1]
            o = 0.0
            Lq = 1
            if nx.eta is not None:
                if cfg.tood > 0:
                    N = (1 << nx.mu) * nx.k
                    eps = max(((N - 1) / q) ** cfg.tood, 1 / (q**cfg.tood - 1))
                    o = nx.L**2 / 2 * eps                              # [Z] Lemma 9.1 / 9.11
                else:
                    Lq = nx.L                                          # no OOD: union over the next oracle's list [ours]
            terms[f"ood{i}"] = o
            surv = 2 ** (x.t * log2((x.n - x.e + x.g) / x.n))
            qerr = Lq * surv / 2**pow_bits[i] + nx.L * (x.t + nx.tood_in + 1) / FIELD
            terms[f"query{i}"] = qerr
            tot += o + qerr
    last = levels[-1]
    d2 = Q((w2.n - w2.k) // 2, w2.n)
    terms["base"] = ((last.n if last.eta is None else 0) + last.L + w2.n + 1) / FIELD
    lastq = 2 ** (last.t * log2((last.n - last.e + last.g) / last.n))
    terms["query_last_w2"] = max(lastq, float((1 - d2) ** w2.t)) / 2**pow_bits[-1]
    tot += terms["base"] + terms["query_last_w2"]
    return -log2(tot), terms, info


def hashes(levels, w2):
    roots = len(M["forest_parts"](levels[0].n)) + len(levels)
    h = roots + M["forest_max_siblings"]([w2.n], w2.t)
    for i, x in enumerate(levels):
        parts = M["forest_parts"](x.n) if i == 0 else [x.n]
        h += M["forest_max_siblings"](parts, x.t)
    return h


def proof_bytes(cfg, levels, w2):
    M["FRONT_CELLS"] = cfg.front_cells
    e, mx = M["proof_bytes"]([x.plain() for x in levels], w2)
    extra = 16 * sum(x.tood_in for x in levels if cfg.tood > 0)
    extra += 80 * sum(x.mu for x in levels if x.affine)      # 5 more cells per affine round [ours]
    extra += 8 * sum(x.mu for x in levels if x.gf)
    h = hashes(levels, w2)
    return round(e + extra - (32 - NODE) * h * (e / mx)), mx + extra - (32 - NODE) * h


def time_delta(cfg, levels, ref, factor):
    """[E] change of prover time vs the zx6-comb reference shape (all scalar UD) in ms; grinding at cfg.pow_bits."""
    d = {}
    l0 = levels[0].n * 32
    d["L0 commit (transform+leaves) ~ cells"] = L0_COMMIT * (l0 / (ref[0].n * 32) - 1)
    d["L1 kernel update + O_0 answers ~ t0"] = (KUPD1_320 + OANS0_320) * (levels[0].t - ref[0].t) / 320
    d["L1 encode+tree ~ n1"] = (L1_ENC + L1_TREE) * (levels[1].n / ref[1].n - 1)
    d["L2 encode+tree"] = (L2_ENC.get(levels[2].n, 0.61 * levels[2].n / 16384) + L2_TREE.get(levels[2].n, 0.4 * levels[2].n / 16384)
                           - L2_ENC[16384] - L2_TREE[16384])
    d["L2 kernel update ~ t1"] = KUPD2_156 * (levels[1].t - ref[1].t) / 156
    d["L3 kernel update ~ t2"] = KUPD3_114 * (levels[2].t - ref[2].t) / 114
    folds = [None, L1_FOLD * levels[1].k / ref[1].k, L2_FOLD * levels[2].k / ref[2].k, L3_FOLD]
    d["affine fold overhead"] = sum((factor - 1) * folds[i] for i in (1, 2, 3) if levels[i].affine)
    d["OOD answers + kernel terms"] = sum(OOD_MS[i] for i in (1, 2, 3) if levels[i].eta is not None and cfg.tood > 0)
    d["query grinding"] = 4 * GRIND19 * (2.0 ** (cfg.pow_bits - 19) - 1)
    return d


def solve(cfg):
    for lam in range(80, 101):
        r = build(cfg, lam)
        if r is None:
            continue
        levels, w2 = r
        bits, terms, info = ledger(cfg, levels, w2, [cfg.pow_bits] * len(levels))
        if bits > TARGET:
            exp, mx = proof_bytes(cfg, levels, w2)
            return dict(levels=levels, w2=w2, lam=lam, bits=bits, terms=terms, info=info, exp=exp, max28=mx)
    return None


def row(cfg, ref=None):
    s = solve(cfg)
    if s is None:
        return dict(name=cfg.name, result=None)
    lv = s["levels"]
    out = dict(name=cfg.name, domains=list(cfg.domains), eta_later=cfg.eta_later, tood=cfg.tood,
               affine=list(cfg.affine), fold_mode=cfg.fold_mode, pow=cfg.pow_bits, lam_q=s["lam"],
               bits=round(s["bits"], 3), queries=[x.t for x in lv], w2_t=s["w2"].t, w2_k=s["w2"].k,
               dims=[x.k for x in lv], carried=[x.c for x in lv], lists=[x.L for x in lv],
               radii=[round(x.e / x.n, 5) for x in lv], expected28=s["exp"], max28=s["max28"],
               fits=s["max28"] < CAP, l0_cells=lv[0].n * 32, later_cells=sum(x.n * 16 for x in lv[1:]),
               terms_log2={k: round(log2(v), 2) for k, v in s["terms"].items()},
               affine_rounds={k: v for k, v in s["info"].items() if v})
    if ref is not None:
        for f in AFFINE_FOLD_FACTOR:
            d = time_delta(cfg, lv, ref, f)
            out[f"dt_ms_factor{f}"] = round(sum(d.values()), 2)
        out["dt_items_central"] = {k: round(v, 2) for k, v in time_delta(cfg, lv, ref, 2.0).items() if abs(v) > 0.005}
    return out


COMB = (1179648, 131072, 16384, 2048)
CS_FRONT = 247 + 2**12 + 19 + round(2**128 * 2.0**-115.95)   # carry-save Gate B adds 2^-115.95 (logs/carry_save/gateB_budget.log)


def main():
    out = {"status": "MODEL ARITHMETIC (sizing ledger), not a proof; time deltas are ESTIMATES from measured stage medians"}
    ref = solve(Cfg("ref", 786432, 9, COMB))["levels"]

    rows = []
    # A. controls and ledger-only changes on the zx6-comb shape
    rows.append(row(Cfg("A0 zx6-comb control (scalar UD, model.py fold terms)", 786432, 9, COMB), ref))
    rows.append(row(Cfg("A1 comb + Jo26 factor-2 UD fold terms (no protocol change)", 786432, 9, COMB, fold_mode="jo26"), ref))
    rows.append(row(Cfg("A2 comb, affine L1-L3 (UD), L0 scalar", 786432, 9, COMB, affine=(False, True, True, True)), ref))
    rows.append(row(Cfg("A3 comb, affine all levels (UD)", 786432, 9, COMB, affine=(True, True, True, True)), ref))
    for p in (18, 17, 16):
        rows.append(row(Cfg(f"A4 comb + Jo26, pow {p}", 786432, 9, COMB, fold_mode="jo26", pow_bits=p), ref))
        rows.append(row(Cfg(f"A5 comb affine all levels, pow {p}", 786432, 9, COMB, affine=(True,) * 4, pow_bits=p), ref))
    # B. LD at later levels with affine folds (no fold grinding); per-level Johnson slack because the theorem needs
    #    n eta^2 >= 4/rho (small levels need large eta).  UD where None.
    grid = []
    l0doms = [f * 32768 for f in (32, 33, 34, 35, 36)]
    E1, E2, E3 = (None, .02, .025, .035, .05), (None, .035, .05, .075, .1), (None, .1, .125, .15)
    for d0, d1, d2, d3 in itertools.product(l0doms, (65536, 131072), (8192, 16384), (1024, 2048)):
        for etas in itertools.product(E1, E2, E3):
            if etas == (None, None, None):
                continue
            for tood in (0, 1, 2):
                cfg = Cfg(f"B L0 {d0 // 32768}/64 eta{etas} tood{tood}", 786432, 9, (d0, d1, d2, d3), etas, tood,
                          (False, True, True, True))
                r = row(cfg, ref)
                if r.get("result", 1) is not None and r["fits"]:
                    grid.append(r)
    # C. UD later levels, scalar or affine, domain grid (does the ledger gain alone let a smaller L0 fit?)
    for d0, d1, d2, d3 in itertools.product(l0doms, (65536, 131072, 262144), (8192, 16384), (1024, 2048)):
        for fm in ("model", "jo26"):
            for aff in ((False, True, True, True), (False, False, False, False), (True, True, True, True)):
                cfg = Cfg(f"C L0 {d0 // 32768}/64 UD {fm} aff{''.join(str(int(x)) for x in aff)}", 786432, 9,
                          (d0, d1, d2, d3), (None,) * 3, 1, aff, fm)
                r = row(cfg, ref)
                if r.get("result", 1) is not None and r["fits"]:
                    grid.append(r)
    best = sorted(grid, key=lambda r: r["dt_ms_factor2.0"])
    out["controls"] = rows
    for r in grid:   # upper bound on the gain: the same profile with ZERO affine fold overhead
        r["dt_ms_zero_affine_overhead"] = round(sum(v for k, v in r["dt_items_central"].items() if k != "affine fold overhead"), 2)
    out["grid_best_zero_overhead"] = sorted(grid, key=lambda r: r["dt_ms_zero_affine_overhead"])[:5]
    out["grid_fitting_count"] = len(grid)
    out["grid_best"] = best[:25]
    out["grid_best_by_family"] = {}
    fams = {"B tood0 (no OOD, our argument)": lambda r: r["name"].startswith("B") and r["tood"] == 0,
            "B tood1": lambda r: r["name"].startswith("B") and r["tood"] == 1,
            "B tood2": lambda r: r["name"].startswith("B") and r["tood"] == 2,
            "C scalar UD": lambda r: r["name"].startswith("C") and "aff0000" in r["name"],
            "C affine L1-3 UD": lambda r: r["name"].startswith("C") and "aff0111" in r["name"],
            "C affine all UD": lambda r: r["name"].startswith("C") and "aff1111" in r["name"]}
    for k, f in fams.items():
        sel = [r for r in grid if f(r)]
        if sel:
            out["grid_best_by_family"][k] = min(sel, key=lambda r: r["dt_ms_factor2.0"])
            out["grid_best_by_family"][k + " | smallest L0"] = min(sel, key=lambda r: (r["l0_cells"], r["dt_ms_factor2.0"]))
    # D. carry-save candidate geometry (logs/carry_save/gateB_budget.log: B0 = 2^19 rows, C0ROWS 21, 642 front cells)
    cs = []
    for d0 in (786432, 720896, 655360, 1048576):
        for d1, d2, d3 in itertools.product((65536, 131072), (8192, 16384), (1024, 2048)):
            for eta, tood, aff in [((None,) * 3, 1, (False,) * 4), ((None,) * 3, 1, (False, True, True, True)),
                                   ((0.035, 0.075, None), 1, (False, True, True, True)),
                                   ((0.035, 0.075, None), 0, (False, True, True, True))]:
                cfg = Cfg(f"D carry-save L0 n={d0} eta={eta} tood={tood} aff={int(aff[1])}", 524288, 21, (d0, d1, d2, d3),
                          eta, tood, aff, "model", CS_FRONT, 642)
                r = row(cfg)
                if r.get("result", 1) is not None:
                    cs.append(r)
    out["carry_save"] = sorted([r for r in cs if r["fits"]], key=lambda r: (r["l0_cells"] + r["later_cells"], r["max28"]))[:12]
    out["carry_save_min_l0_by_variant"] = {}
    for key in ("eta=(None, None, None) tood=1 aff=0", "eta=(None, None, None) tood=1 aff=1",
                "eta=(0.035, 0.075, None) tood=1 aff=1", "eta=(0.035, 0.075, None) tood=0 aff=1"):
        sel = [r for r in cs if r["fits"] and key in r["name"]]
        if sel:
            out["carry_save_min_l0_by_variant"][key] = min(sel, key=lambda r: (r["l0_cells"], r["later_cells"]))
    (HERE / "affine_ledger_output.json").write_text(json.dumps(out, indent=1, default=str))

    def short(r):
        if r.get("result", 1) is None:
            return f"{r['name']}: no profile"
        dt = f" dt(E) {r.get('dt_ms_factor1.5','-')}/{r.get('dt_ms_factor2.0','-')}/{r.get('dt_ms_factor2.5','-')} ms" if "dt_ms_factor2.0" in r else ""
        return (f"{r['name']}: q {r['queries']} W2 {r['w2_t']} lists {r['lists']} bits {r['bits']} lam {r['lam_q']} "
                f"max28 {r['max28']} {'ok' if r['fits'] else 'OVER'} cells {r['l0_cells']/1e6:.2f}M+{r['later_cells']/1e6:.2f}M{dt}")
    print(out["status"])
    print("\nA. CONTROLS / LEDGER-ONLY (zx6-comb shape)")
    for r in rows:
        print(" ", short(r))
        print("     terms", r.get("terms_log2"))
    print(f"\nB/C. GRID: {len(grid)} fitting profiles; 12 best by central dt (affine fold factor 2.0):")
    for r in best[:12]:
        print(" ", short(r))
        print("     ", r["dt_items_central"])
    print("\nUPPER BOUND: best profiles if the affine folds cost NOTHING extra (dt without the affine fold overhead):")
    for r in out["grid_best_zero_overhead"]:
        print("  ", r["dt_ms_zero_affine_overhead"], "ms |", short(r))
    print("\nbest per family:")
    for k, r in out["grid_best_by_family"].items():
        print(" ", k, short(r))
        print("     ", r["dt_items_central"])
    print("\nD. CARRY-SAVE GEOMETRY (B0 = 2^19 x 32 lanes, C0 21, front cells 642): smallest L0 per variant")
    for k, r in out["carry_save_min_l0_by_variant"].items():
        print(" ", k, short(r))


if __name__ == "__main__":
    main()
