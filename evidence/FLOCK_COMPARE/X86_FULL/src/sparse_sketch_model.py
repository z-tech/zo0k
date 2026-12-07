#!/usr/bin/env python3
"""Sparse-sketch (Bolt-style) level-0 code for Zook: distance, queries, privacy pads, proof bytes, traffic.

MODELED / COUNTED ARITHMETIC ONLY.  No prover, encoder or serializer was built or run.
Labels used in the printed output: [C] counted from parameters/formulas, [Mod] sizing-model output,
[E] estimate (assumption stated).  See ../SPARSE_SKETCH.md for the argument and sources.

Code (per lane, 32 lanes interleaved as today):
    x in F^m (m = 786,758 message rows incl. 320 pad + 6 carried rows, rounded up to a multiple of d/c),
    s = H x in F^M, M = m c / d, H sparse biregular (left degree c, right degree d), coefficients in GF(256)
        drawn as in bolt-rs src/expander/mod.rs::new_with_rng (configuration model: each input repeated c
        times, random permutation, chunks of d, independent uniform NONZERO coefficient per edge),
    codeword = (x, RS_F128(s)) of length N = m + n_rs, RS over F = GF(2^128) of dimension M on n_rs points.

Distance (exact reductions, [C]):
  * subfield basis: F128 is a 16-dim GF(256)-space (8 | 128).  Write x = sum_j x_j beta_j, x_j in GF(256)^m.
    H has GF(256) entries so H x = sum_j (H x_j) beta_j, hence Hx = 0 iff H x_j = 0 for all j, and
    supp(x) = union supp(x_j).  So min weight of ker_F128(H) = min weight of ker_GF256(H) =: d_ker.
  * codeword weight: Hx = 0, x != 0  -> weight = wt(x) >= d_ker;
                     Hx != 0         -> weight >= 1 + (n_rs - M + 1)   (RS over F128 is MDS).
    D = min(d_ker, n_rs - M + 2);  gamma = D / N.

Finite-length failure bound for d_ker (first moment over Bolt's random construction, [C] formula):
    E[#nonzero kernel vectors of weight l] = C(m,l) (q-1)^l * Pr[H x = 0]   for a fixed x of weight l.
    With independent uniform nonzero edge coefficients, every edge term h_e x_i is uniform nonzero, so a
    constraint receiving j edges from supp(x) vanishes with prob p_j = (1 + (-1)^j (q-1)^(1-j)) / q.
    Configuration model: the c*l edges of supp(x) occupy a uniform c*l-subset of the M*d slots, hence
        Pr[Hx=0] = [z^{cl}] g(z)^M / C(Md, cl),  g(z) = sum_j C(d,j) p_j z^j = ((1+z)^d + (q-1)(1-z/(q-1))^d)/q.
    All coefficients of g are >= 0, so [z^k] g^M <= g(z)^M / z^k for every z > 0 (Chernoff / saddle bound):
    a rigorous upper bound.  Scalar multiples coincide in "exists", so
        Pr[d_ker <= w] <= sum_{l=2..w} E_l / (q-1).
    For l <= EXACT_L the coefficient is computed exactly (log-domain truncated power; all terms positive).

Run: python3 -I -B src/sparse_sketch_model.py   (writes src/sparse_sketch_model_output.json)
"""
import json
import math
import pathlib


HERE = pathlib.Path(__file__).resolve().parent
X86 = HERE.parent
import importlib.util

_spec = importlib.util.spec_from_file_location("ld_model", X86 / "ld_model.py")
LD = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(LD)
MM = LD.M                                     # model.py functions (oracle_bytes, forest_parts, ...)

Q = 256                                       # coefficient field GF(2^8)
LN = math.log
CAP = 500_000
LAM_Q = 84.0                                  # today's L0 query error: (1 - 196445/1179648)^320 = 2^-84.0 [C]
EXACT_L = 24


# ------------------------------------------------------------------------------------------------
# Kernel distance of the random GF(256) biregular sketch
# ------------------------------------------------------------------------------------------------
def lbinom(n, k):
    return math.lgamma(n + 1) - math.lgamma(k + 1) - math.lgamma(n - k + 1)


def _lae(a, b):
    if a == -math.inf:
        return b
    if b == -math.inf:
        return a
    m_ = max(a, b)
    return m_ + math.log(math.exp(a - m_) + math.exp(b - m_))


def _parts(t, d, q):
    """ln A, ln B with A = (1+z)^d, B = (q-1)(1-z/(q-1))^d, z = e^t < q-1."""
    z = math.exp(t)
    la = d * math.log1p(z)
    lb = math.log(q - 1) + d * math.log1p(-z / (q - 1))
    return z, la, lb


def chernoff_coeff(M, d, k, q=Q):
    """ln min_{z>0} g(z)^M z^-k, an upper bound on ln [z^k] g(z)^M.  f(t) = M ln g(e^t) - k t is convex in t;
    bisection on f'(t) = M z g'(z)/g(z) - k over t in (-60, ln(q-1)).  If the minimiser lies at the boundary
    the boundary value is still a valid upper bound."""
    def fp(t):
        z, la, lb = _parts(t, d, q)
        mx = max(la, lb)
        A, B = math.exp(la - mx), math.exp(lb - mx)
        return M * d * (A * z / (1 + z) - B * z / (q - 1 - z)) / (A + B) - k
    lo, hi = -60.0, math.log(q - 1) - 1e-9
    for _ in range(90):
        mid = (lo + hi) / 2
        if fp(mid) < 0:
            lo = mid
        else:
            hi = mid
    t = (lo + hi) / 2
    z, la, lb = _parts(t, d, q)
    return M * (_lae(la, lb) - math.log(q)) - k * t


def exact_coeffs(M, d, K, q=Q):
    """ln [z^k] g(z)^M for k = 0..K (log-domain truncated power by squaring; all terms positive)."""
    base = [-math.inf] * (K + 1)
    for j in range(min(d, K) + 1):
        pj = (1 + (-1) ** j * (q - 1) ** (1 - j)) / q
        if pj > 0:
            base[j] = lbinom(d, j) + math.log(pj)

    def mul(A, B):
        out = [-math.inf] * (K + 1)
        for i, ai in enumerate(A):
            if ai == -math.inf:
                continue
            for j in range(K + 1 - i):
                bj = B[j]
                if bj != -math.inf:
                    out[i + j] = _lae(out[i + j], ai + bj)
        return out

    res = [-math.inf] * (K + 1)
    res[0] = 0.0
    e = M
    while e:
        if e & 1:
            res = mul(res, base)
        e >>= 1
        if e:
            base = mul(base, base)
    return res


def kernel_union(m, c, d, q=Q, exact_l=EXACT_L):
    """Rows (l, log2 E_l/(q-1), log2 cumulative union bound on Pr[d_ker <= l]) for l = 2.. until the cumulative
    bound exceeds 2^+10."""
    M = m * c // d
    assert M * d == m * c
    ex = exact_coeffs(M, d, c * exact_l, q)
    out, cum = [], -math.inf
    lMd = M * d
    for l in range(2, m):
        k = c * l
        coeff = ex[k] if l <= exact_l else chernoff_coeff(M, d, k, q)
        le = lbinom(m, l) + (l - 1) * math.log(q - 1) + coeff - lbinom(lMd, k)
        cum = _lae(cum, le)
        out.append((l, le / LN(2), cum / LN(2)))
        if cum / LN(2) > 10:
            break
    return out


def certified_dker(rows, target_log2):
    best = 1
    for l, _, cum in rows:
        if cum <= target_log2:
            best = l + 1                      # Pr[d_ker <= l] <= 2^target  =>  d_ker >= l+1 w.p. >= 1-2^target
        else:
            break
    return best


def hq(x, q=Q):
    return (x * math.log(q - 1) - x * math.log(x) - (1 - x) * math.log1p(-x)) / math.log(q)


def gv(rate_red, q=Q):
    """relative distance x with H_q(x) = rate_red (random linear code with redundancy rate_red)."""
    lo, hi = 1e-12, 1 - 1 / q
    for _ in range(200):
        mid = (lo + hi) / 2
        if hq(mid, q) < rate_red:
            lo = mid
        else:
            hi = mid
    return lo


# ------------------------------------------------------------------------------------------------
# Queries and bytes
# ------------------------------------------------------------------------------------------------
def queries(err, lam=LAM_Q):
    return math.ceil(lam / -math.log2(err))


def l0_bytes(N, t, lanes, want_max=True):
    """model.py oracle_bytes (16 B cells, 16 B salt per leaf, 32 B siblings, forest over binary parts of N).
    Returns (expected, maximum).  The forest-maximum DP is O(parts t^2); for t > 1500 the maximum is not
    computed (None).  Expected bytes are LOWER than the maximum, so using them for a rejection is conservative."""
    parts = MM["forest_parts"](N)
    if want_max and t <= 1500:
        return MM["oracle_bytes"](N, t, lanes, parts)
    exp_siblings = sum((part // (1 << layer)) * ((1 - (1 << layer) / N) ** t - (1 - (2 << layer) / N) ** t)
                       for part in parts for layer in range(part.bit_length() - 1))
    exp_distinct = N * -math.expm1(t * math.log1p(-1 / N))
    return exp_distinct * (16 * lanes + 16) + 32 * exp_siblings, None


def rest_of_proof(lanes, regime):
    """Modeled proof bytes of everything except the L0 oracle openings, for today's RS L0 shape."""
    if lanes == 32:
        doms = [1179648, 262144, 16384, 2048]
        r = LD.solve(32, 9, None, None if regime == "UD" else 0.035, 2, "printed", domains=doms)
    else:
        r = LD.solve(lanes, 9, None, None if regime == "UD" else 0.035, 2, "printed")
    n0, t0 = r["domains"][0], r["queries"][0]
    e0, m0 = l0_bytes(n0, t0, lanes)
    return dict(lanes=lanes, regime=regime, total_max=r["maximum"], l0_max=m0, rest_max=r["maximum"] - m0,
                total_exp=r["expected"], rest_exp=r["expected"] - e0, t0=t0, n0=n0, bits=r["bits"])


def q_cap(N, lanes, rest_exp):
    """Largest t with EXPECTED L0 bytes + expected rest <= CAP.  Optimistic (the project's cap convention uses the
    modeled maximum), so the true allowance is at most this."""
    lo, hi = 1, 20000
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if l0_bytes(N, mid, lanes, want_max=False)[0] + rest_exp <= CAP:
            lo = mid
        else:
            hi = mid - 1
    return lo


def main():
    out = {"status": "modeled/counted arithmetic only; nothing built or run"}
    m_raw = 786_758                                   # K0 rows today (OPENING_DESIGN 1.2) [C]
    n0_today, t0_today = 1_179_648, 320
    e_today = (n0_today - m_raw) // 2
    out["today"] = dict(m=m_raw, n0=n0_today, t0=t0_today, ud_radius=e_today,
                        lam_q=round(-t0_today * math.log2(1 - e_today / n0_today), 3))

    # ---------------- distance: concrete sketches ----------------
    profiles = []
    for (c, d, n_rs) in [(8, 32, 458_752), (8, 32, 393_216), (12, 48, 458_752), (16, 64, 458_752),
                         (8, 64, 262_144), (8, 16, 917_504)]:
        m = math.ceil(m_raw / (d // math.gcd(c, d))) * (d // math.gcd(c, d))
        M = m * c // d
        if n_rs <= M:
            continue
        rows = kernel_union(m, c, d)
        dk40 = certified_dker(rows, -40)
        dk100 = certified_dker(rows, -100)
        N = m + n_rs
        rs_d = n_rs - M + 1
        D100 = min(dk100, rs_d + 1)
        prof = dict(c=c, d=d, m=m, M=M, n_rs=n_rs, rho_rs=round(M / n_rs, 4), N=N, cells_vs_today=round(N / n0_today, 4),
                    dker_2m40=dk40, dker_2m100=dk100, dker_rel_2m100=round(dk100 / m, 5),
                    gv_rel=round(gv(M / m), 5), rs_dist=rs_d, D=D100, gamma=round(D100 / N, 5),
                    small_l=[(l, round(a, 1)) for l, a, _ in rows[:6]])
        profiles.append(prof)
        print(f"[C] c={c} d={d} m={m} M={M} n_rs={n_rs}: d_ker >= {dk100} ({dk100/m:.4f} m) except w.p. 2^-100; "
              f"{dk40} at 2^-40; GV {gv(M/m):.4f}; RS dist {rs_d}; gamma={D100/N:.4f}; N/today={N/n0_today:.3f}")
    out["profiles"] = profiles

    # ---------------- proof bytes ----------------
    rests = {(L, reg): rest_of_proof(L, reg) for L in (8, 16, 32) for reg in ("UD", "LD")}
    out["rest_of_proof"] = {f"{k[0]}/{k[1]}": v for k, v in rests.items()}
    for v in rests.values():
        print(f"[Mod] lanes {v['lanes']} later={v['regime']}: total max {v['total_max']} exp {v['total_exp']}, "
              f"today's L0 max {v['l0_max']} (t0={v['t0']}, n0={v['n0']}), rest max {v['rest_max']} exp {v['rest_exp']}")

    rows = []
    for prof in profiles:
        g = prof["gamma"]
        variants = {
            "Bolt 7.3 faithful: 1-g/3 pool + RS pool 1-(1-rho)/2": queries(1 - g / 3) + queries(1 - (1 - prof["rho_rs"]) / 2),
            "general code, single pool, 1-g/3 (DP23 tensor)": queries(1 - g / 3),
            "optimistic: single pool at UD radius 1-g/2 (no theorem identified)": queries(1 - g / 2),
            "hypothetical Johnson LD: 1-(1-sqrt(1-g)) (no MCA theorem for general codes)": queries(math.sqrt(1 - g)),
        }
        for name, t in variants.items():
            for L in (32, 16, 8):
                m_L = prof["m"] * 32 // L        # same total cells, fewer lanes -> more rows
                N_L = prof["N"] * 32 // L
                e_, mx = l0_bytes(N_L, t, L)
                for reg in ("LD", "UD"):
                    R = rests[(L, reg)]
                    rows.append(dict(c=prof["c"], d=prof["d"], n_rs=prof["n_rs"], gamma=g, rule=name, t0=t, lanes=L,
                                     later=reg, l0_exp=round(e_), total_exp=round(e_ + R["rest_exp"]),
                                     total_max=None if mx is None else round(mx + R["rest_max"]),
                                     fits_exp=e_ + R["rest_exp"] <= CAP, q_allowed_exp=q_cap(N_L, L, R["rest_exp"])))
    out["bytes"] = rows

    # ---------------- Singleton-limited best case at today's cell count ----------------
    # gamma <= min(dker, n_rs - M)/N with dker <= M (Singleton for the kernel), n_rs = N - m:
    # maximise over M at N = 1.5 m: gamma* = max_M min(M, N - m - M)/N = (N - m)/(2N) = 1/6.
    best = {}
    for N_over_m in (1.5, 1.75, 2.0, 3.0):
        gstar = (N_over_m - 1) / (2 * N_over_m)
        best[N_over_m] = dict(gamma_singleton=round(gstar, 5),
                              t_UD=queries(1 - gstar / 2), t_third=queries(1 - gstar / 3),
                              t_johnson=queries(math.sqrt(1 - gstar)))
        for L in (32, 16, 8):
            N_L = round(m_raw * 32 // L * N_over_m)
            ex_ = l0_bytes(N_L, best[N_over_m]["t_UD"], L, want_max=False)[0]
            best[N_over_m][f"lanes{L}_total_exp_at_t_UD_LDlater"] = round(ex_ + rests[(L, "LD")]["rest_exp"])
            best[N_over_m][f"lanes{L}_q_allowed_exp_LDlater"] = q_cap(N_L, L, rests[(L, "LD")]["rest_exp"])
    out["singleton_best"] = best
    print("\n[C] Singleton-limited best gamma (any sparse sketch, any field) and resulting queries:")
    for k, v in best.items():
        print(f"   N/m={k}: {v}")

    # ---------------- frontier: GV-limited kernel, any compression a = M/m, codeword N = r m ----------------
    # delta_ker <= GV_256(a) (random-linear-code value; the certified sparse values above sit 1-8% below it).
    # uniform queries: gamma = min(GV(a), r-1-a) / r.
    # weighted queries (fraction mu on the systematic part, chosen optimally): a kernel word is hit w.p.
    #   >= mu GV(a), a non-kernel word w.p. >= (1-mu)(r-1-a)/(r-1); best mu gives 1/(1/GV + (r-1)/(r-1-a)).
    rules = {"delta/3 (DP23 tensor; Bolt's general-code rule)": 3, "delta/2 (UD radius; no theorem identified)": 2}
    frontier = []
    for r_ in [1.25, 1.5, 1.75, 2.0, 2.25, 2.5, 3.0]:
        for wname, weighted in (("uniform", False), ("weighted", True)):
            best_g, best_a = 0, None
            for i in range(1, 400):
                a_ = (r_ - 1) * i / 400
                g_ = gv(a_) if a_ < 1 else 1 - 1 / Q
                if weighted:
                    val = 1 / (1 / g_ + (r_ - 1) / (r_ - 1 - a_)) if r_ - 1 - a_ > 0 else 0
                else:
                    val = min(g_, r_ - 1 - a_) / r_
                if val > best_g:
                    best_g, best_a = val, a_
            for rname, div in rules.items():
                t_ = queries(1 - best_g / div)
                row = dict(r=r_, queries=wname, rule=rname, a=round(best_a, 4), dist=round(best_g, 4), t0=t_)
                for L in (32, 16, 8):
                    N_L = round(m_raw * 32 // L * r_)
                    ex_ = l0_bytes(N_L, t_, L, want_max=False)[0] + rests[(L, "LD")]["rest_exp"]
                    row[f"exp_total_{L}"] = round(ex_)
                frontier.append(row)
    out["frontier"] = frontier
    print("\n[C/Mod] frontier (GV-limited kernel, best compression a, LD later levels, EXPECTED bytes):")
    for row in frontier:
        fit = [L for L in (32, 16, 8) if row[f"exp_total_{L}"] <= CAP]
        print(f"   N/m={row['r']:<5} {row['queries']:<8} {row['rule'][:26]:<26} a={row['a']:<7} dist={row['dist']:<7} "
              f"t0={row['t0']:>5}  exp bytes 32/16/8 lanes = {row['exp_total_32']}/{row['exp_total_16']}/{row['exp_total_8']}"
              f"  fits: {fit or 'none'}")

    # ---------------- P2: the frontier point made concrete (16 lanes, a = 1/2, N ~ 2m, weighted queries) -------
    m16 = 2 * m_raw                                     # 1,573,516 rows of 16 lanes (same 25.17 M cells + pads)
    c2, d2 = 8, 16
    M2 = m16 * c2 // d2
    n_rs2 = 24 * 65536                                  # 1,572,864 RS points (rate M2/n_rs2 = 0.5002)
    rows2 = kernel_union(m16, c2, d2)
    dk2 = certified_dker(rows2, -100)
    rsd2 = n_rs2 - M2 + 1
    N2 = m16 + n_rs2
    g_uni = min(dk2, rsd2 + 1) / N2
    g_w = 1 / (m16 / dk2 + n_rs2 / rsd2)               # best weighted split
    mu = (m16 / dk2) / (m16 / dk2 + n_rs2 / rsd2)       # fraction of queries on the systematic part
    p2 = dict(lanes=16, m=m16, c=c2, d=d2, M=M2, n_rs=n_rs2, N=N2, N_over_today_L0=round(N2 / 2359296, 4),
              dker=dk2, dker_rel=round(dk2 / m16, 5), rs_dist=rsd2, gamma_uniform=round(g_uni, 5),
              gamma_weighted=round(g_w, 5), mu_sys=round(mu, 4))
    for rname, div in (("delta/3", 3), ("delta/2 (no theorem)", 2)):
        for gname, g_ in (("uniform", g_uni), ("weighted", g_w)):
            t_ = queries(1 - g_ / div)
            e_, mx = l0_bytes(N2, t_, 16)
            R = rests[(16, "LD")]
            p2[f"{rname}/{gname}"] = dict(t0=t_, total_exp=round(e_ + R["rest_exp"]),
                                         total_max=None if mx is None else round(mx + R["rest_max"]),
                                         sys_queries=round(t_ * (mu if gname == "weighted" else m16 / N2)))
    out["P2"] = p2
    print("\n[C/Mod] P2 (frontier made concrete):", json.dumps(p2, indent=1))

    # ---------------- work and bytes touched [C] (and floors [E] at the measured 96 GB/s read peak, T0) ----------
    def work(name, lanes, m, c, M, n_rs, t_sys, t_rs):
        cell = 16
        row = lanes * cell
        kappa = 1 << max(1, (math.ceil(t_sys) - 1).bit_length())          # power-of-two pad count >= systematic queries
        w = dict(name=name, lanes=lanes, m=m, c=c, M=M, n_rs=n_rs, N=m + n_rs,
                 sketch_macs=c * m * lanes,                       # GF(256) x F128 multiply-adds
                 gather_bytes=c * m * row,                        # pull form: every edge reads one message row
                 gather_floor_ms_E=round(c * m * row / 96e9 * 1e3, 1),
                 syndrome_bytes=M * row,
                 rs_butterflies=round(n_rs / 2 * math.log2(n_rs) * lanes),
                 pad_kappa=kappa,
                 pad_butterflies=round(m / 2 * math.log2(kappa) * lanes),   # t-wise independent systematic mask
                 rs_pad_rows=t_rs,
                 hashed_bytes=(m + n_rs) * (row + 16),
                 leaked_cells_if_unmasked=round(t_sys) * lanes)
        return w
    today = dict(name="today (RS, 32 lanes)", butterflies_C=377_000_000, hashed_bytes=1_179_648 * 528,
                 codeword_bytes=1_179_648 * 512, commitment_ms_M=31.8)
    p1q = [r for r in rows if r["c"] == 8 and r["d"] == 32 and r["n_rs"] == 458_752 and r["lanes"] == 32
           and r["later"] == "LD" and r["rule"].startswith("Bolt")][0]["t0"]
    p1 = profiles[0]
    t_sys1 = p1q * p1["m"] / p1["N"]
    W = [today,
         work("P1 Bolt-style (32 lanes, c=8, d=32)", 32, p1["m"], 8, p1["M"], p1["n_rs"], t_sys1, p1q - t_sys1),
         work("P2 frontier (16 lanes, c=8, d=16)", 16, m16, 8, M2, n_rs2,
              p2["delta/2 (no theorem)/weighted"]["sys_queries"],
              p2["delta/2 (no theorem)/weighted"]["t0"] - p2["delta/2 (no theorem)/weighted"]["sys_queries"])]
    out["work"] = W
    print("\n[C] work / bytes touched:")
    for w in W:
        print("  ", json.dumps(w))

    # weighted-query sensitivity (query systematic part w.p. mu): delta_w = dk (1-rho)/(dk + 1 - rho)
    print("\n[C] concrete profiles, bytes (modeled maximum, 19-bit query grinding kept):")
    for r in rows:
        if r["later"] == "LD":
            print(f"   c={r['c']:>2} d={r['d']:>2} n_rs={r['n_rs']:>7} g={r['gamma']:.4f} lanes={r['lanes']:>2} t0={r['t0']:>5} "
                  f"L0 exp {r['l0_exp']:>9} total exp {r['total_exp']:>9} max {r['total_max']} "
                  f"{'fits' if r['fits_exp'] else 'OVER'} (allowed t0 <= {r['q_allowed_exp']})  [{r['rule'][:44]}]")
    (HERE / "sparse_sketch_model_output.json").write_text(json.dumps(out, indent=1, default=str))


if __name__ == "__main__":
    main()
