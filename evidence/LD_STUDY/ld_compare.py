#!/usr/bin/env python3
"""LD_STUDY post-recompute comparison.  Written AFTER reading recompute/, sourcecheck/ and gaps/ (RESULT.md sections 1,
10 and 12); ld_study.py and ld_study.out (v2) were final before any of those files was opened and are not changed.

Reads, as data, the points file written by ld_study.py (v2), recompute/recompute.out and sourcecheck/johnson_count.out,
and prints:
  A. Unique-decoding profiles at the rates the re-computation used (U, U(2,4), U(2,8)): its PART 1 and PART 4 against
     this study's sweep points (policy cu): lambda_q, reads, every level (n, K, t), W2, error, bytes.
  B. Every list-decoded profile it printed (its PART 3 and PART 7): per level, t, E0 and the list size recomputed with
     ld_study's functions; then ld_study.ledger evaluated on that exact profile (f1 and cu), by term group.
  C. sourcecheck/johnson_count.out: E0 and m against ld_study.arklib_E0 at the same agreement A = n - floor(delta n).
  D. This sweep's points for the re-computation's L3(2,8) configuration and its nearest restricted variant.
  E. Rate-matched unique-decoding controls: every LD configuration against UD in the same field layout at the SAME rates
     (the brief's matched baselines U/U1/U2 use the SPEC rule, rates 1/4).  Separates the rate choice from the
     decoding regime.  Where the SPEC rule has no UD profile at those rates (rate 1/2 at levels >= 1), the headline
     rows also use the nearest control (levels >= 1 at 1/4).  Does not change the verdict rule of BRIEF section 2.
  F. Merkle roots: this study's byte counts omit the S+3 roots (32 bytes each); effect on the headline ratios.
  G. The re-computation's budget-meeting list-decoded points evaluated in this study's byte and cost model.
Ledger values are exact rationals; cost ratios are floating-point estimates, as in ld_study.py.

Usage (repository root):
  python3 -I evidence/LD_STUDY/ld_compare.py <points.json written by ld_study.py> > evidence/LD_STUDY/ld_compare.out
"""
import hashlib
import importlib.util
import json
import os
import re
import sys
from decimal import Decimal as Dec, getcontext, ROUND_FLOOR
from fractions import Fraction as Q

sys.dont_write_bytecode = True                 # no __pycache__ next to ld_study.py
HERE = os.path.dirname(os.path.abspath(__file__))
_spec = importlib.util.spec_from_file_location("ld_study", os.path.join(HERE, "ld_study.py"))
S = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(S)

SIZES = S.SIZES
LG = {2 ** 16: 16, 2 ** 20: 20, 2 ** 24: 24}


def sha256(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def load_points(path):
    with open(path) as f:
        data = json.load(f)
    idx = {}
    for r in data["points"]:
        idx.setdefault((r["N"], r["cfg"], r["policy"]), []).append(r)
    return idx


# ----------------------------------------------------------------------------------------------------------------
# Parsing of the helper workers' outputs (data only)
# ----------------------------------------------------------------------------------------------------------------

RX_HEAD = re.compile(r"^\s+(?P<name>.+?): N=2\^(?P<k>\d+) lam_q=(?P<lam>\d+) S=(?P<S>\d+) reads=(?P<reads>\d+) "
                     r"budget=2\^(?P<budget>-?[\d.]+)")
RX_LEV = re.compile(r"\((?P<mode>[UL]) mu=(?P<mu>\d+) B=(?P<B>\d+) kap=(?P<kap>\d+) C=(?P<C>\d+) K=(?P<K>\d+) "
                    r"n=2\^(?P<d>\d+) delta=(?P<e>\d+)/(?P<n>\d+) t=(?P<t>\d+)"
                    r"(?: L=(?P<L>\d+) eJ=2\^(?P<eJ>[\d.]+) eP=2\^(?P<eP>[\d.]+) m=(?P<m>\d+))?\)")
RX_W2 = re.compile(r"W2\(kap=(?P<kap>\d+) K2=(?P<K2>\d+) n=2\^(?P<d>\d+) t=(?P<t>\d+)\)")
RX_TERMS = re.compile(r"terms \(log2\): (?P<rest>.*)$")
RX_BYTES = re.compile(r"bytes: sym=(\d+) path=(\d+) msg=(\d+) total=(\d+)")


def parse_recompute(path):
    blocks = []
    cur = None
    with open(path) as f:
        for line in f:
            m = RX_HEAD.match(line)
            if m:
                cur = dict(name=m["name"], k=int(m["k"]), lam=int(m["lam"]), S=int(m["S"]), reads=int(m["reads"]),
                           budget=float(m["budget"]), levels=[], w2=None, terms={}, bytes=None)
                blocks.append(cur)
                continue
            if cur is None:
                continue
            m = RX_LEV.search(line)
            if m and "W2(" not in line:
                lv = dict(mode=m["mode"], mu=int(m["mu"]), B=int(m["B"]), kap=int(m["kap"]), C=int(m["C"]),
                          K=int(m["K"]), n=int(m["n"]), e=int(m["e"]), t=int(m["t"]))
                assert lv["n"] == 2 ** int(m["d"])
                if m["L"]:
                    lv.update(L=int(m["L"]), eJ=float(m["eJ"]), eP=float(m["eP"]), m=int(m["m"]))
                cur["levels"].append(lv)
                continue
            m = RX_W2.search(line)
            if m:
                cur["w2"] = dict(kap=int(m["kap"]), K2=int(m["K2"]), n2=2 ** int(m["d"]), t2=int(m["t"]))
                continue
            m = RX_TERMS.search(line)
            if m:
                for kv in m["rest"].split(", "):
                    k_, v_ = kv.split("=")
                    cur["terms"][k_] = float(v_)
                continue
            m = RX_BYTES.search(line)
            if m:
                cur["bytes"] = tuple(int(x) for x in m.groups())
    return blocks


RX_JC = re.compile(r"^1/(\d+)\s+2\^(\d+)\s+([\d.]+)\s+([\d.]+)\s+([\d.]+)\s+(\d+)\s+([\d.]+)\s+(-?[\d.]+)\s+([\d.]+)\s*$")


def parse_johnson_count(path):
    rows = []
    with open(path) as f:
        for line in f:
            m = RX_JC.match(line)
            if m:
                rows.append(dict(inv=int(m[1]), logn=int(m[2]), delta4=m[3], m=int(m[6]), lgE0=float(m[7])))
    return rows


# ----------------------------------------------------------------------------------------------------------------
# helpers
# ----------------------------------------------------------------------------------------------------------------

def ud_key(fam, eF, e0, r0, r1, ra):
    return "%s|F%d|s%d|UUU|%d,%d,%d|o0" % (fam, eF, e0, r0, r1, ra)


def rate_matched_key(c):
    parts = c.split("|")
    eF, e0 = int(parts[1][1:]), int(parts[2][1:])
    r0, r1, ra = (int(x) for x in parts[4].split(","))
    fam = "Urate" if (e0, eF) == (128, 128) else ("U1" if e0 == eF else "U2")
    return ud_key(fam, eF, e0, r0, r1, ra)


def nearest_key(c):
    """UD control at the same rates except rate 1/2 at levels >= 1 replaced by 1/4 (the SPEC rule has no UD profile
    with rate 1/2 at levels >= 1 at 2^20 / 2^24; PART E lists the missing rate triples)."""
    parts = c.split("|")
    eF, e0 = int(parts[1][1:]), int(parts[2][1:])
    r0, r1, ra = (int(x) for x in parts[4].split(","))
    fam = "Urate" if (e0, eF) == (128, 128) else ("U1" if e0 == eF else "U2")
    return ud_key(fam, eF, e0, r0, 4 if r1 == 2 else r1, ra)


def spec_matched_key(c):
    parts = c.split("|")
    eF, e0 = int(parts[1][1:]), int(parts[2][1:])
    return S.matched_cfg(e0, eF).short()


def group_terms(T):
    g = {"front": Q(0), "fold": Q(0), "ood": Q(0), "switch": Q(0), "gamma": Q(0), "term": Q(0)}
    for name, v in T:
        if name in ("tau", "eps", "lambda", "eta") or name.startswith("alpha_"):
            g["front"] += v
        elif name.startswith("fold("):
            g["fold"] += v
        elif name.startswith("ood"):
            g["ood"] += v
        elif name.startswith("switch"):
            g["switch"] += v
        elif name == "gamma":
            g["gamma"] += v
        elif name == "terminal":
            g["term"] += v
        else:
            raise ValueError(name)
    return g


def profile_from_block(b):
    """ld_study profile dict from a recompute block (their exact n, K, e, t at every level; W2 unique)."""
    N = 2 ** b["k"]
    stages = []
    for lv in b["levels"]:
        reg = "UD" if lv["mode"] == "U" else "LD"
        L = 1 if reg == "UD" else S.pairwise_johnson_L(lv["n"], lv["K"], lv["e"])
        stages.append(dict(mu=lv["mu"], m=2 ** lv["mu"], n=lv["n"], K=lv["K"], e=lv["e"], delta=Q(lv["e"], lv["n"]),
                           t=lv["t"], reg=reg, L=L, d=S.clog2(lv["n"])))
    w = b["w2"]
    e2 = S.e_ud(w["n2"], w["K2"])
    cfg = S.Cfg("L3", 128, 128, "UD", "LD", "UD", 2, 8, 4, 1)
    return dict(N=N, lm=S.clog2(N), stages=stages, S=len(stages), K2=w["K2"], n2=w["n2"], e2=e2,
                delta2=Q(e2, w["n2"]), t2=w["t2"], L2=1, cfg=cfg)


def fmt_lg(x):
    return "%.2f" % S.lg(x) if x else "-inf"


# ----------------------------------------------------------------------------------------------------------------
# parts
# ----------------------------------------------------------------------------------------------------------------

def part_a(idx, blocks):
    print("=" * 118)
    print("PART A. Unique-decoding profiles at the re-computation's rates, against this sweep (policy cu = both ledgers).")
    print("        recompute U = Urate 4,4,4 (SPEC rule); U(2,4) = Urate 2,4,4; U(2,8) = Urate 2,8,4 (W2 at 1/4 in both).")
    print("        bytes: recompute counts the S+3 Merkle roots (32 B each); this study does not (PART F).")
    name_to_cfg = {"U": (4, 4, 4), "U(2,4)": (2, 4, 4), "U(2,8)": (2, 8, 4)}
    allok = True
    for b in blocks:
        if b["name"] not in name_to_cfg:
            continue
        N = 2 ** b["k"]
        key = ud_key("Urate", 128, 128, *name_to_cfg[b["name"]])
        r = idx[(N, key, "cu")][0]
        mine_lv = list(zip(r["n"], r["K"], r["t"]))
        their_lv = [(lv["n"], lv["K"], lv["t"]) for lv in b["levels"]]
        w = b["w2"]
        checks = dict(lam=(r["lam"], b["lam"]), S=(r["S"], b["S"]), reads=(r["reads"], b["reads"]),
                      levels=(mine_lv, their_lv), W2=((r["K2"], r["n2"], r["t2"]), (w["K2"], w["n2"], w["t2"])),
                      err_log2=(round(r["total_log2"], 3), round(b["budget"], 3)),
                      bytes_plus_roots=(r["proof"] + 32 * (r["S"] + 3), b["bytes"][3]))
        bad = [k for k, (x, y) in checks.items() if x != y]
        allok &= not bad
        print("  %-7s 2^%d %-34s lam %d/%d reads %d/%d err 2^%.3f/2^%.3f bytes %d(+%d roots)=%d/%d  %s"
              % (b["name"], b["k"], key, r["lam"], b["lam"], r["reads"], b["reads"], r["total_log2"], b["budget"],
                 r["proof"], 32 * (r["S"] + 3), r["proof"] + 32 * (r["S"] + 3), b["bytes"][3],
                 "MATCH (levels, W2 too)" if not bad else "DIFF " + ",".join(bad)))
    print("  => all unique-decoding profiles identical: %s" % allok)


def part_b(blocks):
    print("=" * 118)
    print("PART B. The re-computation's list-decoded profiles (its PART 3 and 7), re-evaluated with ld_study's functions.")
    print("        Per level: t = least t with ((n-e)/n)^t <= 2^-lam; E0 = ArkLib johnsonExceptionCount (log2) and its m;")
    print("        list size: ld_study pairwise Johnson (ArkLib Code.finset_card_le_pairwiseJohnson) vs the re-computation's")
    print("        q-ary Johnson form (ArkLib CodingTheory.lambda_interleaved_le_of_le_johnson, alphabet-free J_inf):")
    print("        ceil(n (n-K+1) / (A^2 - n (K-1))), A = n - e.")
    for b in blocks:
        if not any(lv["mode"] == "L" for lv in b["levels"]):
            continue
        print("  %s  N=2^%d lam_q=%d (recompute total 2^%.3f)" % (b["name"], b["k"], b["lam"], b["budget"]))
        for lv in b["levels"]:
            n, K, e, t = lv["n"], lv["K"], lv["e"], lv["t"]
            my_t = S.min_t(n, e, b["lam"])
            if lv["mode"] == "U":
                print("    UD n=2^%-2d K=%-8d e=%-8d t %d/%d %s  (e = floor((n-K)/2): %s)"
                      % (S.clog2(n), K, e, my_t, t, "MATCH" if my_t == t else "DIFF", e == S.e_ud(n, K)))
                continue
            E0, m = S.arklib_E0(n, K, e)
            L_pw = S.pairwise_johnson_L(n, K, e)
            A, D = n - e, K - 1
            L_q = S.cdiv(n * (n - K + 1), A * A - n * D)
            ok_e0 = abs(S.lg(E0) - lv["eJ"]) < 0.006 and m == lv["m"]
            print("    LD n=2^%-2d K=%-8d e=%-8d t %d/%d %s | E0 2^%.2f/2^%.2f m %d/%d %s | L pairwise %d, q-ary form %d (recompute %d) %s"
                  % (S.clog2(n), K, e, my_t, t, "MATCH" if my_t == t else "DIFF", S.lg(E0), lv["eJ"], m, lv["m"],
                     "MATCH" if ok_e0 else "DIFF", L_pw, L_q, lv["L"], "MATCH" if L_q == lv["L"] else "DIFF"))
        P = profile_from_block(b)
        for pol in ("f1", "cu"):
            g = group_terms(S.ledger(P, pol))
            tot = sum(g.values())
            print("    ld_study.ledger(%s) on this exact profile: total 2^%.3f (%s 2^-100) | %s"
                  % (pol, S.lg(tot), "meets" if tot <= Q(1, 2 ** 100) else "FAILS",
                     " ".join("%s %s" % (k, fmt_lg(v)) for k, v in g.items())))
        print("    recompute terms (log2):                          | %s"
              % " ".join("%s %.2f" % (k, v) for k, v in b["terms"].items()))


def part_c(rows):
    print("=" * 118)
    print("PART C. sourcecheck/johnson_count.out (E0 at 25/50/75/90 % of the way from UDR to Johnson; eta from the real")
    print("        delta) against ld_study.arklib_E0 at the same agreement A = n - floor(delta n) (eta = A/n - sqrt(D/n),")
    print("        the largest eta giving that integer radius, so m can only be smaller).")
    getcontext().prec = 80
    fracs = [Dec("0.25"), Dec("0.5"), Dec("0.75"), Dec("0.9")]
    same = diffm = bad = 0
    for i, row in enumerate(rows):
        n = 2 ** row["logn"]
        K = n // row["inv"]
        D = K - 1
        frac = fracs[i % 4]
        udr = (1 - Dec(K) / n) / 2
        j = 1 - (Dec(D) / n).sqrt()
        delta = udr + frac * (j - udr)
        assert "%.4f" % float(delta) == row["delta4"], (row, float(delta))
        e = int((delta * n).to_integral_value(rounding=ROUND_FLOOR))
        E0, m = S.arklib_E0(n, K, e)
        d = S.lg(E0) - row["lgE0"]
        if m == row["m"]:
            if abs(d) < 0.006:
                same += 1
            else:
                bad += 1
                print("    DIFF 1/%d 2^%d frac %s: mine 2^%.2f m=%d, sourcecheck 2^%.2f m=%d"
                      % (row["inv"], row["logn"], frac, S.lg(E0), m, row["lgE0"], row["m"]))
        else:
            diffm += 1
            print("    m differs 1/%d 2^%d frac %s: mine 2^%.2f m=%d, sourcecheck 2^%.2f m=%d (mine lower: %s)"
                  % (row["inv"], row["logn"], frac, S.lg(E0), m, row["lgE0"], row["m"], S.lg(E0) <= row["lgE0"]))
    print("  rows %d: same m and log2 E0 within 0.006: %d; m differs (eta convention): %d; unexplained: %d"
          % (len(rows), same, diffm, bad))


def part_d(idx):
    print("=" * 118)
    print("PART D. This sweep's points for the re-computation's L3(2,8) (UD level 0 at 1/2, LD at every later level at 1/8,")
    print("        W2 UD at 1/4, t_ood 1) = L3|F128|s128|ULU|2,8,4|o1, and the variant with LD only at messages <= 2^13.")
    print("        Radius grid differs (beta here, phi there), so best points differ; cost = primary unit costs vs U.")
    for c in ("L3|F128|s128|ULU|2,8,4|o1", "L3|F128|s128|Us13U|2,8,4|o1"):
        for pol in ("f1", "cu"):
            for N in SIZES:
                pts = idx.get((N, c, pol), [])
                U = idx[(N, ud_key("Urate", 128, 128, 4, 4, 4), "cu")][0]
                if not pts:
                    print("  %-28s %s 2^%d: no feasible point" % (c, pol, LG[N]))
                    continue
                br = min(pts, key=lambda r: r["reads"])
                bc = min(pts, key=lambda r: S.cost_of(r))
                print("  %-28s %s 2^%d: %2d points; least reads %d (lam %d, beta %s, t=%s) bytes x%.3f cost x%.3f; "
                      "least cost x%.3f (bytes x%.3f)"
                      % (c, pol, LG[N], len(pts), br["reads"], br["lam"], br["beta"], br["t"], br["proof"] / U["proof"],
                         S.cost_of(br) / S.cost_of(U), S.cost_of(bc) / S.cost_of(U), bc["proof"] / U["proof"]))


HEADLINE = ["L2|F192|s32|LLL|2,4,8|o1", "L3|F128|s128|Us9L|2,4,8|o1", "L3|F128|s128|Us13L|2,4,8|o1",
            "L3|F128|s128|Us9L|2,8,8|o1", "L1|F160|s160|LLL|2,2,8|o1", "L3|F128|s128|ULU|2,8,4|o1",
            "L3|F128|s128|Us9U|2,4,8|o1", "L3|F128|s128|Us13U|2,4,8|o1"]


def classes_vs(idx, c, pol, keyfn, sc=S.PRIMARY):
    out = {}
    for N in SIZES:
        pts = idx.get((N, c, pol), [])
        b = idx.get((N, keyfn(c), pol), [None])[0]
        out[N] = S.best_class(pts, b, sc) if (pts and b is not None) else ("NONE", None, None, None)
    return out


def part_e(idx):
    print("=" * 118)
    print("PART E. Rate-matched unique-decoding controls: each LD configuration against UD in the same layout at the same")
    print("        rates (level 0, levels >= 1, aux).  The brief's matched baselines (SPEC rule, rates 1/4) are repeated for")
    print("        reference.  Same classification rule (ld_study.classify), primary unit costs; grid = 192 scenarios.")
    for c in HEADLINE:
        for pol in ("cu", "f1"):
            rm = classes_vs(idx, c, pol, rate_matched_key)
            sm = classes_vs(idx, c, pol, spec_matched_key)
            print("  %-28s %s" % (c, pol))
            print("    vs rate-matched %-30s %s" % (rate_matched_key(c), " | ".join(
                "2^%d %s proof x%.3f cost x%.3f" % (LG[N], rm[N][0], rm[N][2] or 0, rm[N][3] or 0) for N in SIZES)))
            print("    vs SPEC-rule    %-30s %s" % (spec_matched_key(c), " | ".join(
                "2^%d %s proof x%.3f cost x%.3f" % (LG[N], sm[N][0], sm[N][2] or 0, sm[N][3] or 0) for N in SIZES)))
            # the unique-decoding control itself against the SPEC-rule baseline (what the rate change alone does)
            ctl = []
            for N in SIZES:
                a = idx.get((N, rate_matched_key(c), pol), [None])[0]
                b = idx.get((N, spec_matched_key(c), pol), [None])[0]
                ctl.append("2^%d proof x%.3f cost x%.3f" % (LG[N], a["proof"] / b["proof"], S.cost_of(a) / S.cost_of(b))
                           if a and b else "2^%d n/a" % LG[N])
            print("    rate-matched UD control vs SPEC-rule baseline:  %s" % " | ".join(ctl))
            ext = []
            for N in SIZES:
                pts = idx.get((N, c, pol), [])
                b = idx.get((N, rate_matched_key(c), pol), [None])[0]
                if not pts or b is None:
                    ext.append("2^%d n/a" % LG[N])
                    continue
                lb = min(pts, key=lambda r: (r["proof"], S.cost_of(r)))
                lc = min(pts, key=lambda r: (S.cost_of(r), r["proof"]))
                ext.append("2^%d least bytes x%.3f/x%.3f, least cost x%.3f/x%.3f" % (
                    LG[N], lb["proof"] / b["proof"], S.cost_of(lb) / S.cost_of(b), lc["proof"] / b["proof"],
                    S.cost_of(lc) / S.cost_of(b)))
            print("    vs rate-matched, extreme points (proof/cost): %s" % " | ".join(ext))
            if any(not idx.get((N, rate_matched_key(c), pol)) for N in SIZES):
                nk = nearest_key(c)
                nm = classes_vs(idx, c, pol, nearest_key)
                print("    no rate-matched UD profile; vs nearest UD %-22s %s" % (nk, " | ".join(
                    "2^%d %s proof x%.3f cost x%.3f" % (LG[N], nm[N][0], nm[N][2] or 0, nm[N][3] or 0) for N in SIZES)))
                ctl = []
                for N in SIZES:
                    a = idx.get((N, nk, pol), [None])[0]
                    b = idx.get((N, spec_matched_key(c), pol), [None])[0]
                    ctl.append("2^%d proof x%.3f cost x%.3f" % (LG[N], a["proof"] / b["proof"], S.cost_of(a) / S.cost_of(b))
                               if a and b else "2^%d n/a" % LG[N])
                print("    nearest UD control vs SPEC-rule baseline:      %s" % " | ".join(ctl))
            if pol == "cu":
                tally = {}
                rng = []
                for sc in S.SCENARIOS:
                    per = classes_vs(idx, c, pol, rate_matched_key, sc)
                    k = per[2 ** 20][0] if per[2 ** 16][0] == per[2 ** 20][0] == per[2 ** 24][0] else "flips"
                    tally[k] = tally.get(k, 0) + 1
                    r20 = rm[2 ** 20][1]
                    b20 = idx.get((2 ** 20, rate_matched_key(c), pol), [None])[0]
                    if r20 is not None and b20 is not None:
                        rng.append(S.cost_of(r20, sc) / S.cost_of(b20, sc))
                print("    rate-matched class over the grid: %s; 2^20 cost ratio at the primary point: %.3f .. %.3f"
                      % (dict(sorted(tally.items(), key=lambda kv: -kv[1])), min(rng) if rng else 0,
                         max(rng) if rng else 0))
    # unique-decoding rate triples without any feasible profile (no rate-matched control exists)
    for pol in ("cu", "f1"):
        miss = {}
        for fam, layouts in (("Urate", [(128, 128)]), ("U1", [(160, 160), (192, 192)]),
                             ("U2", [(64, 128), (64, 192), (32, 128), (32, 192)])):
            for (e0, eF) in layouts:
                for r0 in S.RATES:
                    for r1 in S.RATES:
                        for ra in S.RATES:
                            k = ud_key(fam, eF, e0, r0, r1, ra)
                            sz = tuple(LG[N] for N in SIZES if not idx.get((N, k, pol)))
                            if sz:
                                miss.setdefault("%d,%d,%d" % (r0, r1, ra), []).append(sz)
        print("  policy %s: UD rate triples (level 0, levels >= 1, aux) lacking a feasible profile (of 7 layouts):" % pol)
        for k in sorted(miss):
            sizes = sorted(set(s for sz in miss[k] for s in sz))
            print("    %s: %d layouts; at sizes 2^%s" % (k, len(miss[k]), "/2^".join(map(str, sizes))))
    # per-family tallies and the verdict the rate-matched rule would give
    for pol in ("cu", "f1"):
        cfgs = sorted(set(c for (_, c, p) in idx if p == pol and c.split("|")[0] in S.BRIEF_FAMS))
        rows = []
        for c in cfgs:
            cl = classes_vs(idx, c, pol, rate_matched_key)
            stable = cl[2 ** 16][0] == cl[2 ** 20][0] == cl[2 ** 24][0]
            rows.append((c, cl, stable))
        for fam in S.BRIEF_FAMS:
            cnt = {}
            for c, cl, stable in rows:
                if c.startswith(fam + "|"):
                    k = cl[2 ** 20][0] if stable else "flips"
                    cnt[k] = cnt.get(k, 0) + 1
            print("  policy %s %s vs rate-matched UD: stable classes %s" % (pol, fam, dict(sorted(cnt.items()))))
        overall = "NONE"
        for c_ in S.CLASSES:
            if any(stable and cl[2 ** 20][0] == c_ for _, cl, stable in rows):
                overall = c_
                break
        print("  policy %s: class the rate-matched rule would give: %s" % (pol, S.CLASS_TEXT[overall]))
        best = [x for x in rows if x[2] and x[1][2 ** 20][0] == overall]
        best.sort(key=lambda x: (x[1][2 ** 20][2], x[1][2 ** 20][3]) if overall != "YES" else x[1][2 ** 20][3])
        for c, cl, _ in best[:6]:
            print("    %-30s %s" % (c, " | ".join("2^%d proof x%.3f cost x%.3f" % (LG[N], cl[N][2], cl[N][3])
                                                  for N in SIZES)))
        yes_any = [(c, cl) for c, cl, _ in rows if any(cl[N][0] == "YES" for N in SIZES)]
        print("  policy %s: configurations reaching YES at some size vs rate-matched UD: %d" % (pol, len(yes_any)))
        yes_any.sort(key=lambda x: (-[x[1][N][0] for N in SIZES].count("YES"), x[1][2 ** 20][3] or 9))
        for c, cl in yes_any[:6]:
            print("    %-30s %s" % (c, " | ".join("2^%d %s proof x%.3f cost x%.3f" % (LG[N], cl[N][0], cl[N][2] or 0,
                                                                                   cl[N][3] or 0) for N in SIZES)))


def part_f(idx):
    print("=" * 118)
    print("PART F. Merkle roots (32 bytes x (S+3) per proof; omitted in this study's byte counts, counted by the")
    print("        re-computation).  Largest change of a headline proof ratio when both sides include them.")
    worst = 0.0
    for c in HEADLINE:
        for pol in ("cu", "f1"):
            for keyfn in (rate_matched_key, spec_matched_key):
                cl = classes_vs(idx, c, pol, keyfn)
                for N in SIZES:
                    r = cl[N][1]
                    b = idx.get((N, keyfn(c), pol), [None])[0]
                    if r is None or b is None:
                        continue
                    a0 = r["proof"] / b["proof"]
                    a1 = (r["proof"] + 32 * (r["S"] + 3)) / (b["proof"] + 32 * (b["S"] + 3))
                    worst = max(worst, abs(a1 - a0))
    print("  largest |change| of a proof ratio: %.5f" % worst)


def full_profile_from_block(b):
    """profile_from_block plus the fields ld_study.metrics/cost_counts need.  The re-computation keeps OOD privacy in
    one extra pad per list level (its K already includes it), so no OOD cells are added to W2 here."""
    P = profile_from_block(b)
    for st, lv in zip(P["stages"], b["levels"]):
        st.update(kappa=lv["kap"], B=lv["B"], C=lv["C"], a=lv["B"] + lv["C"], e_sym=128)
    P.update(sum_mu=sum(x["mu"] for x in P["stages"]), d2=S.clog2(P["n2"]), kap2=b["w2"]["kap"], ood_aux=0, ood0=0,
             beta="phi", lam=b["lam"])
    return P


def record_from_profile(P, name, policy):
    M = S.metrics(P)
    tot = sum(v for _, v in S.ledger(P, policy))
    return dict(cfg="recompute:" + name, fam="L3", e0=128, eF=128, N=P["N"], beta="phi", lam=P["lam"], policy=policy,
                total=tot, total_log2=S.lg(tot), proof=M["proof"], reads=M["reads"], counts=S.cost_counts(P),
                S=P["S"], t=[x["t"] for x in P["stages"]])


def part_g(idx, blocks):
    print("=" * 118)
    print("PART G. The re-computation's budget-meeting list-decoded points (its own ledger, factor 1 only) evaluated in")
    print("        this study's proof-size and whole-prover cost model, against U (this study's U point under the same")
    print("        ledger policy f1, and the SPEC baseline under both ledgers) and the UD controls at the same rates.")
    U = {pol: {N: idx[(N, ud_key("Urate", 128, 128, 4, 4, 4), pol)][0] for N in SIZES} for pol in ("f1", "cu")}
    for N in SIZES:
        print("  U at 2^%d: f1 lam %d reads %d | both ledgers lam %d reads %d" % (
            LG[N], U["f1"][N]["lam"], U["f1"][N]["reads"], U["cu"][N]["lam"], U["cu"][N]["reads"]))
    for b in blocks:
        if not any(lv["mode"] == "L" for lv in b["levels"]) or "MEETS" not in b["name"]:
            continue
        P = full_profile_from_block(b)
        N = P["N"]
        r = record_from_profile(P, b["name"], "f1")
        extra = 32 * (P["S"] + 3) + (16 if P["stages"][-1]["reg"] == "LD" else 0)
        print("  %s 2^%d: my ledger f1 2^%.3f; reads %d (recompute %d); bytes %d + roots/y_G %d = %d (recompute %d)"
              % (b["name"], LG[N], r["total_log2"], r["reads"], b["reads"], r["proof"], extra, r["proof"] + extra,
                 b["bytes"][3]))
        for lab, base in (("U f1", U["f1"][N]), ("U both ledgers (SPEC)", U["cu"][N]),
                          ("Urate 2,8,4 f1", idx.get((N, ud_key("Urate", 128, 128, 2, 8, 4), "f1"), [None])[0]),
                          ("Urate 2,4,4 f1", idx.get((N, ud_key("Urate", 128, 128, 2, 4, 4), "f1"), [None])[0])):
            if base is None:
                continue
            k, rp, rc = S.classify(r, base)
            rng = [S.cost_of(r, sc) / S.cost_of(base, sc) for sc in S.SCENARIOS]
            print("    vs %-22s proof x%.3f cost x%.3f -> %s; cost ratio over the grid %.3f .. %.3f"
                  % (lab, rp, rc, k, min(rng), max(rng)))


def main():
    pts_path = sys.argv[1]
    print("LD_STUDY ld_compare.py (post-recompute comparison).  Inputs, as data:")
    for p in (pts_path, os.path.join(HERE, "ld_study.py"), os.path.join(HERE, "recompute", "recompute.out"),
              os.path.join(HERE, "sourcecheck", "johnson_count.out")):
        print("  sha256 %s  %s" % (sha256(p), os.path.basename(os.path.dirname(p)) + "/" + os.path.basename(p)))
    idx = load_points(pts_path)
    blocks = parse_recompute(os.path.join(HERE, "recompute", "recompute.out"))
    part_a(idx, blocks)
    part_b(blocks)
    part_c(parse_johnson_count(os.path.join(HERE, "sourcecheck", "johnson_count.out")))
    part_d(idx)
    part_e(idx)
    part_f(idx)
    part_g(idx, blocks)


if __name__ == "__main__":
    main()
