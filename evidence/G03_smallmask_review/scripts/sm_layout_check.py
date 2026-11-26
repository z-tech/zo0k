#!/usr/bin/env python3
"""FC-7 layout check for the small-mask design: the "exact-reshape + dense-pad" layout that DESIGN.md sect. 5
sketches but does not specify or test.

Run from the repo root:  python3 -I evidence/G03_smallmask_review/scripts/sm_layout_check.py
Stdlib only, deterministic, GF(2^8), LCH14 novel basis.  REGRESSION EVIDENCE, NOT A PROOF.

Layout (made precise here; "bodyfirst" in sm_model.py): column c of level s = (body B_s | kap_s fresh pads |
carried C_s), B_s = 2^{a_s} = B_{s-1}/m_s (exact reshape of the folded body), pads = aligned high block
[B_s, B_s + kap_s) (highPadHom with L = 1, needs kap_s <= B_s), carried = folded pads/carried cells of the level
below (and level-0 message overflow), chunked over the columns.

  L1  PAD(s) for the aligned high block on the AFFINE domain beta_d + span(beta_<d): surjective at <= kap distinct
      points (all trials); NEGATIVE: on the LINEAR domain span(beta_<d) (contains span(beta_<a)) the factor
      What_a vanishes and surjectivity fails when such a point is queried
  L2  verifier kernel: tensor-factored body (scalar prod_r((1+theta_r) + theta_r What_{a+mu-r}(x)) per query point,
      expanded only at the terminal) + dense pad/carried part (O(kap + C) per point per level) equals the dense
      kernel at the terminal, for random / zero / one / binary challenges
"""
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from smr_lib import GF, NovelBasis, NovelCode, independent_betas, rank  # noqa: E402

RESULTS = []


def report(tag, ok, text):
    RESULTS.append(ok)
    print("  [%s] %s %s" % ("PASS" if ok else "FAIL", tag, text))
    sys.stdout.flush()


F = GF(8)
rng = random.Random(8080)
NB = NovelBasis(F, independent_betas(F, 8, rng))
mul = F.mul


def eqw(theta, mu):
    out = []
    for c in range(1 << mu):
        w = 1
        for j in range(1, mu + 1):
            b = (c >> (mu - j)) & 1
            w = mul(w, theta[j - 1] if b else 1 ^ theta[j - 1])
        out.append(w)
    return out


# ============================================================================================ L1
def part_L1():
    print("L1: PAD(s) for aligned high pads")
    ok_aff, trials = True, 0
    for (d, a, kap) in ((6, 4, 3), (5, 2, 4), (6, 5, 7), (4, 3, 5)):
        code = NovelCode(NB, d, (1 << a) + kap + 3, affine=True)
        for _ in range(40):
            r = rng.randrange(1, kap + 1)
            X = rng.sample(range(code.n), r)
            M = [[code.Bas[x][(1 << a) + j] for j in range(kap)] for x in X]
            ok_aff &= rank(F, M) == r
            trials += 1
    report("L1a", ok_aff, "affine domain: pad map p -> (sum_j p_j basis_{2^a + j}(x))_x has rank |X| for all %d "
           "random point sets with |X| <= kap (needs kap <= 2^a and What_a != 0 on the domain)" % trials)
    # negative control: linear domain (offset 0) and a query point inside span(beta_0..beta_{a-1})
    d, a, kap = 6, 4, 3
    code = NovelCode(NB, d, (1 << a) + kap, affine=False)
    bad = 0
    for _ in range(40):
        inside = rng.randrange(1 << a)                 # L(s) = sum_{j<a} bit_j(s) beta_j lies in span(beta_<a)
        others = rng.sample([x for x in range(code.n) if x != inside], kap - 1)
        X = [inside] + others
        M = [[code.Bas[x][(1 << a) + j] for j in range(kap)] for x in X]
        bad += rank(F, M) < len(X)
    report("L1b", bad == 40, "NEGATIVE: linear domain, one queried point in span(beta_<a): pad map NOT surjective in "
           "%d/40 trials (the affine offset of SPEC sect. 3 is load-bearing for high pads; pad-first needs none)" % bad)
    # pad-first works on both domains (sanity)
    okpf = True
    for aff in (True, False):
        code = NovelCode(NB, 6, 20, affine=aff)
        for _ in range(20):
            X = rng.sample(range(code.n), 5)
            okpf &= rank(F, [[code.Bas[x][j] for j in range(5)] for x in X]) == 5
    report("L1c", okpf, "pad-first (prefix) block is surjective on affine and linear domains (prefix_evaluation_surjective)")


# ============================================================================================ L2
def plan(levels, N1):
    """levels: list of (mu, kap); level 0 body B0 = 2^a0 per column.  Returns per-level dicts."""
    out = []
    prevB, prevlen = None, N1
    for s, (mu, kap, extra) in enumerate(levels):
        m = 1 << mu
        if s == 0:
            B = extra
            nb = m * B
        else:
            B = prevB // m
            nb = prevB
        rest = prevlen - nb
        C = -(-rest // m) if rest > 0 else 0
        K = B + kap + C
        d = 1
        while (1 << d) < 2 * K:
            d += 1
        out.append(dict(mu=mu, m=m, B=B, a=B.bit_length() - 1, kap=kap, C=C, K=K, nb=nb, d=d))
        prevB, prevlen = B, K
    return out


def place(P, vec):
    """incoming flat vector -> m columns (body exact reshape, rest into carried); pads stay 0 (kernel)."""
    cols = [[0] * P["K"] for _ in range(P["m"])]
    for i, v in enumerate(vec):
        if i < P["nb"]:
            c, pos = i // P["B"], i % P["B"]
        else:
            o = i - P["nb"]
            c, pos = o // P["C"], P["B"] + P["kap"] + o % P["C"]
        cols[c][pos] ^= v
    return cols


def fold_cols(cols, theta):
    for th in theta:
        h = len(cols) // 2
        cols = [[x ^ mul(th, x ^ y) for x, y in zip(cols[i], cols[i + h])] for i in range(h)]
    return cols[0]


def part_L2():
    print("L2: factored (tensor-shortcut) kernel = dense kernel at the terminal")
    # (mu, kap, B0 for level 0): K0 = 16 + 3 + 2 (overflow), K1 = 4 + 3 + 2, K2 = 2 + 2 + 3
    levels = [(2, 3, 16), (2, 3, None), (1, 2, None)]
    N1 = 4 * 16 + 7                                   # 7 overflow message cells -> C0 = 2 per column
    P = plan(levels, N1)
    codes = [NovelCode(NB, x["d"], x["K"], affine=True) for x in P]
    ok = True
    ntr = 0
    for pattern in ("random", "zero", "one", "binary") * 10:
        def ch():
            if pattern == "zero":
                return 0
            if pattern == "one":
                return 1
            if pattern == "binary":
                return rng.randrange(2)
            return rng.randrange(F.q)
        thetas = [[ch() for _ in range(x["mu"])] for x in P]
        t = 3
        Qs = [[rng.randrange(codes[s].n) for _ in range(t)] for s in range(len(P))]
        zetas = [[ch() for _ in range(t)] for s in range(len(P))]
        sigma1 = [rng.randrange(F.q) for _ in range(N1)]
        # ---------------- dense reference (what sm_model / the honest verifier computes)
        kern = place(P[0], sigma1)
        dense = None
        for s, x in enumerate(P):
            kp = fold_cols(kern, thetas[s])
            if s == len(P) - 1:
                dense = kp
                break
            khat = kp[:]
            for q, z in zip(Qs[s], zetas[s]):
                for i in range(x["K"]):
                    khat[i] ^= mul(z, codes[s].Bas[q][i])
            kern = place(P[s + 1], khat)
        # ---------------- factored verifier: V_in part dense (input-dependent, allowed), switch parts factored
        kern = place(P[0], sigma1)
        vin = None
        for s, x in enumerate(P):                       # V_in: the public sigma1 folded through every level
            kp = fold_cols(kern, thetas[s])
            if s == len(P) - 1:
                vin = kp
                break
            kern = place(P[s + 1], kp)
        terms = []                                      # (lam, point, level) : lam * (basis_j(x))_{j < current B}
        restvec = None                                  # dense pad/carried contribution (proof-dependent)
        for s, x in enumerate(P):
            if s >= 1:
                # fold the dense rest (carried region of level s; fresh pads carry kernel 0)
                cols = place(P[s], [0] * P[s]["nb"] + restvec)
                restvec_level = fold_cols(cols, thetas[s])          # length K_s, zero on the body region
                # fold the factored body terms over level s's column bits
                a, mu = x["a"], x["mu"]
                newterms = []
                for lam, pt, lev in terms:
                    xpt = codes[lev].points[pt]
                    f = lam
                    for r in range(1, mu + 1):
                        th = thetas[s][r - 1]
                        f = mul(f, (1 ^ th) ^ mul(th, NB.What(a + (mu - r), xpt)))
                    newterms.append((f, pt, lev))
                terms = newterms
            else:
                restvec_level = [0] * x["K"]
            if s == len(P) - 1:
                break
            # new switch contributions: body part factored, rest dense (O(kap + C) per point)
            nxt = []
            for i in range(x["B"], x["K"]):
                nxt.append(restvec_level[i])
            for q, z in zip(Qs[s], zetas[s]):
                if z:
                    terms.append((z, q, s))
                    for i in range(x["B"], x["K"]):
                        nxt[i - x["B"]] ^= mul(z, codes[s].Bas[q][i])
            restvec = nxt
        # expand at the terminal: body region [0, B_{S-1})
        last = P[-1]
        fact = [0] * last["K"]
        for i in range(last["K"]):
            fact[i] = vin[i] ^ restvec_level[i]
        for lam, pt, lev in terms:
            xpt = codes[lev].points[pt]
            for j in range(last["B"]):
                fact[j] ^= mul(lam, NB.basis(codes[lev].d, j, xpt))
        ok &= fact == dense
        ntr += 1
    report("L2", ok, "%d trials (random/zero/one/binary challenges), 3 levels (m = 4, 4, 2; B = 16, 4, 2; kap = 3, 3, "
           "2; carried 2, 2, 3; level-0 overflow): factored kernel == dense kernel" % ntr)


def main():
    part_L1()
    part_L2()
    print("SUMMARY: %d/%d checks pass%s" % (sum(RESULTS), len(RESULTS), "" if all(RESULTS) else "  -- SOME FAILED"))
    return 0 if all(RESULTS) else 1


if __name__ == "__main__":
    sys.exit(main())
