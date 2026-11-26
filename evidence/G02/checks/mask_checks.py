"""G02 algebraic checks for sumcheck masks in characteristic two.

E1  Zook-style sum-of-univariates masks (Construction 6.3 / Thm 11.3 outer masks):
    rank of masks -> transcript map in odd characteristic vs characteristic 2,
    and the exact vanishing of the mask in rounds j <= k-2 in characteristic 2.
E2  Suffix-selector masks M(X) = tail + sum_j s_j(X_j) * prod_{l>j} X_l (s_j(0)=0):
    brute-force partial sums equal the local Bizook `maskRound` formula; the compressed
    observation map is bijective (rank D*k+1) and independent of the challenges;
    the final value equals the local `suffixEvaluation`.
E3  Exhaustive transcript distributions on tiny fields: suffix masks give the uniform
    distribution for every witness polynomial; Zook-style masks in characteristic 2 give
    witness-dependent distributions (explicit counterexample), but not in odd characteristic.

Run:  python3 -I evidence/G02/checks/mask_checks.py
"""
import itertools
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gf import GF256, GF4, GFp, interpolate, poly_eval, rank  # noqa: E402

random.seed(20261119)


def cube(n):
    return itertools.product((0, 1), repeat=n)


def rnd(F):
    return random.randrange(F.q)


# ---------------------------------------------------------------------------
# Generic round-polynomial computation by brute force.
# Q : function(point tuple) -> field element; k variables; degree bound D.
# Returns coefficient vectors of h_j(X) = sum_{b in {0,1}^{k-j}} Q(gamma_<j, X, b).
# ---------------------------------------------------------------------------

def round_polys(F, Q, k, D, gamma):
    xs = [F.zero, F.one] + [x for x in F.elements() if x not in (0, 1)][: max(0, D - 1)]
    assert len(xs) == D + 1, "field too small for degree bound"
    out = []
    for j in range(k):
        ys = []
        for x in xs:
            s = F.zero
            for b in cube(k - j - 1):
                s = F.add(s, Q(tuple(gamma[:j]) + (x,) + b))
            ys.append(s)
        out.append(interpolate(F, xs, ys))
    return out


def hypercube_sum(F, Q, k):
    s = F.zero
    for b in cube(k):
        s = F.add(s, Q(b))
    return s


# ---------------------------------------------------------------------------
# E1: Zook-style masks  sum_j s_j(X_j)
# ---------------------------------------------------------------------------

def zook_mask_poly(F, masks):
    def M(x):
        s = F.zero
        for j, sj in enumerate(masks):
            s = F.add(s, poly_eval(F, sj, x[j]))
        return s
    return M


def zook_transcript(F, masks, k, lzk, gamma, P=None, eps=1):
    """(mu_tilde, h_1..h_k) for Q = M + eps*P, h_j as lzk coefficients."""
    M = zook_mask_poly(F, masks)
    if P is None:
        Q = M
    else:
        Q = lambda x: F.add(M(x), F.mul(eps, P(x)))
    mu = hypercube_sum(F, M, k)
    hs = round_polys(F, Q, k, lzk - 1, gamma)
    return [mu] + [c for h in hs for c in h]


def e1(F, k, lzk):
    gamma = [rnd(F) for _ in range(k)]
    nco = k * lzk
    cols = []
    for idx in range(nco):
        masks = [[F.zero] * lzk for _ in range(k)]
        masks[idx // lzk][idx % lzk] = F.one
        cols.append(zook_transcript(F, masks, k, lzk, gamma))
    rows = [list(r) for r in zip(*cols)]  # transcript-coordinate x coin matrix
    r = rank(F, rows)
    expected = 1 + k * (lzk - 1)
    # mask part of rounds j <= k-2 (1-based) in char 2 should be identically zero
    zero_rounds = []
    for j in range(k):
        seg = [row for row in rows[1 + j * lzk: 1 + (j + 1) * lzk]]
        if all(all(v == F.zero for v in row) for row in seg):
            zero_rounds.append(j + 1)
    return r, expected, zero_rounds


# ---------------------------------------------------------------------------
# E2: suffix-selector masks
# coins: a[j][e] for j in 0..k-1, e in 1..D ; tail
# ---------------------------------------------------------------------------

def sfx_s(F, a_j, x):
    """s_j(x) = sum_{e=1..D} a_j[e-1] x^e (zero constant term)."""
    return poly_eval(F, [F.zero] + list(a_j), x)


def sfx_mask_poly(F, a, tail, k):
    def M(x):
        s = tail
        for j in range(k):
            t = sfx_s(F, a[j], x[j])
            for l in range(j + 1, k):
                t = F.mul(t, x[l])
            s = F.add(s, t)
        return s
    return M


def sfx_formula_round(F, a, tail, k, D, gamma, j):
    """Local Bizook maskRound: s_j(X) [+tail if last] + X*R_{j-1} + nextSum."""
    R = F.zero
    for i in range(j):
        R = F.add(F.mul(R, gamma[i]), sfx_s(F, a[i], gamma[i]))
    coeffs = [F.zero] + list(a[j])  # s_j
    if j == k - 1:
        coeffs[0] = F.add(coeffs[0], tail)
    else:
        nxt = F.zero
        for v in a[j + 1]:
            nxt = F.add(nxt, v)  # s_{j+1}(1) = sum of coefficients
        coeffs[0] = F.add(coeffs[0], nxt)
    coeffs[1] = F.add(coeffs[1], R)
    return coeffs


def sfx_observe(F, a, tail, k, D):
    """(initial, per round (c0, c2..cD)) -- local `observe` generalized to degree D."""
    init = F.zero
    for v in a[0]:
        init = F.add(init, v)
    obs = [init]
    for j in range(k):
        c0 = tail if j == k - 1 else sum_coeffs(F, a[j + 1])
        obs.append(c0)
        obs.extend(a[j][1:])  # coefficients of X^2..X^D
    return obs


def sum_coeffs(F, v):
    s = F.zero
    for x in v:
        s = F.add(s, x)
    return s


def suffix_eval(F, a, tail, k, gamma):
    s = tail
    for j in range(k):
        t = sfx_s(F, a[j], gamma[j])
        for l in range(j + 1, k):
            t = F.mul(t, gamma[l])
        s = F.add(s, t)
    return s


def compress(F, coeffs):
    return [coeffs[0]] + list(coeffs[2:])


def e2(F, k, D, trials=4):
    ok_formula = ok_init = ok_final = True
    mats = []
    for trial in range(trials):
        gamma = [rnd(F) for _ in range(k)]
        if trial == 0:
            gamma = [0] * k  # all-zero challenges
        elif trial == 1:
            gamma = [1] * k
        a = [[rnd(F) for _ in range(D)] for _ in range(k)]
        tail = rnd(F)
        M = sfx_mask_poly(F, a, tail, k)
        hs = round_polys(F, M, k, D, gamma)
        for j in range(k):
            if hs[j] != sfx_formula_round(F, a, tail, k, D, gamma, j):
                ok_formula = False
        if hypercube_sum(F, M, k) != sfx_observe(F, a, tail, k, D)[0]:
            ok_init = False
        # final running claim after k rounds equals M(gamma) equals suffix evaluation
        if poly_eval(F, hs[-1], gamma[-1]) != suffix_eval(F, a, tail, k, gamma) or \
                M(tuple(gamma)) != suffix_eval(F, a, tail, k, gamma):
            ok_final = False
        # compressed observation: brute force compressed rounds vs observe
        obs_brute = [hypercube_sum(F, M, k)] + [c for h in hs for c in compress(F, h)]
        if obs_brute != sfx_observe(F, a, tail, k, D):
            ok_formula = False
        # linear map coins -> compressed observation (computed by brute force)
        cols = []
        for idx in range(D * k + 1):
            aa = [[F.zero] * D for _ in range(k)]
            tt = F.zero
            if idx < D * k:
                aa[idx // D][idx % D] = F.one
            else:
                tt = F.one
            MM = sfx_mask_poly(F, aa, tt, k)
            hh = round_polys(F, MM, k, D, gamma)
            cols.append([hypercube_sum(F, MM, k)] + [c for h in hh for c in compress(F, h)])
        mats.append(cols)
    rows0 = [list(r) for r in zip(*mats[0])]
    rk = rank(F, rows0)
    gamma_indep = all(m == mats[0] for m in mats)
    return ok_formula, ok_init, ok_final, rk, D * k + 1, gamma_indep


# ---------------------------------------------------------------------------
# E3: exhaustive distributions on tiny fields
# ---------------------------------------------------------------------------

def random_poly_2var(F, deg):
    coeffs = {(i, j): rnd(F) for i in range(deg + 1) for j in range(deg + 1)}

    def P(x):
        s = F.zero
        for (i, j), c in coeffs.items():
            t = c
            for _ in range(i):
                t = F.mul(t, x[0])
            for _ in range(j):
                t = F.mul(t, x[1])
            s = F.add(s, t)
        return s
    return P, coeffs


def with_sum(F, P, target, k):
    """Shift P by a constant c so that its hypercube sum equals target.
    In characteristic 2 a constant contributes 2^k c = 0, so shift by c*x_1*..*x_k."""
    h = hypercube_sum(F, P, k)
    c = F.sub(target, h)

    def P2(x):
        t = c
        for v in x:
            t = F.mul(t, v)
        return F.add(P(x), t)
    assert hypercube_sum(F, P2, k) == target
    return P2


def e3_suffix(F, k=2, D=2, eps=None):
    eps = eps if eps is not None else 1
    gamma = [rnd(F) for _ in range(k)]
    while True:
        P1, _ = random_poly_2var(F, D)
        P2, _ = random_poly_2var(F, D)
        P1 = with_sum(F, P1, F.zero, k)
        P2 = with_sum(F, P2, F.zero, k)
        if round_polys(F, P1, k, D, gamma) != round_polys(F, P2, k, D, gamma):
            break
    hists = []
    for P in (P1, P2):
        hist = {}
        Pr = round_polys(F, P, k, D, gamma)  # witness part, computed once
        pc = [c for h in Pr for c in compress(F, h)]
        for coins in itertools.product(F.elements(), repeat=D * k + 1):
            a = [list(coins[j * D:(j + 1) * D]) for j in range(k)]
            tail = coins[-1]
            # brute-force transcript of the mask itself (no closed formula used here)
            M = sfx_mask_poly(F, a, tail, k)
            obs = [hypercube_sum(F, M, k)] + [c for h in round_polys(F, M, k, D, gamma)
                                               for c in compress(F, h)]
            # transcript of Q = eps*P + M (linearity of round sums)
            tr = tuple([obs[0]] + [F.add(F.mul(eps, p), o) for p, o in zip(pc, obs[1:])])
            hist[tr] = hist.get(tr, 0) + 1
        hists.append(hist)
    uniform = all(len(h) == F.q ** (D * k + 1) and set(h.values()) == {1} for h in hists)
    return uniform, hists[0] == hists[1]


def e3_zook(F, k=2, lzk=3, eps=1):
    gamma = [rnd(F) for _ in range(k)]
    deg = lzk - 1
    # Witness part of individual degree 2, as in Construction 6.3 (product of two
    # multilinears).  With multilinear parts and k=2 the leak happens to be determined
    # by the public claim, so degree 2 is the relevant case.  Resample until the two
    # witness polynomials have different round-1 polynomials.
    while True:
        P1, _ = random_poly_2var(F, 2)
        P2, _ = random_poly_2var(F, 2)
        P1 = with_sum(F, P1, F.zero, k)
        P2 = with_sum(F, P2, F.zero, k)
        if round_polys(F, P1, k, deg, gamma)[0] != round_polys(F, P2, k, deg, gamma)[0]:
            break
    hists = []
    for P in (P1, P2):
        Pr = round_polys(F, P, k, deg, gamma)
        pc = [c for h in Pr for c in h]
        hist = {}
        for coins in itertools.product(F.elements(), repeat=k * lzk):
            masks = [list(coins[j * lzk:(j + 1) * lzk]) for j in range(k)]
            mt = zook_transcript(F, masks, k, lzk, gamma)
            tr = tuple([mt[0]] + [F.add(F.mul(eps, p), o) for p, o in zip(pc, mt[1:])])
            hist[tr] = hist.get(tr, 0) + 1
        hists.append(hist)
    return hists[0] == hists[1], [len(h) for h in hists]


def main():
    out = []
    F2 = GF256()
    Fp = GFp(257)
    out.append("E1 Zook-style sum-of-univariates masks: rank(masks -> (mu~, h_1..h_k)), Lemma 6.4 needs 1+k(lzk-1)")
    for (k, lzk) in [(2, 3), (3, 3), (4, 4), (5, 3)]:
        for F in (Fp, F2):
            r, exp, zr = e1(F, k, lzk)
            out.append(f"  {F.name:9s} k={k} lzk={lzk}: rank={r} expected={exp} "
                       f"{'OK' if r == exp else 'DEFICIENT'}; rounds with identically-zero mask part: {zr}")
    out.append("E2 suffix-selector masks over GF(2^8): formula/initial/final identities, rank, gamma-independence")
    for k in (1, 2, 3, 4):
        for D in (1, 2, 3, 5):
            f, i, fin, rk, exp, gi = e2(F2, k, D)
            out.append(f"  k={k} D={D}: maskRound formula={f} initial=s_1(1):{i} final=suffixEval:{fin} "
                       f"rank={rk}/{exp} gamma-independent={gi}")
    out.append("E3 exhaustive transcript distributions (two witness polys with equal public claim)")
    u, same = e3_suffix(GF4(), k=2, D=2)
    out.append(f"  suffix masks GF(4) k=2 D=2 (4^5 coins): uniform for both={u} identical={same}")
    u, same = e3_suffix(GFp(3), k=2, D=2)
    out.append(f"  suffix masks GF(3) k=2 D=2 (3^5 coins): uniform for both={u} identical={same}")
    same, sizes = e3_zook(GF4(), k=2, lzk=3)
    out.append(f"  Zook masks  GF(4) k=2 lzk=3 (4^6 coins): identical distributions={same} support sizes={sizes}")
    same, sizes = e3_zook(GFp(5), k=2, lzk=3)
    out.append(f"  Zook masks  GF(5) k=2 lzk=3 (5^6 coins): identical distributions={same} support sizes={sizes}")
    print("\n".join(out))


if __name__ == "__main__":
    main()
