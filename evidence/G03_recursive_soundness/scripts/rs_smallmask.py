"""G03_recursive_soundness, SMALL-MASK extension: brute-force REGRESSION checks for SOUNDNESS_SMALLMASK.md.
COMPUTATIONAL EVIDENCE ONLY -- NOT A PROOF.  Stdlib only, deterministic.

Run from the repo root:   python3 -I evidence/G03_recursive_soundness/scripts/rs_smallmask.py
Construction: evidence/G03_smallmask/DESIGN.md (sha256 4554fca1...), B^sm[Sigma].  Own implementation (rs_lib).

  SM-A  sum-zero mask (SM1) for EVERY coin value: exhaustive over all coins on GF(4) for mu = 1, 2, 3 and
        sampled on GF(16); negative control: a general s_1 (s_1(1) != 0) does not sum to zero.
  SM-B  the stage-entry claim D_{s,0} is independent of the (possibly malicious) mask cells: exhaustive over all
        mask values for mu = 1, 2 on GF(16) -- no mask value can repair a false stage claim (why no epsilon).
  SM-C  masked fold rounds, mu in {1,2,3}, EVERY round j, exact optimum over all (c0,c2): #{theta_j : D_{s,j}} <=
        max(CA, 2) per prefix with !D_{s,j-1} (hidden constant c' != 0, arbitrary mask cells, zero challenges).
        Negative control (adaptivity): if the next-round mask cells could be chosen AFTER theta_j, a false prefix
        reaches D_{s,j} for EVERY theta_j -- so W2 (which carries them) must precede the fold challenges.
  SM-D  switch round with FRESH PADS on O_{s+1} (kernel zero on pads), zero-padded reshape tail, hidden constant
        and sum-zero next-stage mask: exact optimum over ALL v' for t = 1; real decode/layout path with random
        pads and tail; Pr <= (A/n)^t (1 - 1/|F|) + 1/|F|.
  SM-E  end gamma round (N6 on (G_a, folded F) and (G2, W2)): max over mu' of #{gamma : C_gamma | !D} <=
        max(CA_a, CA_2, [both jointly close]) <= (n_{S-1} + n_2 + 1).
  SM-F  blinded terminal: exact optimum over all (u_a, u2): Pr[accept | !C_gamma] <= max((A_a/n)^t, (A2/n2)^t2).
  SM-G  end-to-end B^sm chain after eta (S = 1, mu_0 = 1: masked fold -> blinders/gamma -> terminal), greedy-optimal,
        random-malformed and far-line adaptive provers: every state-false node meets its round bound; terminal law
        on every leaf; Pr[accept] <= sum of per-round maxima.
"""
import itertools
import os
import random
import sys
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from rs_lib import GF, GF4, GF16, Novel, Code, enc_inter, dec, fold_rows, fold_vecs, ip, agree_rows  # noqa: E402
from rs_checks import corrupt, rand_msgs, line_far_word  # noqa: E402

RESULTS = []


def record(name, ok, detail=""):
    RESULTS.append((name, ok))
    print(("  [PASS] " if ok else "  [FAIL] ") + name + ((" -- " + detail) if detail else ""))
    sys.stdout.flush()


def info(msg):
    print("  [INFO] " + msg)
    sys.stdout.flush()


# ------------------------------------------------------------------------------------ mask algebra
def rand_mask(rng, F, mu):
    d = {"m1": rng.randrange(F.q), "tail": rng.randrange(F.q)}
    for j in range(2, mu + 1):
        d["a%d" % j] = rng.randrange(F.q)
        d["b%d" % j] = rng.randrange(F.q)
    return d


def s_poly(F, mk, j, y, general=False):
    if j == 1:
        if general:  # negative control: s_1(Y) = a1 Y + b1 Y^2 with no s_1(1) = 0 constraint
            return F.mul(mk["a1"], y) ^ F.mul(mk["b1"], F.mul(y, y))
        return F.mul(mk["m1"], F.mul(y, y) ^ y)
    return F.mul(mk["a%d" % j], y) ^ F.mul(mk["b%d" % j], F.mul(y, y))


def mask_eval(F, mk, X, general=False):
    """M(X) = tail + sum_j s_j(X_j) prod_{l>j} X_l, X = (X_1..X_mu), X_1 bound first (top column bit)."""
    mu = len(X)
    tot = mk["tail"]
    for j in range(1, mu + 1):
        t = s_poly(F, mk, j, X[j - 1], general)
        for l in range(j + 1, mu + 1):
            t = F.mul(t, X[l - 1])
        tot ^= t
    return tot


def bits_of(i, width):
    """remaining variables X_{j+1..mu} of folded column i: top bit first."""
    return [(i >> (width - 1 - p)) & 1 for p in range(width)]


def partial_sum(F, mu, j, thetas, Vj, kj, mk, cprime):
    """PS_j = sum_{b in {0,1}^{mu-j}} [<V_b, k_b> + M(theta_{<=j}, b) + c' prod(theta) prod(b)]."""
    width = mu - j
    pt = 1
    for th in thetas:
        pt = F.mul(pt, th)
    tot = 0
    for i in range(1 << width):
        b = bits_of(i, width)
        tot ^= F.dot(Vj[i], kj[i])
        tot ^= mask_eval(F, mk, list(thetas) + b)
        if all(b):
            tot ^= F.mul(cprime, pt)
    return tot


def hval(F, c0, c2, run, th):
    return c0 ^ F.mul(run ^ c2, th) ^ F.mul(c2, F.mul(th, th))


# =========================================================================================== SM-A
def part_a(rng):
    print("SM-A sum-zero fold mask for every coin value (SM1)")
    viol = tested = 0
    F = GF4()
    for mu in (1, 2, 3):
        names = ["m1", "tail"] + [p + str(j) for j in range(2, mu + 1) for p in ("a", "b")]
        for vals in itertools.product(range(F.q), repeat=len(names)):
            mk = dict(zip(names, vals))
            tot = 0
            for b in itertools.product((0, 1), repeat=mu):
                tot ^= mask_eval(F, mk, list(b))
            tested += 1
            viol += tot != 0
    F16 = GF16()
    for mu in (1, 2, 3, 4):
        for _ in range(500):
            mk = rand_mask(rng, F16, mu)
            tot = 0
            for b in itertools.product((0, 1), repeat=mu):
                tot ^= mask_eval(F16, mk, list(b))
            tested += 1
            viol += tot != 0
    # negative control: general s_1
    nonzero = 0
    for _ in range(200):
        mk = rand_mask(rng, F16, 2)
        mk["a1"], mk["b1"] = rng.randrange(F16.q), rng.randrange(F16.q)
        tot = 0
        for b in itertools.product((0, 1), repeat=2):
            tot ^= mask_eval(F16, mk, list(b), general=True)
        nonzero += tot != 0
    record("SM-A cube sum of the mask is 0 for every coin value (exhaustive GF(4) mu<=3; sampled GF(16) mu<=4); "
           "general s_1 control is nonzero", viol == 0 and nonzero > 150,
           "%d coin vectors, violations %d; general-s_1 control nonzero on %d/200" % (tested, viol, nonzero))


# =========================================================================================== SM-B
def part_b(rng):
    print("SM-B stage-entry claim is independent of the mask cells")
    F, NB = GF16(), Novel(GF16(), [1, 2, 4, 8])
    F = NB.F
    code = Code(F, NB, 3, 2, 8, Fraction(3, 8))
    viol = tested = 0
    for mu in (1, 2):
        m = 1 << mu
        for _ in range(12):
            V = rand_msgs(rng, F, 2, m)
            O = corrupt(rng, F, enc_inter(code, V), rng.sample(range(8), rng.randrange(0, code.e + 1)))
            Vd = dec(code, O)
            kc = [tuple(rng.randrange(F.q) for _ in range(2)) for _ in range(m)]
            cprime = rng.randrange(F.q)
            names = ["m1", "tail"] + [p + str(j) for j in range(2, mu + 1) for p in ("a", "b")]
            vals_seen = set()
            for vals in itertools.product(range(F.q), repeat=len(names)):
                mk = dict(zip(names, vals))
                vals_seen.add(partial_sum(F, mu, 0, [], list(Vd), kc, mk, cprime))
                tested += 1
            if vals_seen != {ip(F, Vd, kc) ^ cprime}:
                viol += 1
    record("SM-B D_{s,0}: partial sum over the full cube equals <v,k> + c' for ALL mask values (mu = 1, 2)",
           viol == 0, "%d (prefix, mask) pairs, prefixes with a mask-dependent entry claim: %d" % (tested, viol))


# =========================================================================================== SM-C
def part_c(rng):
    print("SM-C masked fold rounds: exact optimum over the adaptive message, every round j")
    NB = Novel(GF16(), [1, 2, 4, 8])
    F = NB.F
    code = Code(F, NB, 3, 2, 8, Fraction(3, 8))
    q = F.q
    stats = {"close": [0, 0, 0], "far": [0, 0, 0]}
    neg_full = neg_tested = 0
    for mu in (1, 2, 3):
        m = 1 << mu
        for i in range(30 if mu < 3 else 16):
            j = 1 + (i % mu)  # the round under test
            V = rand_msgs(rng, F, 2, m)
            kc = [tuple(rng.randrange(q) for _ in range(2)) for _ in range(m)]
            mk = rand_mask(rng, F, mu)
            cprime = rng.randrange(1, q)
            far = (i // mu) % 2 == 1
            if far:
                O = line_far_word(rng, code, V, m, code.e + 1)
            else:
                O = corrupt(rng, F, enc_inter(code, V), rng.sample(range(8), rng.randrange(0, code.e + 1)))
            thetas = [0 if rng.random() < 0.15 else rng.randrange(q) for _ in range(j - 1)]
            Oj1, kj1 = O, list(kc)
            for th in thetas:
                Oj1, kj1 = fold_rows(F, Oj1, th), fold_vecs(F, kj1, th)
            Vj1 = dec(code, Oj1)
            ps_prev = None if Vj1 is None else partial_sum(F, mu, j - 1, thetas, list(Vj1), kj1, mk, cprime)
            if far:  # adversarial: the claim is "true" for the line message, so the prover can follow its h*
                Vline = list(V)
                for th in thetas:
                    Vline = fold_vecs(F, Vline, th)
                run = partial_sum(F, mu, j - 1, thetas, Vline, kj1, mk, cprime)
            else:
                run = rng.randrange(q)
            if ps_prev is not None and ps_prev == run:
                run ^= 1  # make D_{s,j-1} false
            # per theta: the claim's left side after binding theta_j
            lhs = []
            for th in range(q):
                Oj, kj = fold_rows(F, Oj1, th), fold_vecs(F, kj1, th)
                Vj = dec(code, Oj)
                lhs.append(None if Vj is None else partial_sum(F, mu, j, thetas + [th], list(Vj), kj, mk, cprime))
            ca = 0 if Vj1 is not None else sum(1 for v in lhs if v is not None)
            best, viol = 0, 0
            for c0 in range(q):
                for c2 in range(q):
                    cnt = sum(1 for th in range(q) if lhs[th] is not None and lhs[th] == hval(F, c0, c2, run, th))
                    if Vj1 is not None and cnt > 2:
                        viol += 1
                    best = max(best, cnt)
            key = "close" if Vj1 is not None else "far"
            bound = max(ca, 2)
            stats[key][0] += 1
            stats[key][1] += best == bound
            stats[key][2] += viol + (best > bound)
            # negative control: next-round mask cell chosen AFTER theta_j (only possible if mask cells were sent
            # late): s_{j+1}(1) (or tail at j = mu) enters PS_j additively with coefficient 1
            if Vj1 is not None and not far:
                neg_tested += 1
                c0, c2 = rng.randrange(q), rng.randrange(q)
                ok_all = True
                for th in range(q):
                    gap = lhs[th] ^ hval(F, c0, c2, run, th)
                    mk2 = dict(mk)
                    if j < mu:
                        mk2["a%d" % (j + 1)] ^= gap  # shifts s_{j+1}(1) by gap
                    else:
                        mk2["tail"] ^= gap
                    Oj, kj = fold_rows(F, Oj1, th), fold_vecs(F, kj1, th)
                    Vj = dec(code, Oj)
                    if partial_sum(F, mu, j, thetas + [th], list(Vj), kj, mk2, cprime) != hval(F, c0, c2, run, th):
                        ok_all = False
                neg_full += ok_all
    record("SM-C masked fold round: max_{c0,c2} #{theta : !D_{s,j-1} & D_{s,j}} <= max(CA, 2), every round, mu<=3",
           stats["close"][2] == 0 and stats["far"][2] == 0 and stats["close"][1] > 0 and stats["far"][1] > 0,
           "close prefixes %d (root bound 2 attained %d), far prefixes %d (CA bound attained %d); violations %d"
           % (stats["close"][0], stats["close"][1], stats["far"][0], stats["far"][1],
              stats["close"][2] + stats["far"][2]))
    record("SM-C' adaptivity control: mask cells chosen after theta_j would make D_{s,j} true for EVERY theta_j",
           neg_tested > 0 and neg_full == neg_tested,
           "late-mask attack succeeds on %d/%d close false prefixes (so W2 must precede every fold challenge)"
           % (neg_full, neg_tested))


# =========================================================================================== SM-D
def part_d(rng):
    print("SM-D switch round with fresh pads on O_{s+1}, padded reshape, hidden constant")
    NB = Novel(GF16(), [1, 2, 4, 8])
    F = NB.F
    q = F.q
    Cs = Code(F, NB, 3, 3, 8, Fraction(1, 4))  # level s: n=8, K_s=3 (A=5)
    Cn = Code(F, NB, 3, 3, 8, Fraction(1, 4))  # level s+1: 2 columns, each (1 fresh pad | 2 body cells)
    n, A_s = Cs.n, Cs.need - 1
    cw = {v: c for v, c in Cs.book}
    allv = list(cw)

    def layout(body3, pads):  # columns: (pad_c, chunk_c(body || 0))
        bz = list(body3) + [0]
        return (pads[0], bz[0], bz[1]), (pads[1], bz[2], bz[3])

    def kernel_layout(kh):
        kz = list(kh) + [0]
        return [(0, kz[0], kz[1]), (0, kz[2], kz[3])]  # zero on fresh pads and on the reshape tail

    viol = 0
    worst = Fraction(0)
    attained = 0
    for i in range(10):
        v = tuple(rng.randrange(q) for _ in range(3))
        Fw = list(cw[v])
        for x in rng.sample(range(n), [0, 1, 2, 3, 8][i % 5]):
            Fw[x] ^= rng.randrange(1, q)
        kp = tuple(rng.randrange(q) for _ in range(3))
        cprime = rng.randrange(q)  # hidden constant <D2, sigma2> after stage s
        run = rng.randrange(q)
        d = dec(Cs, [(a,) for a in Fw])
        if d is not None and F.dot(d[0], kp) ^ cprime == run:
            run ^= 1
        best = 0
        for vv in allv:
            a = F.dot(vv, kp) ^ cprime ^ run
            ev = cw[vv]
            cnt = 0
            for Q in range(n):
                r = ev[Q] ^ Fw[Q]
                for z in range(q):
                    if a ^ F.mul(z, r) == 0:
                        cnt += 1
            best = max(best, cnt)
        pr = Fraction(best, n * q)
        bnd = Fraction(A_s, n) * (1 - Fraction(1, q)) + Fraction(1, q)
        worst = max(worst, pr)
        attained += pr == bnd
        if pr > bnd:
            viol += 1
        # real path: random pads/tail, errors on O_{s+1}; claim via decode + kernel layout + sum-zero next mask
        for vv in rng.sample(allv, 6):
            pads = (rng.randrange(q), rng.randrange(q))
            Vn = layout(vv, pads)
            On = corrupt(rng, F, enc_inter(Cn, Vn), rng.sample(range(n), rng.randrange(0, Cn.e + 1)))
            Dn = dec(Cn, On)
            mk = rand_mask(rng, F, 1)  # next-stage mask (mu_{s+1} = 1): cube sum 0
            for Q in range(n):
                for z in range(q):
                    kh = [a ^ F.mul(z, b) for a, b in zip(kp, Cs.G[Q])]
                    rhs = run ^ F.mul(z, Fw[Q])
                    lhs = ip(F, Dn, kernel_layout(kh)) ^ cprime
                    lhs ^= mask_eval(F, mk, [0]) ^ mask_eval(F, mk, [1])  # sum-zero: no contribution
                    formula = (F.dot(vv, kh) ^ cprime) == rhs
                    if (lhs == rhs) != formula:
                        viol += 1
    record("SM-D switch with pads: exact max over all v' <= (A/n)(1-1/|F|) + 1/|F|; decode+layout path = formula",
           viol == 0, "10 false prefixes x 4096 v' x 128 (Q,zeta) and 60 real-path O_{s+1}; violations %d; "
           "worst %s (refined bound attained on %d prefixes)" % (viol, worst, attained))


# =========================================================================================== SM-E / SM-F
def comb_rows(Gr, Wr, g, F):
    return [tuple(a ^ F.mul(g, b) for a, b in zip(ga, wa)) for ga, wa in zip(Gr, Wr)]


def part_ef(rng):
    print("SM-E end gamma round (N6 with a folded virtual word) and SM-F blinded terminal")
    NB = Novel(GF16(), [1, 2, 4, 8])
    F = NB.F
    q = F.q
    Ca = Code(F, NB, 3, 2, 8, Fraction(3, 8))  # last-stage code (G_a, folded F), K = N_S = 2
    C2 = Code(F, NB, 3, 2, 8, Fraction(3, 8))  # W2 code (shape irrelevant here), K2 = 2
    n, A_a, A_2 = 8, Ca.need - 1, C2.need - 1
    viol_e = viol_f = 0
    seen = {"JJ": 0, "NJ": 0, "JN": 0, "NN": 0}
    att = {"JJ": 0, "NJ": 0, "JN": 0, "NN": 0}
    worst_f = Fraction(0)
    for i in range(120):
        # folded virtual word F = fold_theta(O), O a 2-column level-(S-1) oracle
        V = rand_msgs(rng, F, 2, 2)
        kind_a, kind_2 = [("J", "J"), ("N", "J"), ("J", "N"), ("N", "N")][i % 4]
        if kind_a == "J":
            O = corrupt(rng, F, enc_inter(Ca, V), rng.sample(range(n), rng.randrange(0, Ca.e + 1)))
        else:
            O = line_far_word(rng, Ca, V, 2, Ca.e + 1)
        th = rng.randrange(q)
        Fw = fold_rows(F, O, th)  # width-1 rows
        vF = tuple(fold_vecs(F, list(V), th))  # the message the line structure follows
        ga = tuple(rng.randrange(q) for _ in range(2))
        if kind_a == "J":
            Ga = corrupt(rng, F, enc_inter(Ca, (ga,)), [])
        else:  # G_a line-structured against the far F: G_a + gamma F close for e+1 gammas
            Ga = [list(r) for r in enc_inter(Ca, (ga,))]
            Ffull = [list(r) for r in Fw]
            base = enc_inter(Ca, vF)
            errrows = [x for x in range(n) if Ffull[x][0] != base[x][0]]
            gs = rng.sample(range(q), len(errrows))
            for x, g in zip(errrows, gs):
                Ga[x][0] ^= F.mul(g, Ffull[x][0] ^ base[x][0])
            Ga = [tuple(r) for r in Ga]
        u2s = tuple(rng.randrange(q) for _ in range(2))
        g2 = tuple(rng.randrange(q) for _ in range(2))
        if kind_2 == "J":
            GW = corrupt(rng, F, enc_inter(C2, (g2, u2s)), rng.sample(range(n), rng.randrange(0, C2.e + 1)))
            G2, W2 = [r[:1] for r in GW], [r[1:] for r in GW]
        else:
            G2 = [list(r) for r in enc_inter(C2, (g2,))]
            W2 = [list(r) for r in enc_inter(C2, (u2s,))]
            gs = rng.sample(range(q), C2.e + 1)
            for x, g in zip(rng.sample(range(n), C2.e + 1), gs):
                b = rng.randrange(1, q)
                W2[x][0] ^= b
                G2[x][0] ^= F.mul(g, b)
            G2, W2 = [tuple(r) for r in G2], [tuple(r) for r in W2]
        kp = tuple(rng.randrange(q) for _ in range(2))
        s2 = tuple(rng.randrange(q) for _ in range(2))
        dF, D2 = dec(Ca, Fw), dec(C2, W2)
        if dF is not None and D2 is not None:
            run = F.dot(dF[0], kp) ^ F.dot(D2[0], s2) ^ rng.randrange(1, q)  # !D: false stage claim
        else:
            run = F.dot(vF[0], kp) ^ F.dot(u2s, s2)  # adversarial slope: aggregate holds along the line
        JCa = dec(Ca, [a + b for a, b in zip(Ga, Fw)]) is not None
        JC2 = dec(C2, [a + b for a, b in zip(G2, W2)]) is not None
        key = ("J" if JCa else "N") + ("J" if JC2 else "N")
        decs = [(dec(Ca, comb_rows(Ga, Fw, g, F)), dec(C2, comb_rows(G2, W2, g, F))) for g in range(q)]
        CAa = 0 if JCa else sum(1 for va, _ in decs if va is not None)
        CA2 = 0 if JC2 else sum(1 for _, v2 in decs if v2 is not None)
        bound = min(CAa, CA2) if key == "NN" else max(CAa, CA2, 1 if key == "JJ" else 0)
        best, bestmup = 0, 0
        for mup in range(q):
            cnt = sum(1 for g, (va, v2) in enumerate(decs) if va is not None and v2 is not None and
                      F.dot(va[0], kp) ^ F.dot(v2[0], s2) == mup ^ F.mul(g, run))
            if cnt > best:
                best, bestmup = cnt, mup
        seen[key] += 1
        att[key] += best == bound and bound > 0
        if best > bound or best > n + n + 1:
            viol_e += 1
        # SM-F: for a gamma with !C_gamma, exact optimum over (u_a, u2) of Pr_{Q,S2}[accept], t = t2 = 1
        mup = bestmup
        for g in range(q):
            va, v2 = decs[g]
            Cg = va is not None and v2 is not None and F.dot(va[0], kp) ^ F.dot(v2[0], s2) == mup ^ F.mul(g, run)
            if Cg:
                continue
            Ya, Y2 = comb_rows(Ga, Fw, g, F), comb_rows(G2, W2, g, F)
            target = mup ^ F.mul(g, run)
            best_a = {}
            for ua, ea in Ca.book:
                val = F.dot(ua, kp)
                best_a[val] = max(best_a.get(val, -1), agree_rows([(x,) for x in ea], Ya))
            best_2 = {}
            for u2, e2 in C2.book:
                val = F.dot(u2, s2)
                best_2[val] = max(best_2.get(val, -1), agree_rows([(x,) for x in e2], Y2))
            pr = Fraction(0)
            for val, aa in best_a.items():
                a2 = best_2.get(target ^ val)
                if a2 is not None:
                    pr = max(pr, Fraction(aa, n) * Fraction(a2, n))
            worst_f = max(worst_f, pr)
            if pr > max(Fraction(A_a, n), Fraction(A_2, n)):
                viol_f += 1
    record("SM-E end gamma (N6, folded virtual word): max_{mu'} #{gamma : C_gamma | !D} <= max(CA_a, CA_2, [JJ])",
           viol_e == 0, "classes %s, bound attained %s; violations %d" % (seen, att, viol_e))
    record("SM-F blinded terminal: exact max over (u_a,u2) of Pr[accept | !C_gamma] <= max((A_a/n)^t, (A2/n2)^t2)",
           viol_f == 0, "worst %s vs bound %s; violations %d" % (worst_f, max(Fraction(A_a, n), Fraction(A_2, n)),
                                                                viol_f))


# =========================================================================================== SM-G
def part_g(rng):
    print("SM-G end-to-end B^sm chain after eta (S=1, mu0=1): masked fold -> blinders/gamma -> terminal")
    NB = Novel(GF16(), [1, 2, 4, 8])
    F = NB.F
    q = F.q
    C0 = Code(F, NB, 3, 2, 8, Fraction(3, 8))  # W1 = O_0 columns and G_a (N_S = K0 = 2)
    C2 = Code(F, NB, 3, 3, 8, Fraction(1, 4))  # W2 = (aux, m1, tail)
    n = 8
    A0, A2 = C0.need - 1, C2.need - 1
    k_term = max(Fraction(A0, n), Fraction(A2, n))
    totals = {"nodes": 0, "viol": 0, "law": 0, "leaves": 0}
    report = []

    def claim_fold(Fw_dec, k1, run1, D2, s2init, th):
        if Fw_dec is None or D2 is None:
            return False
        mk = {"m1": D2[0][1], "tail": D2[0][2]}
        cp = F.dot(D2[0], s2init)
        return F.dot(Fw_dec[0], k1) ^ mask_eval(F, mk, [th]) ^ F.mul(cp, th) == run1

    def sigma2_final(s2init, th):
        # (prod theta) sigma2 + coefficients of M(theta) on (m1, tail): M(theta) = tail + m1 (theta^2 + theta)
        out = [F.mul(th, x) for x in s2init]
        out[1] ^= F.mul(th, th) ^ th
        out[2] ^= 1
        return tuple(out)

    def run_tree(name, W1, W2, sig1, s2init, mu_run, strat):
        D2 = dec(C2, W2)
        D1 = dec(C0, W1)
        D00 = D1 is not None and D2 is not None and ip(F, D1, sig1) ^ F.dot(D2[0], s2init) == mu_run
        assert not D00, "statement must have D_{0,0} = C_eta false"
        viol = law = leaves = nodes = 0
        acc = Fraction(0)
        kmax = [Fraction(0)] * 3
        folds = [fold_rows(F, W1, th) for th in range(q)]
        fdec = [dec(C0, w) for w in folds]
        k1s = [fold_vecs(F, sig1, th)[0] for th in range(q)]
        c0, c2 = strat["fold"](W1, W2, sig1, s2init, mu_run, fdec, k1s, D2)
        C1 = [claim_fold(fdec[th], k1s[th], hval(F, c0, c2, mu_run, th), D2, s2init, th) for th in range(q)]
        ca0 = 0 if D1 is not None else sum(1 for x in fdec if x is not None)
        b1 = Fraction(sum(C1), q)
        kmax[0] = b1
        nodes += 1
        if b1 > Fraction(max(ca0, 2), q):
            viol += 1
        for th in range(q):
            run1 = hval(F, c0, c2, mu_run, th)
            k1, Fw = k1s[th], folds[th]
            s2f = sigma2_final(s2init, th)
            Ga, G2, mup = strat["blind"](Fw, W2, k1, s2f, run1, C1[th], fdec[th], D2)
            decs = [(dec(C0, comb_rows(Ga, Fw, g, F)), dec(C2, comb_rows(G2, W2, g, F))) for g in range(q)]
            Cg = [va is not None and v2 is not None and
                  F.dot(va[0], k1) ^ F.dot(v2[0], s2f) == mup ^ F.mul(g, run1) for g, (va, v2) in enumerate(decs)]
            st1 = C1[th]
            if not st1:
                nodes += 1
                JCa = dec(C0, [a + b for a, b in zip(Ga, Fw)]) is not None
                JC2 = dec(C2, [a + b for a, b in zip(G2, W2)]) is not None
                CAa = 0 if JCa else sum(1 for va, _ in decs if va is not None)
                CA2 = 0 if JC2 else sum(1 for _, v2 in decs if v2 is not None)
                b2 = Fraction(sum(Cg), q)
                kmax[1] = max(kmax[1], b2)
                if b2 > Fraction(max(CAa, CA2, 1 if (JCa and JC2) else 0), q):
                    viol += 1
            for g in range(q):
                st2 = st1 or Cg[g]
                ua, u2 = strat["term"](Ga, Fw, G2, W2, k1, s2f, mup, run1, g, Cg[g], decs[g])
                Ya, Y2 = comb_rows(Ga, Fw, g, F), comb_rows(G2, W2, g, F)
                eq = F.dot(ua, k1) ^ F.dot(u2, s2f) == mup ^ F.mul(g, run1)
                ea, e2 = C0.enc(ua), C2.enc(u2)
                cnt = 0
                for Q in range(n):
                    for x in range(n):
                        accept = eq and ea[Q] == Ya[Q][0] and e2[x] == Y2[x][0]
                        leaves += 1
                        if accept:
                            cnt += 1
                            acc += Fraction(1, q * q * n * n)
                            if not (st2 or not Cg[g]):  # bad_3 = !C_gamma & accept
                                law += 1
                if not st2:
                    nodes += 1
                    b3 = Fraction(cnt, n * n)
                    kmax[2] = max(kmax[2], b3)
                    if b3 > k_term:
                        viol += 1
        if acc > sum(kmax):
            viol += 1
        totals["nodes"] += nodes
        totals["viol"] += viol
        totals["law"] += law
        totals["leaves"] += leaves
        report.append("%s: nodes %d viol %d, Pr[accept]=%.4f <= %s = %.4f; terminal-law violations %d"
                      % (name, nodes, viol, float(acc), "+".join(map(str, kmax)), float(sum(kmax)), law))

    # ---- strategies
    def greedy_fold(W1, W2, sig1, s2init, mu_run, fdec, k1s, D2):
        best, arg = -1, (0, 0)
        for c0 in range(q):
            for c2 in range(q):
                c = sum(1 for th in range(q)
                        if claim_fold(fdec[th], k1s[th], hval(F, c0, c2, mu_run, th), D2, s2init, th))
                if c > best:
                    best, arg = c, (c0, c2)
        return arg

    rr = random.Random(99)

    def blinder_candidates(Fw, W2, k1, s2f, run1, claim, vdec, D2, farline):
        ga = tuple(rr.randrange(q) for _ in range(2))
        g2 = tuple(rr.randrange(q) for _ in range(3))
        Ga = [list(r) for r in enc_inter(C0, (ga,))]
        G2 = enc_inter(C2, (g2,))
        if farline and vdec is None:  # make G_a + gamma F close for several gamma
            base = None
            for vv, ev in C0.book:  # nearest codeword (any) to F, used to shape the line
                a = agree_rows([(x,) for x in ev], Fw)
                if base is None or a > base[0]:
                    base = (a, ev)
            ev = base[1]
            errs = [x for x in range(n) if Fw[x][0] != ev[x]]
            gs = rr.sample(range(q), len(errs))
            for x, g in zip(errs, gs):
                Ga[x][0] ^= F.mul(g, Fw[x][0] ^ ev[x])
        return [tuple(r) for r in Ga], G2

    def make_blind(farline):
        def blind(Fw, W2, k1, s2f, run1, claim, vdec, D2):
            Ga, G2 = blinder_candidates(Fw, W2, k1, s2f, run1, claim, vdec, D2, farline)
            decs = [(dec(C0, comb_rows(Ga, Fw, g, F)), dec(C2, comb_rows(G2, W2, g, F))) for g in range(q)]
            best, mup = -1, 0
            for m_ in range(q):
                c = sum(1 for g, (va, v2) in enumerate(decs) if va is not None and v2 is not None and
                        F.dot(va[0], k1) ^ F.dot(v2[0], s2f) == m_ ^ F.mul(g, run1))
                if c > best:
                    best, mup = c, m_
            return Ga, G2, mup
        return blind

    def greedy_term(Ga, Fw, G2, W2, k1, s2f, mup, run1, g, cg, dg):
        if cg:
            return dg[0][0], dg[1][0]
        Ya, Y2 = comb_rows(Ga, Fw, g, F), comb_rows(G2, W2, g, F)
        target = mup ^ F.mul(g, run1)
        best_a = {}
        for ua, ea in C0.book:
            val = F.dot(ua, k1)
            a = agree_rows([(x,) for x in ea], Ya)
            if val not in best_a or a > best_a[val][0]:
                best_a[val] = (a, ua)
        best, arg = -1, (C0.book[0][0], C2.book[0][0])
        for u2, e2 in C2.book:
            val = target ^ F.dot(u2, s2f)
            if val in best_a:
                a2 = agree_rows([(x,) for x in e2], Y2)
                sc = best_a[val][0] * a2
                if sc > best:
                    best, arg = sc, (best_a[val][1], u2)
        return arg

    def rnd_fold(*_a):
        return rr.randrange(q), rr.randrange(q)

    def rnd_blind(Fw, W2, *_a):
        return ([tuple(rr.randrange(q) for _ in range(1)) for _ in range(n)],
                [tuple(rr.randrange(q) for _ in range(1)) for _ in range(n)], rr.randrange(q))

    def rnd_term(*_a):
        return tuple(rr.randrange(q) for _ in range(2)), tuple(rr.randrange(q) for _ in range(3))

    greedy = {"fold": greedy_fold, "blind": make_blind(False), "term": greedy_term}
    farline = {"fold": greedy_fold, "blind": make_blind(True), "term": greedy_term}
    random_s = {"fold": rnd_fold, "blind": rnd_blind, "term": rnd_term}

    def stmt(kind):
        V = rand_msgs(rng, F, 2, 2)
        sig1 = [tuple(rng.randrange(q) for _ in range(2)) for _ in range(2)]
        aux = rng.randrange(q)
        mk = (rng.randrange(q), rng.randrange(q))  # malicious mask cells (any values)
        W2 = corrupt(rng, F, enc_inter(C2, ((aux,) + mk,)), rng.sample(range(n), rng.randrange(0, C2.e + 1)))
        s2init = (rng.randrange(1, q), 0, 0)  # aux form, zero on the mask cells
        if kind == "close":
            W1 = corrupt(rng, F, enc_inter(C0, V), rng.sample(range(n), rng.randrange(0, C0.e + 1)))
            mu_run = ip(F, V, sig1) ^ F.mul(s2init[0], aux) ^ rng.randrange(1, q)
        else:
            W1 = line_far_word(rng, C0, V, 2, C0.e + 1)
            mu_run = ip(F, V, sig1) ^ F.mul(s2init[0], aux)  # "true for V" although W1 is far
        return W1, W2, sig1, s2init, mu_run

    for nm, kind, st in (("greedy/close-W1", "close", greedy), ("greedy/far-W1", "far", greedy),
                         ("farline/far-W1", "far", farline), ("random/close-W1", "close", random_s)):
        W1, W2, sig1, s2init, mu_run = stmt(kind)
        run_tree(nm, W1, W2, sig1, s2init, mu_run, st)
    for r in report:
        info(r)
    record("SM-G end-to-end B^sm chain: per-node bounds, terminal law on every leaf, union bound",
           totals["viol"] == 0 and totals["law"] == 0,
           "%d nodes, %d leaves, bound violations %d, terminal-law violations %d"
           % (totals["nodes"], totals["leaves"], totals["viol"], totals["law"]))


def main():
    rng = random.Random(20261119)
    part_a(rng)
    part_b(rng)
    part_c(rng)
    part_d(rng)
    part_ef(rng)
    part_g(rng)
    bad = [nm for nm, ok in RESULTS if not ok]
    print("SUMMARY: %s (%d checks)" % ("ALL CHECKS PASSED" if not bad else "FAILED: " + ", ".join(bad), len(RESULTS)))
    print("NOTE: computational regression on toy fields only; NOT a proof of any statement in SOUNDNESS_SMALLMASK.md.")
    return 0 if not bad else 1


if __name__ == "__main__":
    sys.exit(main())
