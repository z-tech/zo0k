#!/usr/bin/env python3
"""Brute-force soundness checks for the small-mask design (evidence/G03_smallmask/DESIGN.md sect. 4).

Run from the repo root:  python3 -I evidence/G03_smallmask_review/scripts/sm_soundness_check.py
Stdlib only, deterministic.  EXHAUSTIVE OVER THE FRESH CHALLENGE AND OVER ALL PROVER MESSAGES, ON TOY CODES
(GF(16), novel-basis RS on an affine domain, n = 8): REGRESSION EVIDENCE, NOT A PROOF.

Claims are the DESIGN's analysis claims, evaluated on arbitrary (malformed) words and ARBITRARY decoded mask cells:
  D_{j}(theta) := Close(Enc v, O^{(j)}) and sum_b [<v_b, k^{(j)}_b> + M'(theta_{<=j}, b) + c' theta_1..theta_j b_1..] = run_j
(D2 != none is a separate prefix conjunct: if it fails every D-claim is false.)

  S1  masked fold round, mu = 1 and both rounds of mu = 2: for every prefix with not-D_{j-1} and EVERY message
      (c0,c2), #{theta : D_j} <= max(e_CA, 2) (case split) <= n + 2 (DESIGN row); e_CA computed exactly
  S2  NEGATIVE: unconstrained s_1 (s_1(1) != 0) with no mu~/eps: a false claim passes the fold round for all theta
  S3  NEGATIVE (message order): masks fixed after theta (i.e. W2 sent late): a false claim passes for all theta
  S4  moved gamma round, N6 on (G_a, folded F) and (G2, W2), adversarial mu': #{gamma : C_gamma} <= case max <= n_a+n_b+1
  S5  padded switch: Pr_{Q,zeta}[D_{s+1,0}] exactly <= (A/n)^t (1 - 1/q) + 1/q for arbitrary next oracles with pads;
      pad cells of the next oracle never change the claim
  S6  terminal after not-C_gamma: max over (u_a, u2) of Pr_{Q,S2}[accept] <= max(A_a/n_a, A_b/n_b) (t = 1)
"""
import itertools
import os
import random
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from smr_lib import GF, NovelBasis, NovelCode, independent_betas  # noqa: E402

RESULTS = []


def report(tag, ok, text):
    RESULTS.append(ok)
    print("  [%s] %s %s" % ("PASS" if ok else "FAIL", tag, text))
    sys.stdout.flush()


F = GF(4)
Q_ = F.q
rng = random.Random(31337)
NB = NovelBasis(F, independent_betas(F, 4, rng))
n = 8
CA_ = NovelCode(NB, 3, 2, affine=True)      # fold / terminal code: RS[8,2], A-radius: 2 delta n <= n - K = 6
CB_ = NovelCode(NB, 3, 3, affine=True)      # aux code W2: RS[8,3], 2 delta n <= 5 -> e = 2
e_of = {2: 3, 3: 2}                         # floor(delta n) at the largest admissible delta
mul = F.mul


def codewords(code):
    out = []
    for msg in itertools.product(range(Q_), repeat=code.K):
        out.append((list(msg), [code.enc_scalar(msg, s) for s in range(code.n)]))
    return out


CW_A = codewords(CA_)
CW_B = codewords(CB_)


def dec_col(cws, y, e):
    """unique message within distance e (None if none); returns (msg, agreement set)."""
    for msg, c in cws:
        dist = sum(1 for a, b in zip(c, y) if a != b)
        if dist <= e:
            return msg, frozenset(i for i in range(len(y)) if c[i] == y[i])
    return None


def dec_interleaved(cws, cols, e):
    """cols: list of columns (each length n).  Close^m iff a common agreement set of size >= n - e."""
    res = []
    common = frozenset(range(n))
    for y in cols:
        d = dec_col(cws, y, e)
        if d is None:
            return None
        res.append(d[0])
        common &= d[1]
    if len(common) >= n - e:
        return res
    return None


def ip(a, b):
    r = 0
    for x, y in zip(a, b):
        r ^= mul(x, y)
    return r


def fold_cols(cols, th):
    h = len(cols) // 2
    return [[a ^ mul(th, a ^ b) for a, b in zip(cols[i], cols[i + h])] for i in range(h)]


def fold_vecs(vs, th):
    h = len(vs) // 2
    return [[a ^ mul(th, a ^ b) for a, b in zip(vs[i], vs[i + h])] for i in range(h)]


def mask_val(mvals, X):
    """M'(X) = tail + m1 (X1^2+X1) prod_{l>1} X_l + sum_{j>=2} (m_j1 X_j + m_j2 X_j^2) prod_{l>j} X_l."""
    mu = len(X)
    tot = mvals["tail"]
    for j in range(1, mu + 1):
        y = X[j - 1]
        suf = 1
        for l_ in range(j + 1, mu + 1):
            suf = mul(suf, X[l_ - 1])
        if j == 1:
            tot ^= mul(mul(mvals["m1"], mul(y, y) ^ y), suf)
        else:
            tot ^= mul(mul(mvals["m%d1" % j], y) ^ mul(mvals["m%d2" % j], mul(y, y)), suf)
    return tot


def rand_mask(mu):
    d = {"m1": rng.randrange(Q_), "tail": rng.randrange(Q_)}
    for j in range(2, mu + 1):
        d["m%d1" % j] = rng.randrange(Q_)
        d["m%d2" % j] = rng.randrange(Q_)
    return d


# ============================================================================================ S1
def claim_value(V, kern, mvals, cprime, prefix_theta, mu):
    """sum_b [<V_b, k_b> + M'(prefix, b) + c' prod(prefix) prod(b)] over the remaining mu - len(prefix) bits;
    V, kern are the decoded / kernel columns AFTER folding by prefix (len = 2^(mu-len(prefix)))."""
    rest = mu - len(prefix_theta)
    tot = 0
    for r in range(1 << rest):
        b = [(r >> (rest - 1 - i)) & 1 for i in range(rest)]
        idx = 0
        for bit in b:
            idx = 2 * idx + bit
        tot ^= ip(V[idx], kern[idx])
        X = list(prefix_theta) + b
        tot ^= mask_val(mvals, X)
        pr = 1
        for x in X:
            pr = mul(pr, x)
        tot ^= mul(cprime, pr)
    return tot


def enc_cols(msgs):
    return [[CA_.enc_scalar(m, s) for s in range(n)] for m in msgs]


def make_word(kind, mcols):
    """kind: far | close | line (far word whose fold line is close at chosen thetas)."""
    if kind == "far":
        return [[rng.randrange(Q_) for _ in range(n)] for _ in range(mcols)], None
    if kind == "close":
        msgs = [[rng.randrange(Q_) for _ in range(2)] for _ in range(mcols)]
        cols = enc_cols(msgs)
        errs = rng.sample(range(n), rng.randrange(0, e_of[2] + 1))
        for r in errs:
            for c in range(mcols):
                if rng.random() < 0.7:
                    cols[c][r] ^= rng.randrange(1, Q_)
        return cols, msgs
    if kind == "line4":
        # lo = c_lo + E1, d = c_d + E2 on a common 4-row support with 4 distinct ratios E1/E2: the fold
        # lo + theta d has 3 error rows (<= e) at 4 values of theta -> e_CA = 4 > 2 while the word is far
        h = mcols // 2
        ml = [[rng.randrange(Q_) for _ in range(2)] for _ in range(h)]
        md = [[rng.randrange(Q_) for _ in range(2)] for _ in range(h)]
        lo, dd = enc_cols(ml), enc_cols(md)
        sup = rng.sample(range(n), 4)
        ratios = rng.sample(range(1, Q_), 4)
        for c in range(h):
            for r, rt in zip(sup, ratios):
                E2 = rng.randrange(1, Q_)
                dd[c][r] ^= E2
                lo[c][r] ^= mul(rt, E2)               # E1 + rt E2 = 0 at theta = rt
        hi = [[a ^ b for a, b in zip(lo[c], dd[c])] for c in range(h)]
        return lo + hi, (ml, md)
    # line: lo = c_lo + E, d = lo + hi = c_d + th0^{-1} E  -> lo + th0 * d is a codeword (row support of E is 4 > e)
    h = mcols // 2
    th0 = rng.randrange(1, Q_)
    lo = enc_cols([[rng.randrange(Q_) for _ in range(2)] for _ in range(h)])
    dd = enc_cols([[rng.randrange(Q_) for _ in range(2)] for _ in range(h)])
    sup = rng.sample(range(n), 4)
    for c in range(h):
        for r in sup:
            E = rng.randrange(1, Q_)
            lo[c][r] ^= E
            dd[c][r] ^= mul(F.inv(th0), E)
    hi = [[a ^ b for a, b in zip(lo[c], dd[c])] for c in range(h)]
    return lo + hi, None


def s1_round(mu, j, trials):
    """fold round j of a stage with mu folds; prefix: word O^{(j-1)} with m' = 2^(mu-j+1) columns, theta_{<j}."""
    worst_ratio_ok = True
    stats = {"far": [0, 0], "close": [0, 0]}
    attained2 = 0
    viol = 0
    for t in range(trials):
        mcols = 1 << (mu - j + 1)
        kind = ("far", "close", "line", "line4")[t % 4]
        O, parts = make_word(kind, mcols)
        kern = [[rng.randrange(Q_) for _ in range(2)] for _ in range(mcols)]
        mvals = rand_mask(mu)                            # arbitrary ("malicious") decoded mask cells
        cprime = rng.randrange(Q_)
        pref = [rng.randrange(Q_) for _ in range(j - 1)]
        V = dec_interleaved(CW_A, O, e_of[2])
        run = rng.randrange(Q_)
        if kind == "line4":
            # adversarial running value: run := H(0) + H(1) with H the claim polynomial of the codeword part,
            # so a single message (c0,c2) matches h* at every theta where the fold is close
            ml, md = parts
            cw = ml + [[a ^ b for a, b in zip(x, y)] for x, y in zip(ml, md)]
            run = 0
            for th in (0, 1):
                Vf = fold_vecs(cw, th)
                run ^= claim_value(Vf, fold_vecs(kern, th), mvals, cprime, pref + [th], mu)
        if V is not None:
            true_val = claim_value(V, kern, mvals, cprime, pref, mu)
            if run == true_val:
                run ^= rng.randrange(1, Q_)              # force not-D_{j-1}
        # per theta: is the fold close, and the true value h*(theta)
        hstar = {}
        e_ca = 0
        for th in range(Q_):
            Of = fold_cols(O, th)
            Vf = dec_interleaved(CW_A, Of, e_of[2])
            if Vf is None:
                continue
            e_ca += 1
            kf = fold_vecs(kern, th)
            hstar[th] = claim_value(Vf, kf, mvals, cprime, pref + [th], mu)
        best = 0
        for c0 in range(Q_):
            for c2 in range(Q_):
                c1 = run ^ c2
                cnt = 0
                for th, hv in hstar.items():
                    if (c0 ^ mul(c1, th) ^ mul(c2, mul(th, th))) == hv:
                        cnt += 1
                best = max(best, cnt)
        case = "close" if V is not None else "far"
        bound = 2 if case == "close" else e_ca
        if best > bound or best > n + 2 or (case == "far" and e_ca > n):
            viol += 1
        if case == "close" and best == 2:
            attained2 += 1
        if case == "far" and best > 2:
            stats["far_gt2"] = stats.get("far_gt2", 0) + 1
        stats["eca_max"] = max(stats.get("eca_max", 0), e_ca if case == "far" else 0)
        stats[case][0] += 1
        stats[case][1] = max(stats[case][1], best)
    return viol, stats, attained2


def part_S1():
    print("S1: masked fold round with arbitrary decoded masks (bad event not-D_{j-1} and D_j)")
    for (mu, j, trials) in ((1, 1, 120), (2, 1, 60), (2, 2, 120)):
        viol, stats, att = s1_round(mu, j, trials)
        report("S1(mu=%d,j=%d)" % (mu, j), viol == 0 and stats.get("far_gt2", 0) > 0,
               "%d prefixes (far %d, close %d), max over ALL 256 messages: far case <= exact CA count e_CA "
               "(max e_CA %d <= n = 8), worst %d, CA term > 2 attained on %d far prefixes (so it cannot be dropped); "
               "close case worst %d (<= 2, attained on %d); violations %d; DESIGN row (n+2)/|F| = 10/16"
               % (trials, stats["far"][0], stats["close"][0], stats["eca_max"], stats["far"][1],
                  stats.get("far_gt2", 0), stats["close"][1], att, viol))


# ============================================================================================ S2, S3
def part_S2_S3():
    print("S2/S3: negative controls (why sum-zero and why W2-before-theta)")
    # S2: unconstrained s_1 = a1 Y + a2 Y^2 (a1 + a2 free), no mu~, no eps.  Close word, FALSE unmasked claim.
    passes = []
    for _ in range(20):
        msgs = [[rng.randrange(Q_) for _ in range(2)] for _ in range(2)]
        O = enc_cols(msgs)
        kern = [[rng.randrange(Q_) for _ in range(2)] for _ in range(2)]
        cprime = rng.randrange(Q_)
        true_unmasked = ip(msgs[0], kern[0]) ^ ip(msgs[1], kern[1]) ^ cprime
        run = true_unmasked ^ rng.randrange(1, Q_)           # false claim
        tail = rng.randrange(Q_)
        a1 = rng.randrange(Q_)
        a2 = a1 ^ run ^ true_unmasked                          # s_1(1) = a1 + a2 = gap: masked sum equals run

        def Gp(x):
            Vx = [m0 ^ mul(x, m0 ^ m1) for m0, m1 in zip(msgs[0], msgs[1])]
            kx = [k0 ^ mul(x, k0 ^ k1) for k0, k1 in zip(kern[0], kern[1])]
            return ip(Vx, kx) ^ tail ^ mul(a1, x) ^ mul(a2, mul(x, x)) ^ mul(cprime, x)
        g0, g1, g2 = Gp(0), Gp(1), Gp(2)
        # honest round polynomial of G' (degree 2): coefficients from 3 values
        c0 = g0
        # solve c1, c2 from g1 = c0 + c1 + c2, g2 = c0 + 2 c1 + 4 c2
        A = [[1, 1], [2, mul(2, 2)]]
        det = mul(A[0][0], A[1][1]) ^ mul(A[0][1], A[1][0])
        r1, r2 = g1 ^ c0, g2 ^ c0
        c1 = mul(F.inv(det), mul(r1, A[1][1]) ^ mul(r2, A[0][1]))
        c2 = mul(F.inv(det), mul(A[0][0], r2) ^ mul(A[1][0], r1))
        ok_sum = (c1 ^ c2) == run                            # verifier's c1 := run + c2 is consistent
        cnt = 0
        for th in range(Q_):
            v = [m0 ^ mul(th, m0 ^ m1) for m0, m1 in zip(msgs[0], msgs[1])]
            k = [k0 ^ mul(th, k0 ^ k1) for k0, k1 in zip(kern[0], kern[1])]
            claim = ip(v, k) ^ tail ^ mul(a1, th) ^ mul(a2, mul(th, th)) ^ mul(cprime, th)
            hv = c0 ^ mul(run ^ c2, th) ^ mul(c2, mul(th, th))
            cnt += int(ok_sum and claim == hv)
        passes.append(cnt)
    report("S2", min(passes) == Q_, "unconstrained mask, no mu~/eps: false claims survive the fold round for %d/%d "
           "theta in every one of 20 prefixes (Pr = 1): SM1 (s_1(1) = 0 for every coin value) is load-bearing"
           % (min(passes), Q_))
    # S3: masks chosen after theta: the prover picks tail' so that the claim holds at the drawn theta
    allth = []
    for _ in range(20):
        msgs = [[rng.randrange(Q_) for _ in range(2)] for _ in range(2)]
        kern = [[rng.randrange(Q_) for _ in range(2)] for _ in range(2)]
        cprime = rng.randrange(Q_)
        true_unmasked = ip(msgs[0], kern[0]) ^ ip(msgs[1], kern[1]) ^ cprime
        run = true_unmasked ^ rng.randrange(1, Q_)
        c0, c2 = rng.randrange(Q_), rng.randrange(Q_)
        m1 = rng.randrange(Q_)
        cnt = 0
        for th in range(Q_):
            v = [m0 ^ mul(th, m0 ^ m1_) for m0, m1_ in zip(msgs[0], msgs[1])]
            k = [k0 ^ mul(th, k0 ^ k1) for k0, k1 in zip(kern[0], kern[1])]
            hv = c0 ^ mul(run ^ c2, th) ^ mul(c2, mul(th, th))
            tail_after = hv ^ ip(v, k) ^ mul(m1, mul(th, th) ^ th) ^ mul(cprime, th)   # chosen after theta
            claim = ip(v, k) ^ tail_after ^ mul(m1, mul(th, th) ^ th) ^ mul(cprime, th)
            cnt += int(claim == hv)
        allth.append(cnt)
    report("S3", min(allth) == Q_, "mask cells fixed AFTER theta (W2 sent late): a false claim passes for %d/%d theta "
           "(Pr = 1): W2 must precede the first fold challenge, as DESIGN sect. 4 requires" % (min(allth), Q_))


# ============================================================================================ S4
def part_S4():
    print("S4: moved gamma round: N6 on (G_a, folded F_{S-1}) [RS(8,2)] and (G2, W2) [RS(8,3)]")
    ea, eb = e_of[2], e_of[3]
    viol_sum = viol_max = 0
    classes = {}
    worst = {}
    for t in range(240):
        kind = t % 6
        # words: kind 0 random; 1 Ga-line adversarial; 2 W2-line adversarial; 3 both close, false claim;
        #        4 W2 far (D2 = none) with close F; 5 F far, W2 close
        def close_word(cws, code, e):
            msg = [rng.randrange(Q_) for _ in range(code.K)]
            c = [code.enc_scalar(msg, s) for s in range(n)]
            for r in rng.sample(range(n), rng.randrange(0, e + 1)):
                c[r] ^= rng.randrange(1, Q_)
            return c

        def far_word():
            return [rng.randrange(Q_) for _ in range(n)]

        def line_pair(code):
            g0 = rng.randrange(1, Q_)
            a = [code.enc_scalar([rng.randrange(Q_) for _ in range(code.K)], s) for s in range(n)]
            b = [code.enc_scalar([rng.randrange(Q_) for _ in range(code.K)], s) for s in range(n)]
            for r in rng.sample(range(n), 4):
                E = rng.randrange(1, Q_)
                a[r] ^= E
                b[r] ^= mul(F.inv(g0), E)      # a + g0 b is a codeword; a, b far
            return a, b
        if kind == 0:
            Ga, Fw, G2, W2 = far_word(), far_word(), far_word(), far_word()
        elif kind == 1:
            Ga, Fw = line_pair(CA_)
            G2, W2 = close_word(CW_B, CB_, eb), close_word(CW_B, CB_, eb)
        elif kind == 2:
            Ga, Fw = close_word(CW_A, CA_, ea), close_word(CW_A, CA_, ea)
            G2, W2 = line_pair(CB_)
        elif kind == 3:
            Ga, Fw = close_word(CW_A, CA_, ea), close_word(CW_A, CA_, ea)
            G2, W2 = close_word(CW_B, CB_, eb), close_word(CW_B, CB_, eb)
        elif kind == 4:
            Ga, Fw = close_word(CW_A, CA_, ea), close_word(CW_A, CA_, ea)
            G2, W2 = far_word(), far_word()
        else:
            Ga, Fw = far_word(), far_word()
            G2, W2 = close_word(CW_B, CB_, eb), close_word(CW_B, CB_, eb)
        kp = [rng.randrange(Q_) for _ in range(2)]
        sg = [rng.randrange(Q_) for _ in range(3)]
        dF = dec_col(CW_A, Fw, ea)
        dW = dec_col(CW_B, W2, eb)
        run = rng.randrange(Q_)
        if dF is not None and dW is not None and (ip(dF[0], kp) ^ ip(dW[0], sg)) == run:
            run ^= 1                                         # force not-D_{S-1,mu}
        # joint closeness of the pairs (2-column interleaved)
        jA = dec_interleaved(CW_A, [Ga, Fw], ea) is not None
        jB = dec_interleaved([(m_, c_) for m_, c_ in CW_B], [G2, W2], eb) is not None
        # per gamma: decodings of the line words
        info = {}
        eA = eB = 0
        for g in range(Q_):
            la = [x ^ mul(g, y) for x, y in zip(Ga, Fw)]
            lb = [x ^ mul(g, y) for x, y in zip(G2, W2)]
            da, db = dec_col(CW_A, la, ea), dec_col(CW_B, lb, eb)
            eA += da is not None
            eB += db is not None
            if da is not None and db is not None:
                info[g] = ip(da[0], kp) ^ ip(db[0], sg) ^ mul(g, run)
        best = 0
        for mup in range(Q_):
            best = max(best, sum(1 for g, val in info.items() if val == mup))
        cap_sum = n + n + 1
        if jA and jB:
            cap = 1
        elif not jA and jB:
            cap = eA
        elif jA and not jB:
            cap = eB
        else:
            cap = min(eA, eB)
        viol_sum += best > cap_sum
        viol_max += best > max(cap, 0) and not (cap == 0 and best == 0)
        key = ("closeA" if jA else "farA") + "/" + ("closeB" if jB else "farB")
        classes[key] = classes.get(key, 0) + 1
        worst[key] = max(worst.get(key, 0), best)
    # tightness: (G_a, F) far with 4 close gamma values, (G2, W2) close, run chosen so that the slope vanishes
    tight = 0
    for _ in range(30):
        ma, mf = [rng.randrange(Q_) for _ in range(2)], [rng.randrange(Q_) for _ in range(2)]
        Ga = [CA_.enc_scalar(ma, s) for s in range(n)]
        Fw = [CA_.enc_scalar(mf, s) for s in range(n)]
        sup, ratios = rng.sample(range(n), 4), rng.sample(range(1, Q_), 4)
        for r, rt in zip(sup, ratios):
            E2 = rng.randrange(1, Q_)
            Fw[r] ^= E2
            Ga[r] ^= mul(rt, E2)
        mg2, mw2 = [rng.randrange(Q_) for _ in range(3)], [rng.randrange(Q_) for _ in range(3)]
        G2 = [CB_.enc_scalar(mg2, s) for s in range(n)]
        W2 = [CB_.enc_scalar(mw2, s) for s in range(n)]
        kp = [rng.randrange(Q_) for _ in range(2)]
        sg = [rng.randrange(Q_) for _ in range(3)]
        run = ip(mf, kp) ^ ip(mw2, sg)            # D_pre is false anyway: F is far
        if dec_col(CW_A, Fw, ea) is not None:
            continue
        vals = {}
        for g in range(Q_):
            la = [x ^ mul(g, y) for x, y in zip(Ga, Fw)]
            lb = [x ^ mul(g, y) for x, y in zip(G2, W2)]
            da, db = dec_col(CW_A, la, ea), dec_col(CW_B, lb, eb)
            if da is not None and db is not None:
                v_ = ip(da[0], kp) ^ ip(db[0], sg) ^ mul(g, run)
                vals[v_] = vals.get(v_, 0) + 1
        tight = max(tight, max(vals.values()) if vals else 0)
    report("S4a", viol_sum == 0 and tight > 1, "240 prefixes, adversarial mu' (all 16): #{gamma : C_gamma} <= "
           "n_a + n_b + 1 = 17 (DESIGN row) in all; violations %d; adversarial far (G_a, F) pair attains %d > 1 "
           "(the CA term of the moved gamma round cannot be dropped)" % (viol_sum, tight))
    report("S4b", viol_max == 0, "per-prefix case split (both pairs jointly close: <= 1; a far pair: <= its exact CA "
           "count; both far: <= min) holds in all; class counts %s; worst counts %s" % (classes, worst))


# ============================================================================================ S5
def part_S5():
    print("S5: padded switch round (next oracle O_{s+1} with m=2 columns, kap = 1 fresh pad per column)")
    # level s: folded single-column word F_s on RS(8,2) (K_s = 2); next level: v'' in F^2 placed one cell per column
    # after one fresh pad: column c = (pad_c, v''_c) on RS(8,2).  Kernel = (0, khat_c).  t = 1 query, zeta in F.
    A_star = n - e_of[2] - 1                  # A := ceil((1-delta) n) - 1 with delta n = 3  -> 4
    viol = 0
    pad_inv = True
    worst = 0
    for t in range(150):
        kind = t % 3
        tightcase = (t % 5 == 4)
        if tightcase:
            # F_s = Enc(m) with 4 corrupted rows (agreement exactly A = 4), next oracle encodes m, run := <m,k'>
            m_ = [rng.randrange(Q_) for _ in range(2)]
            Fs = [CA_.enc_scalar(m_, s) for s in range(n)]
            for r in rng.sample(range(n), 4):
                Fs[r] ^= rng.randrange(1, Q_)
        elif kind == 0:
            Fs = [rng.randrange(Q_) for _ in range(n)]
        else:
            msg = [rng.randrange(Q_) for _ in range(2)]
            Fs = [CA_.enc_scalar(msg, s) for s in range(n)]
            for r in rng.sample(range(n), rng.randrange(0, 4)):
                Fs[r] ^= rng.randrange(1, Q_)
        kprime = [rng.randrange(Q_) for _ in range(2)]
        run = rng.randrange(Q_)
        dFs = dec_col(CW_A, Fs, e_of[2])
        if tightcase and dFs is None:
            run = ip(m_, kprime)
        if dFs is not None and ip(dFs[0], kprime) == run:
            run ^= 1                                          # not-D_{s,mu}
        # next oracle: arbitrary decodable word (any pads) or far word
        if tightcase:
            V = [[rng.randrange(Q_), m_[0]], [rng.randrange(Q_), m_[1]]]
            Onext = enc_cols(V)
        elif rng.random() < 0.8:
            V = [[rng.randrange(Q_), rng.randrange(Q_)] for _ in range(2)]     # (pad_c, body_c)
            Onext = enc_cols(V)
        else:
            Onext = [[rng.randrange(Q_) for _ in range(n)] for _ in range(2)]
        Vd = dec_interleaved(CW_A, Onext, e_of[2])
        cnt = 0
        for x in range(n):
            for z in range(Q_):
                khat = [kprime[i] ^ mul(z, CA_.Bas[x][i]) for i in range(2)]
                run2 = run ^ mul(z, Fs[x])
                if Vd is None:
                    continue
                vpp = [Vd[0][1], Vd[1][1]]                     # non-pad cells, flattened
                lhs = ip([Vd[0][0], Vd[0][1]], [0, khat[0]]) ^ ip([Vd[1][0], Vd[1][1]], [0, khat[1]])
                cnt += int(lhs == run2)
                # pad invariance: changing the pads never changes the claim
                lhs2 = ip([Vd[0][0] ^ 5, Vd[0][1]], [0, khat[0]]) ^ ip([Vd[1][0] ^ 7, Vd[1][1]], [0, khat[1]])
                pad_inv &= lhs2 == lhs and lhs == ip(vpp, khat)
        pr_num = cnt                                           # out of n * Q_
        bound_num = A_star * Q_ * (Q_ - 1) // Q_ + n           # (A/n)(1-1/q) + 1/q  scaled by n*q:  A(q-1) + n
        bound_num = A_star * (Q_ - 1) + n
        worst = max(worst, pr_num)
        viol += pr_num > bound_num
    report("S5", viol == 0 and pad_inv and worst == A_star * (Q_ - 1) + n,
           "150 prefixes (far / close-with-false-claim F_s; arbitrary padded next oracles; adversarial agreement-A "
           "case): Pr_{Q,zeta}[D_{s+1,0}] <= (A/n)(1-1/q) + 1/q = %d/%d; worst observed %d/%d (bound attained); "
           "pad cells never change the claim" % (A_star * (Q_ - 1) + n, n * Q_, worst, n * Q_))


# ============================================================================================ S6
def part_S6():
    print("S6: terminal round after not-C_gamma (t_{S-1} = t_2 = 1), max over all (u_a, u2)")
    A_a, A_b = n - e_of[2] - 1, n - e_of[3] - 1
    viol = 0
    worst = 0
    for t in range(60):
        Ga = [rng.randrange(Q_) for _ in range(n)]
        Fw = [rng.randrange(Q_) for _ in range(n)]
        G2 = [rng.randrange(Q_) for _ in range(n)]
        W2 = [rng.randrange(Q_) for _ in range(n)]
        if t % 2:   # make the gamma-lines close to exercise the kernel-equation branch
            msg = [rng.randrange(Q_) for _ in range(2)]
            Ga = [CA_.enc_scalar(msg, s) for s in range(n)]
            Fw = [CA_.enc_scalar([rng.randrange(Q_) for _ in range(2)], s) for s in range(n)]
        tight_msgB = None
        if t % 3 == 2:   # tight: line A a codeword, line B = codeword with 3 corrupted rows (agreement A_b = 5)
            tight_msgB = [rng.randrange(Q_) for _ in range(3)]
            G2 = [CB_.enc_scalar(tight_msgB, s) for s in range(n)]
            W2 = [0] * n
            for r in rng.sample(range(n), 3):
                G2[r] ^= rng.randrange(1, Q_)
        kp = [rng.randrange(Q_) for _ in range(2)]
        sg = [rng.randrange(Q_) for _ in range(3)]
        g = rng.randrange(Q_)
        run, mup = rng.randrange(Q_), rng.randrange(Q_)
        la = [x ^ mul(g, y) for x, y in zip(Ga, Fw)]
        lb = [x ^ mul(g, y) for x, y in zip(G2, W2)]
        da, db = dec_col(CW_A, la, e_of[2]), dec_col(CW_B, lb, e_of[3])
        if tight_msgB is not None and da is not None and db is None:
            mup = ip(da[0], kp) ^ ip(tight_msgB, sg) ^ mul(g, run)     # adversarial aggregate
        target = mup ^ mul(g, run)
        if da is not None and db is not None and (ip(da[0], kp) ^ ip(db[0], sg)) == target:
            mup ^= 1                                           # force not-C_gamma
            target = mup ^ mul(g, run)
        bestA = {}
        for msg, c in CW_A:
            ag = sum(1 for a, b in zip(c, la) if a == b)
            kv = ip(msg, kp)
            bestA[kv] = max(bestA.get(kv, 0), ag)
        bestB = {}
        for msg, c in CW_B:
            ag = sum(1 for a, b in zip(c, lb) if a == b)
            kv = ip(msg, sg)
            bestB[kv] = max(bestB.get(kv, 0), ag)
        best = 0
        for kv, agA in bestA.items():
            agB = bestB.get(kv ^ target, 0)
            best = max(best, agA * agB)                        # Pr = (agA/n)(agB/n)
        worst = max(worst, best)
        bound = max(A_a * n, A_b * n)                          # max(A_a/n, A_b/n) scaled by n^2
        viol += best > bound
    report("S6", viol == 0 and worst == max(A_a * n, A_b * n), "60 prefixes: max_{u_a,u2} Pr[accept] <= "
           "max(A_a/n_a, A_b/n_b) = %d/64; worst observed %d/64 (bound attained)" % (max(A_a * n, A_b * n), worst))


def main():
    t0 = time.time()
    print("Toy setting: GF(16); C_a = novel-basis RS(n=8, K=2) on an affine domain, e = 3; C_b = RS(8,3), e = 2")
    part_S1()
    part_S2_S3()
    part_S4()
    part_S5()
    part_S6()
    print("SUMMARY: %d/%d checks pass%s  (%.1f s)" % (sum(RESULTS), len(RESULTS),
                                                    "" if all(RESULTS) else "  -- SOME FAILED", time.time() - t0))
    return 0 if all(RESULTS) else 1


if __name__ == "__main__":
    sys.exit(main())
