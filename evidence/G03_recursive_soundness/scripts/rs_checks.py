"""G03_recursive_soundness: brute-force REGRESSION checks for SOUNDNESS.md (COMPUTATIONAL, NOT PROOF).

Run from the repo root:   python3 -I evidence/G03_recursive_soundness/scripts/rs_checks.py
Stdlib only, deterministic (fixed seeds).  Toy fields GF(4), GF(8), GF(16); toy codes n <= 8.
Nothing here is a proof: each item is a consistency check of a paper statement on small instances.

  X1  extractor agreement (SOUNDNESS section 2): explicit per-column Berlekamp-Welch + common-agreement check +
      novel-basis conversion  ==  analysis decoder `dec` (both directions), EXHAUSTIVE on two GF(4) codes
      (all 65,536 two-column words each) and GF(8) (all 4,096 one-column words), sampled + adversarial on
      GF(8)/GF(16) with m in {2,4}.  Also: AGR (dec = some V => E = V) holds WITHOUT the common check, and the
      radius window floor(delta n) <= e < d/2 is load-bearing (negative control with e = floor(delta n) - 1).
  X2  fold commutation and far words (SOUNDNESS 4.2): dec(fold_theta O) = fold_theta dec(O) for EVERY theta when
      O is close; for far O, record #{theta : fold close} (CA count) against n (HYP-CA regression only).
  X3  fold round, EXACT optimal adaptive message (max over all (c0,c2) in F^2): #{theta : D_next} <=
      max(CA(O), 2) per prefix (case split), inclusion [!D_prev & D_next] in CA u root; the CA term is attained.
  X4  switch round with ZERO-PADDED reshape and malicious tail, repeated positions, exhaustive over (Q, zeta):
      exact optimum over ALL next-level messages v' for t = 1; targeted adversaries through the real
      decode/reshape path for t = 2; Pr <= p(1-1/|F|) + 1/|F| <= (A/n)^t + 1/|F|.
  X5  terminal round, EXACT optimum over all terminal vectors v'' (formula cross-checked by brute force over
      (Q, S2)): Pr <= (A/n)^t if Ok2 else (A2/n2)^t2; hence <= max(...).
  X6  repeated positions / with vs without replacement (INFO table; without replacement is not used and not covered
      by I01).
  X7  end-to-end post-gamma mini-chain (fold, switch with padded reshape, fold, terminal) under adaptive provers
      (greedy-optimal per round, random malformed, far-line): per-node exact conditional bad probability <= the
      per-round bound; terminal law (accept => some bad_j) on every leaf; nativeState laws.
  X8  gamma round, two codes one aggregate: #{gamma : C_gamma} <= max(CA_0, CA_2, [both jointly close]) per
      prefix (max over the adaptive mu'); and the link D_{0,0} => C_gamma for every u2.
"""
import itertools
import os
import random
import sys
from fractions import Fraction
from math import comb

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from rs_lib import (GF, GF4, GF8, GF16, Novel, Code, make_gf16_code, enc_inter, dec, E_alg, fold_rows,  # noqa
                    fold_vecs, ip, cols_of, rows_of, agree_rows)

RESULTS = []


def record(name, ok, detail=""):
    RESULTS.append((name, ok))
    print(("  [PASS] " if ok else "  [FAIL] ") + name + ((" -- " + detail) if detail else ""))
    sys.stdout.flush()


def info(msg):
    print("  [INFO] " + msg)
    sys.stdout.flush()


def rand_msgs(rng, F, K, m):
    return tuple(tuple(rng.randrange(F.q) for _ in range(K)) for _ in range(m))


def corrupt(rng, F, rows, xs, cols=None):
    rows = [list(r) for r in rows]
    m = len(rows[0])
    for x in xs:
        while True:
            err = [rng.randrange(F.q) if (cols is None or c in cols) else 0 for c in range(m)]
            if any(err):
                break
        rows[x] = [a ^ b for a, b in zip(rows[x], err)]
    return [tuple(r) for r in rows]


# =========================================================================================== X1
def word_families(rng, code, m, count):
    """close / boundary / per-column-close-but-interleaved-far / far / random words."""
    F, n, e = code.F, code.n, code.e
    out = []
    for i in range(count):
        V = rand_msgs(rng, F, code.K, m)
        base = enc_inter(code, V)
        kind = i % 6
        if kind == 0:  # close: <= e common bad rows
            out.append(corrupt(rng, F, base, rng.sample(range(n), rng.randrange(0, e + 1))))
        elif kind == 1:  # boundary: exactly e and e+1 bad rows
            out.append(corrupt(rng, F, base, rng.sample(range(n), min(n, e + (i // 6) % 2))))
        elif kind == 2:  # every column individually close, supports differ, union > e (interleaved far)
            rows = [list(r) for r in base]
            for c in range(m):
                for x in rng.sample(range(n), e):
                    rows[x][c] ^= rng.randrange(1, F.q)
            out.append([tuple(r) for r in rows])
        elif kind == 3:  # far: many common bad rows
            out.append(corrupt(rng, F, base, rng.sample(range(n), rng.randrange(e + 1, n + 1))))
        elif kind == 4:  # uniformly random
            out.append([tuple(rng.randrange(F.q) for _ in range(m)) for _ in range(n)])
        else:  # errors concentrated in one column only (close iff <= e)
            out.append(corrupt(rng, F, base, rng.sample(range(n), rng.randrange(0, n + 1)), cols={rng.randrange(m)}))
    return out


def x1_compare(code, words):
    eq = agr = 0
    none_ok = 0
    nocheck_extra = 0
    for rows in words:
        d = dec(code, rows)
        a = E_alg(code, rows, common_check=True)
        b = E_alg(code, rows, common_check=False)
        eq += (a == d)
        if d is not None:
            agr += (b == d)
        else:
            none_ok += 1
            nocheck_extra += (b is not None)
    nsome = len(words) - none_ok
    return eq, agr, nsome, none_ok, nocheck_extra


def part_x1(rng):
    print("X1 extractor agreement (E_B core vs analysis dec)")
    # (a) EXHAUSTIVE, GF(4), domain = all of GF(4) (offset 0; d = e = 2 -- outside A-domain, irrelevant here)
    F = GF4()
    NB = Novel(F, [1, 2])
    for K, delta in ((1, Fraction(3, 8)), (2, Fraction(1, 4))):
        code = Code(F, NB, 2, K, 0, delta)
        words = [rows_of([list(c0), list(c1)]) for c0 in itertools.product(range(4), repeat=4)
                 for c1 in itertools.product(range(4), repeat=4)]
        eq, agr, nsome, nnone, extra = x1_compare(code, words)
        record("X1a GF(4) n=4 K=%d delta=%s m=2 EXHAUSTIVE: E_B == dec on all words; AGR without common check" % (K, delta),
               eq == len(words) and agr == nsome,
               "%d words: equal=%d, dec=some %d (AGR ok %d), dec=none %d (no-check variant extracts anyway on %d)"
               % (len(words), eq, nsome, agr, nnone, extra))
    # (b) EXHAUSTIVE m = 1 over GF(8), offset beta_2 (A-domain ok), and sampled m = 2
    F = GF8()
    NB = Novel(F, [1, 2, 4])
    code = Code(F, NB, 2, 2, NB.beta[2], Fraction(1, 4))
    words = [[(a,) for a in w] for w in itertools.product(range(8), repeat=4)]
    eq, agr, nsome, nnone, extra = x1_compare(code, words)
    record("X1b GF(8) n=4 K=2 delta=1/4 m=1 EXHAUSTIVE", eq == len(words) and agr == nsome,
           "%d words: equal=%d, dec=some %d, dec=none %d" % (len(words), eq, nsome, nnone))
    words = word_families(rng, code, 2, 6000)
    eq, agr, nsome, nnone, extra = x1_compare(code, words)
    record("X1b' GF(8) n=4 K=2 m=2 sampled+adversarial", eq == len(words) and agr == nsome,
           "%d words: equal=%d, dec=some %d, dec=none %d, no-check extracts on %d" % (len(words), eq, nsome, nnone, extra))
    # (c) GF(16), n = 8, K in {2, 3}, m in {2, 4}
    for K, m, cnt in ((2, 2, 1800), (2, 4, 900), (3, 2, 360)):
        F, NB, code = make_gf16_code(K)
        words = word_families(rng, code, m, cnt)
        eq, agr, nsome, nnone, extra = x1_compare(code, words)
        record("X1c GF(16) n=8 K=%d delta=%s m=%d sampled+adversarial" % (K, code.delta, m),
               eq == len(words) and agr == nsome,
               "%d words: equal=%d, dec=some %d, dec=none %d, no-check extracts on %d"
               % (len(words), eq, nsome, nnone, extra))
    # (d) radius window: any e with floor(delta n) <= e and 2e < d works; e = floor(delta n) - 1 does not
    F, NB, code = make_gf16_code(2, delta=Fraction(1, 4))  # floor(delta n) = 2, max unique radius 3
    words = word_families(rng, code, 2, 1200)
    big_ok = small_bad = nsome = 0
    for rows in words:
        d = dec(code, rows)
        if E_alg(code, rows, radius=3, common_check=True) == d:
            big_ok += 1
        if d is not None:
            nsome += 1
            if E_alg(code, rows, radius=1, common_check=True) != d:
                small_bad += 1
    record("X1d radius window: e=3 (= floor((n-K)/2) > floor(delta n)=2) still equal; e=1 (< floor(delta n)) breaks AGR",
           big_ok == len(words) and small_bad > 0,
           "e=3 equal on %d/%d; e=1 misses dec=some on %d/%d words (negative control)"
           % (big_ok, len(words), small_bad, nsome))


# =========================================================================================== X2
def line_far_word(rng, code, V, m, nbad, kind="fold"):
    """far m-column word Enc(V)+E whose fold (pairing column i with i+m/2) is close for many theta:
    on each bad row x the fold error (lo_err + th(lo_err+hi_err)) vanishes at a row-specific th_x."""
    F, n = code.F, code.n
    h = m // 2
    rows = [list(r) for r in enc_inter(code, V)]
    ths = rng.sample(range(F.q), nbad) if nbad <= F.q else [rng.randrange(F.q) for _ in range(nbad)]
    for x, th in zip(rng.sample(range(n), nbad), ths):
        for i in range(h):
            b = rng.randrange(1, F.q)  # (lo+hi) error
            a = F.mul(th, b)  # lo error, vanishes at th: a + th*b = 0 in char 2
            rows[x][i] ^= a
            rows[x][i + h] ^= a ^ b
    return [tuple(r) for r in rows]


def part_x2(rng):
    print("X2 fold commutation and far words")
    F, NB, code = make_gf16_code(2)  # n=8, K=2, delta=3/8, e=3
    viol = tested = 0
    for m in (2, 4):
        for _ in range(120):
            V = rand_msgs(rng, F, 2, m)
            O = corrupt(rng, F, enc_inter(code, V), rng.sample(range(8), rng.randrange(0, code.e + 1)))
            assert dec(code, O) == V
            for th in range(F.q):
                tested += 1
                if dec(code, fold_rows(F, O, th)) != tuple(fold_vecs(F, list(V), th)):
                    viol += 1
    record("X2a close O: dec(fold_theta O) = fold_theta(dec O) for every theta (m in {2,4})", viol == 0,
           "%d (word, theta) pairs, violations=%d" % (tested, viol))
    worst = 0
    cnt_far = 0
    for m in (2, 4):
        for i in range(160):
            V = rand_msgs(rng, F, 2, m)
            if i % 2 == 0:
                O = line_far_word(rng, code, V, m, code.e + 1 + (i // 2) % 2)
            else:
                O = corrupt(rng, F, enc_inter(code, V), rng.sample(range(8), rng.randrange(code.e + 1, 9)))
            if dec(code, O) is not None:
                continue
            cnt_far += 1
            ca = sum(1 for th in range(F.q) if dec(code, fold_rows(F, O, th)) is not None)
            worst = max(worst, ca)
    record("X2b far O: CA count #{theta: fold close} <= n (HYP-CA regression only)", worst <= code.n,
           "%d far words; max CA count %d (n = %d, |F| = %d)" % (cnt_far, worst, code.n, F.q))


# =========================================================================================== X3
def fold_round_stats(F, code, O, Kc, run):
    """exact max over all fold messages (c0, c2) of #{theta : D_next}; plus inclusion check."""
    m = len(O[0])
    decs, kfs = [], []
    for th in range(F.q):
        decs.append(dec(code, fold_rows(F, O, th)))
        kfs.append(fold_vecs(F, Kc, th))
    vals = [None if decs[th] is None else ip(F, decs[th], kfs[th]) for th in range(F.q)]
    V0 = dec(code, O)
    hstar = None
    if V0 is not None:
        hstar = [ip(F, fold_vecs(F, list(V0), th), kfs[th]) for th in range(F.q)]
        assert all(decs[th] == tuple(fold_vecs(F, list(V0), th)) for th in range(F.q))
    ca = 0 if V0 is not None else sum(1 for v in vals if v is not None)
    best, viol = 0, 0
    sq = [F.mul(t, t) for t in range(F.q)]
    for c0 in range(F.q):
        for c2 in range(F.q):
            c1 = run ^ c2
            cnt = 0
            for th in range(F.q):
                h = c0 ^ F.mul(c1, th) ^ F.mul(c2, sq[th])
                if vals[th] is not None and vals[th] == h:
                    cnt += 1
                    if V0 is None:
                        pass  # included in CA set by construction (vals not None)
                    elif hstar[th] != h:
                        viol += 1
            if V0 is not None:  # sent h != h* (sums differ), so at most 2 agreements
                if cnt > 2:
                    viol += 1
            best = max(best, cnt)
    return best, ca, viol


def part_x3(rng):
    print("X3 fold round: exact optimum over the adaptive fold message")
    F, NB, code = make_gf16_code(2)
    stats = {"close": [0, 0, 0], "far": [0, 0, 0]}  # prefixes, attained-bound count, violations
    worst_ratio = Fraction(0)
    ca_attained = 0
    for m in (2, 4):
        for i in range(60):
            Kc = [tuple(rng.randrange(F.q) for _ in range(2)) for _ in range(m)]
            V = rand_msgs(rng, F, 2, m)
            mode = i % 3
            if mode == 0:  # close O with a false inner-product claim
                O = corrupt(rng, F, enc_inter(code, V), rng.sample(range(8), rng.randrange(0, code.e + 1)))
                run = ip(F, V, Kc) ^ rng.randrange(1, F.q)
            elif mode == 1:  # far, line-structured; claim "true for V" so the adversary can follow h*_V
                O = line_far_word(rng, code, V, m, code.e + 1)
                run = ip(F, V, Kc)
            else:  # far random-ish
                O = corrupt(rng, F, enc_inter(code, V), rng.sample(range(8), rng.randrange(code.e + 1, 9)))
                run = rng.randrange(F.q)
            V0 = dec(code, O)
            if V0 is not None and ip(F, V0, Kc) == run:
                continue  # prior claim true
            best, ca, viol = fold_round_stats(F, code, O, Kc, run)
            key = "close" if V0 is not None else "far"
            bound = max(ca, 2)
            stats[key][0] += 1
            stats[key][1] += (best == bound)
            stats[key][2] += viol + (best > bound) + (best > code.n + 2)
            worst_ratio = max(worst_ratio, Fraction(best, F.q))
            if key == "far" and best >= 3 and best == ca:
                ca_attained += 1
    ok = stats["close"][2] == 0 and stats["far"][2] == 0 and stats["close"][1] > 0 and ca_attained > 0
    record("X3 fold round: max_{c0,c2} #{theta: !D_prev & D_next} <= max(CA(O), 2); inclusion in CA u root",
           ok, "close prefixes %d (bound 2 attained %d), far prefixes %d (bound attained %d; CA term > 2 attained %d); "
           "violations %d; worst Pr %s vs SPEC (n+2)/|F| = %s"
           % (stats["close"][0], stats["close"][1], stats["far"][0], stats["far"][1], ca_attained,
              stats["close"][2] + stats["far"][2], worst_ratio, Fraction(code.n + 2, F.q)))


# =========================================================================================== X4
def part_x4(rng):
    print("X4 switch round (zeta-batched, zero-padded reshape, malicious tail)")
    F = GF16()
    NB = Novel(F, [1, 2, 4, 8])
    Cs = Code(F, NB, 3, 3, 8, Fraction(1, 4))  # n=8, K_s=3, e=2, need=6, A=5
    Cn = Code(F, NB, 3, 2, 8, Fraction(3, 8))  # next level: m=2 columns, K=2 (m*K = 4 >= 3: one padded cell)
    n, Ks = Cs.n, Cs.K
    A_s = Cs.need - 1
    allv = [v for v, _ in Cs.book]
    cw = {v: c for v, c in Cs.book}

    def prefixes(count):
        out = []
        for i in range(count):
            v = tuple(rng.randrange(F.q) for _ in range(Ks))
            Fw = list(cw[v])
            nerr = [0, 1, 2, 3, 4, 8][i % 6]
            for x in rng.sample(range(n), nerr):
                Fw[x] ^= rng.randrange(1, F.q)
            kp = tuple(rng.randrange(F.q) for _ in range(Ks))
            run = rng.randrange(F.q)
            d = dec(Cs, [(a,) for a in Fw])
            if d is not None and F.dot(d[0], kp) == run:
                run ^= 1  # make the prior claim false
            out.append((Fw, kp, run, d))
        return out

    # (a) t = 1: exact optimum over ALL next-level messages v' (4096), exhaustive (Q, zeta)
    viol = 0
    worst = Fraction(0)
    worst_gap = Fraction(1)
    pre = prefixes(12)
    for Fw, kp, run, d in pre:
        best = 0
        best_bound = Fraction(0)
        for v in allv:
            A = F.dot(v, kp) ^ run
            ev = cw[v]
            cnt = 0
            rz = 0
            for Q in range(n):
                r = ev[Q] ^ Fw[Q]
                if r == 0:
                    rz += 1
                for z in range(F.q):
                    if A ^ F.mul(z, r) == 0:
                        cnt += 1
                        ok = (r == 0 and A == 0) or (r != 0)
                        viol += (not ok)
            # prefix-and-message bound: if A = 0 then p(1-1/q)+1/q else (1-p)/q, p = Pr[r(Q)=0]
            p = Fraction(rz, n)
            b = p * (1 - Fraction(1, F.q)) + Fraction(1, F.q) if A == 0 else (1 - p) * Fraction(1, F.q)
            if Fraction(cnt, n * F.q) != b:
                viol += 1
            if d is not None and v == d[0]:
                if A == 0:
                    viol += 1  # consistent message must have a nonzero kernel residual
            elif A == 0 and rz >= Cs.need:
                viol += 1  # a kernel-satisfying message cannot be close to F (uniqueness)
            if cnt > best:
                best = cnt
                best_bound = b
        pr = Fraction(best, n * F.q)
        worst = max(worst, pr)
        bnd = Fraction(A_s, n) + Fraction(1, F.q)
        if pr > bnd:
            viol += 1
        worst_gap = min(worst_gap, bnd - pr)
    record("X4a switch t=1: exact max over all v' of Pr_{Q,zeta}[D_{s+1,0}] <= (A/n)^t + 1/|F|; inclusion; exact count",
           viol == 0, "%d false prefixes x 4096 v' x 128 (Q,zeta); violations=%d; worst Pr=%s; bound %s"
           % (len(pre), viol, worst, Fraction(A_s, n) + Fraction(1, F.q)))

    # (b) t = 2: targeted adversaries through the real decode / zero-padded reshape path, repeats included
    t = 2
    viol = tested = 0
    worst = Fraction(0)
    pre = prefixes(18)
    allQ = list(itertools.product(range(n), repeat=t))
    allZ = list(itertools.product(range(F.q), repeat=t))
    for Fw, kp, run, d in pre:
        Fcol = [(a,) for a in Fw]
        # adversary candidates for v' (first K_s cells of the flattened next-level message)
        cands = []
        if d is not None:
            cands.append(d[0])  # consistent, false kernel claim
        sat = [v for v in allv if F.dot(v, kp) == run]
        if sat:
            cands.append(max(sat, key=lambda v: agree_rows(cw[v], Fw)))  # max agreement among kernel-satisfiers
            cands.append(sat[rng.randrange(len(sat))])
        cands.append(allv[rng.randrange(len(allv))])
        for v in cands:
            tail = rng.randrange(F.q)  # malicious nonzero tail in the padded cell
            flat = list(v) + [tail]
            Vn = (tuple(flat[0:2]), tuple(flat[2:4]))
            On = corrupt(rng, F, enc_inter(Cn, Vn), rng.sample(range(n), rng.randrange(0, Cn.e + 1)))
            Dn = dec(Cn, On)
            assert Dn == Vn
            A = F.dot(v, kp) ^ run
            agreeQ = [cw[v][x] == Fw[x] for x in range(n)]
            cnt = 0
            for Q in allQ:
                rQ = [cw[v][x] ^ Fw[x] for x in Q]
                for zeta in allZ:
                    kh = list(kp)
                    rhs = run
                    for x, z in zip(Q, zeta):
                        kh = [a ^ F.mul(z, b) for a, b in zip(kh, Cs.G[x])]
                        rhs ^= F.mul(z, Fw[x])
                    padded = kh + [0]
                    kcols = [tuple(padded[0:2]), tuple(padded[2:4])]
                    D_next = ip(F, Dn, kcols) == rhs
                    if D_next:
                        cnt += 1
                        root = any(rQ) and (A ^ sum_xor(F.mul(z, r) for z, r in zip(zeta, rQ))) == 0
                        allin = all(agreeQ[x] for x in Q) and A == 0
                        if not (root or allin):
                            viol += 1
            tested += 1
            pr = Fraction(cnt, len(allQ) * len(allZ))
            worst = max(worst, pr)
            p = Fraction(sum(agreeQ), n) ** t
            b = p * (1 - Fraction(1, F.q)) + Fraction(1, F.q) if A == 0 else (1 - p) * Fraction(1, F.q)
            if pr > b or pr > Fraction(A_s, n) ** t + Fraction(1, F.q):
                viol += 1
    record("X4b switch t=2 via decode+padded reshape (tail != 0, repeated Q): inclusion and Pr <= (A/n)^t + 1/|F|",
           viol == 0 and tested > 50,
           "%d (prefix, adversary) pairs x %d (Q,zeta); violations=%d; worst Pr=%s; bound %s"
           % (tested, len(allQ) * len(allZ), viol, worst, Fraction(A_s, n) ** t + Fraction(1, F.q)))


def sum_xor(it):
    s = 0
    for a in it:
        s ^= a
    return s


# =========================================================================================== X5
def part_x5(rng):
    print("X5 terminal round: exact optimum over the terminal vector")
    F = GF16()
    NB = Novel(F, [1, 2, 4, 8])
    C = Code(F, NB, 3, 3, 8, Fraction(1, 4))  # stage S-1: n=8, K=3, A=5
    C2 = Code(F, NB, 3, 2, 8, Fraction(3, 8))  # W2 code: n2=8, K2=2, A2=4
    n, n2 = C.n, C2.n
    A, A2 = C.need - 1, C2.need - 1
    cw = {v: c for v, c in C.book}
    viol = 0
    worst = {}
    brute_checked = 0
    for i in range(48):
        v = tuple(rng.randrange(F.q) for _ in range(3))
        Fw = list(cw[v])
        for x in rng.sample(range(n), [0, 1, 2, 3, 5, 8][i % 6]):
            Fw[x] ^= rng.randrange(1, F.q)
        kp = tuple(rng.randrange(F.q) for _ in range(3))
        run = rng.randrange(F.q)
        u2s = tuple(rng.randrange(F.q) for _ in range(2))
        Y2 = list(C2.enc(u2s))
        ok2_mode = i % 2
        if ok2_mode:  # Ok2 true: <= e2 errors, u2 = dec(Y2)
            for x in rng.sample(range(n2), rng.randrange(0, C2.e + 1)):
                Y2[x] ^= rng.randrange(1, F.q)
            u2 = u2s
        else:  # Ok2 false: sent u2 differs from dec(Y2) (or Y2 far)
            for x in rng.sample(range(n2), rng.randrange(0, n2 + 1)):
                Y2[x] ^= rng.randrange(1, F.q)
            u2 = tuple(rng.randrange(F.q) for _ in range(2))
        a2 = agree_rows(C2.enc(u2), Y2)
        Ok2 = a2 >= C2.need
        d = dec(C, [(a,) for a in Fw])
        Dprev = Ok2 and d is not None and F.dot(d[0], kp) == run
        if Dprev:
            continue
        for t, t2 in ((1, 1), (2, 1), (2, 2), (3, 2)):
            best, bestv = Fraction(0), None
            for vv, ev in C.book:
                if F.dot(vv, kp) != run:
                    continue
                a = agree_rows(ev, Fw)
                pr = Fraction(a, n) ** t * Fraction(a2, n2) ** t2
                if Ok2 and a >= C.need:
                    viol += 1  # a kernel-satisfying vector close to F contradicts !D_prev under Ok2
                if pr > best:
                    best, bestv = pr, vv
            bound = Fraction(A, n) ** t if Ok2 else Fraction(A2, n2) ** t2
            if best > bound:
                viol += 1
            key = (t, t2)
            worst[key] = max(worst.get(key, Fraction(0)), best)
            if bestv is not None and t * t2 <= 2:  # brute-force cross-check of the product formula
                acc = 0
                tot = 0
                for Q in itertools.product(range(n), repeat=t):
                    for S2 in itertools.product(range(n2), repeat=t2):
                        tot += 1
                        ok = F.dot(bestv, kp) == run and all(C.enc_at(bestv, x) == Fw[x] for x in Q) and \
                            all(C2.enc_at(u2, x) == Y2[x] for x in S2)
                        acc += ok
                if Fraction(acc, tot) != best:
                    viol += 1
                brute_checked += 1
    det = "; ".join("t=%d,t2=%d worst %s (max bound %s)" % (k[0], k[1], w, max(Fraction(A, n) ** k[0], Fraction(A2, n2) ** k[1]))
                    for k, w in sorted(worst.items()))
    record("X5 terminal: max over all v'' of Pr[accept | !D] <= (A/n)^t (Ok2) or (A2/n2)^t2 (!Ok2) <= max(...)",
           viol == 0 and brute_checked > 20, "violations=%d; brute-force cross-checks %d; %s" % (viol, brute_checked, det))


# =========================================================================================== X6
def part_x6():
    print("X6 repeated positions (INFO)")
    n = 8
    rows = []
    for a in (4, 5, 6):
        for t in (2, 3):
            w = Fraction(a, n) ** t
            wo = Fraction(comb(a, t), comb(n, t))
            # brute force: with replacement over all tuples; without replacement over distinct tuples
            T = set(range(a))
            cw_ = sum(1 for Q in itertools.product(range(n), repeat=t) if all(x in T for x in Q))
            cwo = sum(1 for Q in itertools.permutations(range(n), t) if all(x in T for x in Q))
            assert Fraction(cw_, n ** t) == w
            assert Fraction(cwo, len(list(itertools.permutations(range(n), t)))) == wo
            rows.append("a=%d t=%d: with=%s without=%s" % (a, t, w, wo))
    info("Pr[all t queries in an agreement set of size a], n=8 (with replacement is what SPEC 5.2 samples and what "
         "I01 condProb_triple_queries_le covers; without replacement is smaller but NOT covered): " + "; ".join(rows))


# =========================================================================================== X7
class MiniChain:
    """post-gamma chain: stage 0 (m0=2 cols, K0=3, mu0=1) -> switch (t0=1, padded reshape 3 -> 2x2) ->
    stage 1 (m1=2, K1=2, mu1=1) -> terminal (t1=1).  Statement: O_0, kernel k0, run0 with D_{0,0} false."""

    def __init__(self):
        F = self.F = GF16()
        NB = Novel(F, [1, 2, 4, 8])
        self.C0 = Code(F, NB, 3, 3, 8, Fraction(1, 4))
        self.C1 = Code(F, NB, 3, 2, 8, Fraction(3, 8))
        self.n = 8
        self.sq = [F.mul(a, a) for a in range(F.q)]
        self.cw1 = {v: c for v, c in self.C1.book}

    def h(self, c0, c2, run, th):
        F = self.F
        return c0 ^ F.mul(run ^ c2, th) ^ F.mul(c2, self.sq[th])

    @staticmethod
    def reshape(kh):
        p = list(kh) + [0]
        return [tuple(p[0:2]), tuple(p[2:4])]


def part_x7(rng):
    print("X7 end-to-end post-gamma mini-chain under adaptive provers")
    M = MiniChain()
    F, C0, C1, n = M.F, M.C0, M.C1, M.n
    q = F.q
    A0, A1 = C0.need - 1, C1.need - 1
    k_sw = Fraction(A0, n) + Fraction(1, q)
    k_term = Fraction(A1, n)
    totals = {"nodes": 0, "viol": 0, "leaves": 0, "acc": 0, "law": 0}
    report = []

    def run_tree(name, O0, k0, run0, strat):
        viol = 0
        nodes = 0
        acc_mass = Fraction(0)
        law_viol = 0
        leaves = 0
        # ---- round 1: fold of O_0 (prover sends (c0, c2); challenge th0)
        d00 = dec(C0, O0)
        assert not (d00 is not None and ip(F, d00, k0) == run0), "statement must have D_{0,0} false"
        F0s = [fold_rows(F, O0, th) for th in range(q)]
        dF0 = [dec(C0, w) for w in F0s]
        k1s = [fold_vecs(F, k0, th)[0] for th in range(q)]
        c0, c2 = strat["fold0"](O0, k0, run0, dF0, k1s)
        C1v = []
        for th in range(q):
            run1 = M.h(c0, c2, run0, th)
            C1v.append(dF0[th] is not None and F.dot(dF0[th][0], k1s[th]) == run1)
        ca0 = 0 if d00 is not None else sum(1 for x in dF0 if x is not None)
        b1 = Fraction(sum(C1v), q)
        kmax = [b1, Fraction(0), Fraction(0), Fraction(0)]  # observed worst per-round bad probability
        nodes += 1
        if b1 > Fraction(max(ca0, 2), q):
            viol += 1
        for th0 in range(q):
            run1 = M.h(c0, c2, run0, th0)
            k1 = k1s[th0]
            Fw0 = [r[0] for r in F0s[th0]]
            bad = [C1v[th0]]  # bad_0 = C_1 (initial claim false)
            # ---- round 2: prover sends O_1; challenge (Q0, zeta0)
            O1 = strat["switch"](Fw0, k1, run1, C1v[th0], dF0[th0])
            dO1 = dec(C1, O1)
            folds1 = [fold_rows(F, O1, th) for th in range(q)]
            dfold1 = [dec(C1, w) for w in folds1]
            F1s = [[r[0] for r in folds1[th]] for th in range(q)]
            agr1 = [[(vv, agree_rows(ev, F1s[th])) for vv, ev in C1.book] for th in range(q)]
            ca1 = 0 if dO1 is not None else sum(1 for x in dfold1 if x is not None)
            st_prev = any(bad)
            cnt2 = 0
            for Q0 in range(n):
                for z0 in range(q):
                    kh = [a ^ F.mul(z0, b) for a, b in zip(k1, C0.G[Q0])]
                    run2 = run1 ^ F.mul(z0, Fw0[Q0])
                    kc1 = M.reshape(kh)
                    C2v = dO1 is not None and ip(F, dO1, kc1) == run2
                    bad2 = (not C1v[th0]) and C2v
                    cnt2 += bad2 and not st_prev
                    # ---- round 3: stage-1 fold message; challenge th1
                    c0p, c2p = strat["fold1"](O1, dO1, dfold1, kc1, run2, C2v)
                    C3v = []
                    for th1 in range(q):
                        run3 = M.h(c0p, c2p, run2, th1)
                        k2 = fold_vecs(F, kc1, th1)[0]
                        C3v.append(dfold1[th1] is not None and F.dot(dfold1[th1][0], k2) == run3)
                    st2 = st_prev or bad2
                    if not st2:
                        nodes += 1
                        b3 = Fraction(sum(1 for th1 in range(q) if (not C2v) and C3v[th1]), q)
                        kmax[2] = max(kmax[2], b3)
                        if b3 > Fraction(max(ca1, 2), q):
                            viol += 1
                    for th1 in range(q):
                        run3 = M.h(c0p, c2p, run2, th1)
                        k2 = fold_vecs(F, kc1, th1)[0]
                        F1 = F1s[th1]
                        bad3 = (not C2v) and C3v[th1]
                        # ---- round 4: terminal vector; challenge Q1
                        vT = strat["term"](F1, k2, run3, C3v[th1], dfold1[th1], agr1[th1])
                        st3 = st2 or bad3
                        accs = []
                        for Q1 in range(n):
                            accept = F.dot(vT, k2) == run3 and M.cw1[vT][Q1] == F1[Q1]
                            accs.append(accept)
                            bad4 = (not C3v[th1]) and accept
                            leaves += 1
                            w = Fraction(1, q * n * q * q * n)
                            if accept:
                                acc_mass += w
                                if not (st3 or bad4):
                                    law_viol += 1  # terminal law: accept => some bad_j
                        if not st3:
                            nodes += 1
                            b4 = Fraction(sum(1 for Q1 in range(n) if (not C3v[th1]) and accs[Q1]), n)
                            kmax[3] = max(kmax[3], b4)
                            if b4 > k_term:
                                viol += 1
            if not st_prev:
                nodes += 1
                kmax[1] = max(kmax[1], Fraction(cnt2, n * q))
                if Fraction(cnt2, n * q) > k_sw:
                    viol += 1
        if acc_mass > sum(kmax):  # soundness corollary: Pr[accept] <= sum_r (worst per-round bad probability)
            viol += 1
        totals["nodes"] += nodes
        totals["viol"] += viol
        totals["leaves"] += leaves
        totals["law"] += law_viol
        report.append("%s: nodes %d viol %d, Pr[accept]=%.4f <= sum of observed per-round maxima %s = %.4f; "
                      "terminal-law violations %d" % (name, nodes, viol, float(acc_mass),
                                                      "+".join(str(k) for k in kmax), float(sum(kmax)), law_viol))

    # ----- strategies
    def greedy_fold0(O0, k0, run0, dF0, k1s):
        best, arg = -1, (0, 0)
        vals = [None if dF0[th] is None else F.dot(dF0[th][0], k1s[th]) for th in range(q)]
        for c0 in range(q):
            for c2 in range(q):
                c = sum(1 for th in range(q) if vals[th] is not None and vals[th] == M.h(c0, c2, run0, th))
                if c > best:
                    best, arg = c, (c0, c2)
        return arg

    def greedy_switch(Fw0, k1, run1, claim, d):
        if claim:  # follow the decoded message honestly (claim stays true)
            v = d[0]
        else:  # maximize Pr_{Q,zeta}[D_{1,0}] over all next-level messages (codeword O_1, zero tail)
            best, v = -1, None
            for vv, ev in C0.book:
                A = F.dot(vv, k1) ^ run1
                c = 0
                for Q in range(n):
                    r = ev[Q] ^ Fw0[Q]
                    c += q if (r == 0 and A == 0) else (1 if r != 0 else 0)
                if c > best:
                    best, v = c, vv
        flat = list(v) + [0]
        return enc_inter(C1, (tuple(flat[0:2]), tuple(flat[2:4])))

    def greedy_fold1(O1, dO1, dfold1, kc1, run2, claim):
        if claim:
            hs = [F.dot(fold_vecs(F, list(dO1), th)[0], fold_vecs(F, kc1, th)[0]) for th in range(3)]
            # interpolate h* from h*(0), h*(1), h*(2): c0 = h(0); c2 from h(1), h(2)
            c0 = hs[0]
            # h(1) = c0 + c1 + c2 = run2 (true claim); h(2) = c0 + 2 c1 + 4 c2, c1 = run2 + c2
            # -> h(2) = c0 + 2 run2 + c2 (2 + 4)  (char 2 arithmetic in GF(16): 2 = x, 4 = x^2)
            for c2 in range(q):
                if M.h(c0, c2, run2, 2) == hs[2] and M.h(c0, c2, run2, 1) == hs[1]:
                    return c0, c2
            raise AssertionError("honest stage-1 message not found")
        best, arg = -1, (0, 0)
        vals = [None if dfold1[th] is None else F.dot(dfold1[th][0], fold_vecs(F, kc1, th)[0]) for th in range(q)]
        for c0 in range(q):
            for c2 in range(q):
                c = sum(1 for th in range(q) if vals[th] is not None and vals[th] == M.h(c0, c2, run2, th))
                if c > best:
                    best, arg = c, (c0, c2)
        return arg

    def greedy_term(F1, k2, run3, claim, d, agr):
        if claim:
            return d[0]
        best, arg = -1, (0, 0)
        for vv, a in agr:
            if a > best and F.dot(vv, k2) == run3:
                best, arg = a, vv
        return arg

    rr = random.Random(77)

    def rnd_fold(*_a):
        return rr.randrange(q), rr.randrange(q)

    def rnd_switch(*_a):
        return [tuple(rr.randrange(q) for _ in range(2)) for _ in range(n)]

    def rnd_term(*_a):
        return tuple(rr.randrange(q) for _ in range(2))

    def far_switch(Fw0, k1, run1, claim, d):  # far line-structured O_1 (fold close for many theta)
        v = tuple(rr.randrange(q) for _ in range(3))
        flat = list(v) + [0]
        return line_far_word(rr, C1, (tuple(flat[0:2]), tuple(flat[2:4])), 2, C1.e + 1)

    greedy = {"fold0": greedy_fold0, "switch": greedy_switch, "fold1": greedy_fold1, "term": greedy_term}
    random_s = {"fold0": rnd_fold, "switch": rnd_switch, "fold1": rnd_fold, "term": rnd_term}
    farline = {"fold0": greedy_fold0, "switch": far_switch, "fold1": greedy_fold1, "term": greedy_term}

    # statements with D_{0,0} false: close O_0 with wrong run0, and far O_0 (line-structured)
    def stmt(kind):
        V = rand_msgs(rng, F, 3, 2)
        k0 = [tuple(rng.randrange(q) for _ in range(3)) for _ in range(2)]
        if kind == "close":
            O0 = corrupt(rng, F, enc_inter(C0, V), rng.sample(range(n), rng.randrange(0, C0.e + 1)))
            return O0, k0, ip(F, V, k0) ^ rng.randrange(1, q)
        O0 = line_far_word(rng, C0, V, 2, C0.e + 1)
        return O0, k0, ip(F, V, k0)

    for kind in ("close", "far"):
        O0, k0, run0 = stmt(kind)
        run_tree("greedy/%s-O0" % kind, O0, k0, run0, greedy)
    O0, k0, run0 = stmt("close")
    run_tree("random/close-O0", O0, k0, run0, random_s)
    O0, k0, run0 = stmt("far")
    run_tree("farline/far-O0", O0, k0, run0, farline)
    for r in report:
        info(r)
    record("X7 mini-chain: every state-false node meets its round bound; terminal law on every leaf; laws by construction",
           totals["viol"] == 0 and totals["law"] == 0,
           "%d nodes, %d leaves, bound violations %d, terminal-law violations %d"
           % (totals["nodes"], totals["leaves"], totals["viol"], totals["law"]))


# =========================================================================================== X8
def part_x8(rng):
    print("X8 gamma round (two codes, one aggregate) and the link D_{0,0} => C_gamma")
    F = GF16()
    NB = Novel(F, [1, 2, 4, 8])
    C0 = Code(F, NB, 3, 2, 8, Fraction(3, 8))  # W1/G1, m0 = 2
    C2 = Code(F, NB, 3, 2, 8, Fraction(3, 8))  # W2/G2, width 1
    n, q = 8, F.q
    viol = 0
    att = {"JJ": 0, "NJ": 0, "JN": 0, "NN": 0}
    seen = {"JJ": 0, "NJ": 0, "JN": 0, "NN": 0}
    worst_count = 0

    def comb_rows(Gr, Wr, g):
        return [tuple(a ^ F.mul(g, b) for a, b in zip(ga, wa)) for ga, wa in zip(Gr, Wr)]

    def pair(code, m, far):
        Gm, Wm = rand_msgs(rng, F, 2, m), rand_msgs(rng, F, 2, m)
        if far == "line":  # (G, W) not jointly close; G + gamma W close for e+1 gammas
            G = [list(r) for r in enc_inter(code, Gm)]
            W = [list(r) for r in enc_inter(code, Wm)]
            gs = rng.sample(range(q), code.e + 1)
            for x, g in zip(rng.sample(range(n), code.e + 1), gs):
                for c in range(m):
                    b = rng.randrange(1, q)
                    W[x][c] ^= b
                    G[x][c] ^= F.mul(g, b)  # G_err + g W_err = 0 at gamma = g
            return [tuple(r) for r in G], [tuple(r) for r in W], Gm, Wm
        if far == "rand":
            G = corrupt(rng, F, enc_inter(code, Gm), rng.sample(range(n), rng.randrange(code.e + 1, n + 1)))
            W = corrupt(rng, F, enc_inter(code, Wm), rng.sample(range(n), rng.randrange(0, n + 1)))
            return G, W, Gm, Wm
        # jointly close: common bad rows <= e on the concatenated (G | W)
        GW = corrupt(rng, F, enc_inter(code, Gm + Wm), rng.sample(range(n), rng.randrange(0, code.e + 1)))
        return [r[:m] for r in GW], [r[m:] for r in GW], Gm, Wm

    for i in range(160):
        kinds = [("J", "J"), ("N", "J"), ("J", "N"), ("N", "N")][i % 4]
        G1, W1, Gm1, Wm1 = pair(C0, 2, None if kinds[0] == "J" else ("line" if i % 8 < 4 else "rand"))
        G2, W2, Gm2, Wm2 = pair(C2, 1, None if kinds[1] == "J" else ("line" if i % 8 < 4 else "rand"))
        s1 = [tuple(rng.randrange(q) for _ in range(2)) for _ in range(2)]
        s2 = tuple(rng.randrange(q) for _ in range(2))
        D1, D2 = dec(C0, W1), dec(C2, W2)
        if D1 is not None and D2 is not None:
            mu = ip(F, D1, s1) ^ F.dot(D2[0], s2) ^ rng.randrange(1, q)  # make C_eta false
        else:  # C_eta already false (a decoding is none); adversarial slope: the aggregate holds along the line
            mu = ip(F, Wm1, s1) ^ F.dot(Wm2[0], s2)
        JC0 = dec(C0, [a + b for a, b in zip(G1, W1)]) is not None  # joint closeness = close as 2m-wide word
        JC2 = dec(C2, [a + b for a, b in zip(G2, W2)]) is not None
        key = ("J" if JC0 else "N") + ("J" if JC2 else "N")
        decs = []
        for g in range(q):
            v1 = dec(C0, comb_rows(G1, W1, g))
            v2 = dec(C2, comb_rows(G2, W2, g))
            decs.append((v1, v2))
        CA0 = 0 if JC0 else sum(1 for v1, _ in decs if v1 is not None)
        CA2 = 0 if JC2 else sum(1 for _, v2 in decs if v2 is not None)
        bound = max(CA0, CA2, 1 if (JC0 and JC2) else 0)
        if key == "NN":
            bound = min(CA0, CA2)
        best = 0
        for mup in range(q):  # adaptive mu' (sent with G1, G2)
            cnt = 0
            for g, (v1, v2) in enumerate(decs):
                if v1 is not None and v2 is not None and ip(F, v1, s1) ^ F.dot(v2[0], s2) == mup ^ F.mul(g, mu):
                    cnt += 1
            best = max(best, cnt)
        seen[key] += 1
        att[key] += (best == bound and bound > 0)
        worst_count = max(worst_count, best)
        if best > bound or best > 1 + n + n:
            viol += 1
    record("X8a gamma: max_{mu'} #{gamma : C_gamma | !C_eta} <= max(CA_0, CA_2, [JJ]) (min in case NN)", viol == 0,
           "prefix classes seen %s, bound attained %s, worst count %d/%d, SPEC (1+n0+n2) = %d; violations %d"
           % (seen, att, worst_count, q, 1 + n + n, viol))
    # link: D_{0,0} => C_gamma for every first post-gamma string (any u2)
    viol = tested = held = 0
    for i in range(400):
        G1, W1, Gm, Wm = pair(C0, 2, None)
        G2, W2, Gm2, Wm2 = pair(C2, 1, None if i % 3 else "rand")
        s1 = [tuple(rng.randrange(q) for _ in range(2)) for _ in range(2)]
        s2 = tuple(rng.randrange(q) for _ in range(2))
        g = rng.randrange(q)
        O0 = comb_rows(G1, W1, g)
        Y2 = comb_rows(G2, W2, g)
        v1 = dec(C0, O0)
        u2_true = dec(C2, Y2)
        u2 = u2_true[0] if (u2_true is not None and i % 4 != 3) else tuple(rng.randrange(q) for _ in range(2))
        mu = rng.randrange(q)
        mup = rng.randrange(q)
        if v1 is not None and i % 2 == 0:  # make D_{0,0} hold often
            mup = ip(F, v1, s1) ^ F.mul(g, mu) ^ F.dot(u2, s2)
        Ok2 = agree_rows([(a,) for a in C2.enc(u2)], Y2) >= C2.need
        D00 = Ok2 and v1 is not None and ip(F, v1, s1) == mup ^ F.mul(g, mu) ^ F.dot(u2, s2)
        Cg = v1 is not None and u2_true is not None and \
            ip(F, v1, s1) ^ F.dot(u2_true[0], s2) == mup ^ F.mul(g, mu)
        tested += 1
        held += D00
        if D00 and not Cg:
            viol += 1
    record("X8b link: D_{0,0} => C_gamma (so !C_gamma => !D_{0,0}) for every u2", viol == 0 and held > 20,
           "%d prefixes, D_{0,0} true on %d, violations %d" % (tested, held, viol))


def main():
    rng = random.Random(20261119)
    part_x1(rng)
    part_x2(rng)
    part_x3(rng)
    part_x4(rng)
    part_x5(rng)
    part_x6()
    part_x7(rng)
    part_x8(rng)
    bad = [nm for nm, ok in RESULTS if not ok]
    print("SUMMARY: %s (%d checks)" % ("ALL CHECKS PASSED" if not bad else "FAILED: " + ", ".join(bad), len(RESULTS)))
    print("NOTE: computational regression on toy fields only; NOT a proof of any statement in SOUNDNESS.md.")
    return 0 if not bad else 1


if __name__ == "__main__":
    sys.exit(main())
