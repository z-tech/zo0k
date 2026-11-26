"""G03_proximity: small-field brute-force REGRESSION for the proximity/consistency lemmas of
evidence/G03_proximity/PROXIMITY.md.  This is NOT a proof; it checks the stated inclusions and
counting identities on toy instances (exhaustive where noted, otherwise seeded random + adversarial).

Run (repo root):  python3 -I evidence/G03_proximity/scripts/prox_bruteforce.py
Stdlib only, deterministic (fixed seeds).  Own code (no import of G03's scripts).

Conventions mirrored from SPEC v2:
  * codes are RS[L, K] on an F2-affine domain L (the code SET equals the novel-basis code of SPEC section 3);
  * closeness is ROW-wise for interleaved words: exists T, |T| >= n - e, every column agrees on T (e = floor(delta n));
  * all challenges range over the FULL field / full index tuples, zero included;
  * queries are drawn with replacement.
Parts
  P1  interleaving (U-E4): for every interleaved pair U there is a row functional l with
      Bad(U) subset Bad(l.U) (ArkLib/Jo26 mechanism), hence #Bad(U) <= sup_base #Bad; exhaustive sups on GF(4)/GF(8)
  P2  fold round (U-E3): [~D_{j-1} & D_j] subset MCA_line(lo, lo+hi) (far prefix) or Root(h - h*) (close prefix),
      per-prefix count <= #MCA (far) and <= 2 (close); interleaved halves of width 2
  P3  switch round with zeta batching and reshape (U-E3): exact count
      #bad = [c0 = 0] |A|^t q^t + (n^t - |A|^t) q^(t-1), so Pr <= (A*/n)^t + (1 - (A*/n)^t)/q
  P4  gamma round, two codes, interleaved C0 (N6'): per-prefix count <= max(#MCA0, #MCA2, 1)
  P5  batching variants: independent zeta (1/q), powers zeta^q q>=1 (<= t/q), and the
      INVALID variant zeta^(q-1) sharing the constant slot with the kernel claim (counterexample)
"""
import itertools
import random
import sys
from collections import Counter

RESULTS = []


def record(name, ok, detail=""):
    RESULTS.append((name, ok))
    print(("  [PASS] " if ok else "  [FAIL] ") + name + ((" -- " + detail) if detail else ""))
    sys.stdout.flush()


# ---------------------------------------------------------------- GF(2^k)
class GF:
    def __init__(self, k, poly):
        self.k, self.q, self.poly = k, 1 << k, poly
        self.exp, self.log = [0] * (2 * self.q), [0] * self.q
        x = 1
        for i in range(self.q - 1):
            self.exp[i] = x
            self.log[x] = i
            x <<= 1
            if x & self.q:
                x ^= poly
        for i in range(self.q - 1, 2 * self.q):
            self.exp[i] = self.exp[i - (self.q - 1)]
        assert len(set(self.exp[: self.q - 1])) == self.q - 1, "poly not primitive"

    def mul(self, a, b):
        if a == 0 or b == 0:
            return 0
        return self.exp[self.log[a] + self.log[b]]

    def inv(self, a):
        assert a
        return self.exp[(self.q - 1) - self.log[a]]


class RS:
    """RS[L, K] over F, L = list of n distinct points; e = decoding radius in positions (2e < d)."""

    def __init__(self, F, L, K, e):
        self.F, self.L, self.K, self.n, self.e = F, list(L), K, len(L), e
        self.d = self.n - K + 1
        assert 2 * e <= self.d - 1, "relUDR: 2 e <= d - 1"
        self.pw = [[1] * self.n]
        for _ in range(1, K):
            self.pw.append([F.mul(a, b) for a, b in zip(self.pw[-1], self.L)])
        self._dec = {}

    def enc(self, msg):
        F = self.F
        out = [0] * self.n
        for c, row in zip(msg, self.pw):
            if c:
                for x in range(self.n):
                    out[x] ^= F.mul(c, row[x])
        return out

    def bas(self, x):
        return [self.pw[i][x] for i in range(self.K)]

    def interp(self, pos, vals):
        """message (monomial coefficients) of the unique deg<K poly through (L[pos[i]], vals[i]); len(pos)=K."""
        F, K = self.F, self.K
        # Gaussian elimination on the Vandermonde system
        A = [[self.pw[j][p] for j in range(K)] + [v] for p, v in zip(pos, vals)]
        for col in range(K):
            piv = next(r for r in range(col, K) if A[r][col])
            A[col], A[piv] = A[piv], A[col]
            iv = F.inv(A[col][col])
            A[col] = [F.mul(iv, a) for a in A[col]]
            for r in range(K):
                if r != col and A[r][col]:
                    f = A[r][col]
                    A[r] = [a ^ F.mul(f, b) for a, b in zip(A[r], A[col])]
        return [A[r][K] for r in range(K)]

    def in_code_on(self, y, T):
        T = sorted(T)
        if len(T) <= self.K:
            return True
        m = self.interp(T[: self.K], [y[x] for x in T[: self.K]])
        c = self.enc(m)
        return all(c[x] == y[x] for x in T)

    def decode(self, y):
        """unique (msg, agreement set) with |agree| >= n - e, or None."""
        key = tuple(y)
        if key in self._dec:
            return self._dec[key]
        res = None
        need = self.n - self.e
        for pos in itertools.combinations(range(self.n), self.K):
            m = self.interp(pos, [y[x] for x in pos])
            c = self.enc(m)
            A = frozenset(x for x in range(self.n) if c[x] == y[x])
            if len(A) >= need:
                res = (tuple(m), A)
                break
        self._dec[key] = res
        return res


def cols_of(W, m):
    return [[row[c] for row in W] for c in range(m)]


def inter_decode(code, W, m):
    """row-wise interleaved unique decoding of W (list of n rows of width m)."""
    decs = []
    for col in cols_of(W, m):
        d = code.decode(col)
        if d is None:
            return None
        decs.append(d)
    T = frozenset.intersection(*[A for _, A in decs])
    if len(T) < code.n - code.e:
        return None
    return [list(mm) for mm, _ in decs], T


def comb_rows(F, U0, U1, th):
    return [[a ^ F.mul(th, b) for a, b in zip(r0, r1)] for r0, r1 in zip(U0, U1)]


def is_mca_line(code, U0, U1, th, m):
    """ArkLib IsMCA for the affine line (1, th) on the m-interleaved code, radius e/n.
    Max witness set T* = common agreement set of the combination's unique close codewords."""
    F = code.F
    comb = comb_rows(F, U0, U1, th)
    dc = inter_decode(code, comb, m)
    if dc is None:
        return False
    _, T = dc
    for U in (U0, U1):
        for col in cols_of(U, m):
            if not code.in_code_on(col, T):
                return True
    return False


def jointly_close(code, U0, U1, m):
    """[U0 | U1] as a 2m-interleaved word is close."""
    return inter_decode(code, [r0 + r1 for r0, r1 in zip(U0, U1)], 2 * m) is not None


def mca_bad_set(code, U0, U1, m):
    return frozenset(th for th in range(code.F.q) if is_mca_line(code, U0, U1, th, m))


def dot(F, a, b):
    s = 0
    for x, y in zip(a, b):
        s ^= F.mul(x, y)
    return s


# ---------------------------------------------------------------- P1 interleaving
def all_words_mod_code(code):
    """coset representatives of F^n / C: words vanishing on the first K positions."""
    F, n, K = code.F, code.n, code.K
    for tail in itertools.product(range(F.q), repeat=n - K):
        yield [0] * K + list(tail)


def part_interleaving(rng):
    print("P1 interleaving (U-E4): sup over interleaved pairs = sup over base pairs (no column factor)")
    cases = [  # (field k, poly, domain, K, e, t, exhaustive_interleaved)
        (2, 0b111, [0, 1, 2, 3], 2, 1, 2, True),
        (2, 0b111, [0, 1, 2, 3], 1, 1, 2, False),
        (3, 0b1011, [4, 5, 6, 7], 2, 1, 2, False),
    ]
    for k, poly, L, K, e, t, exh in cases:
        F = GF(k, poly)
        code = RS(F, L, K, e)
        reps = list(all_words_mod_code(code))
        sup_base, hist = 0, Counter()
        base_bad = {}
        for u0 in reps:
            for u1 in reps:
                B = mca_bad_set(code, [[a] for a in u0], [[a] for a in u1], 1)
                base_bad[(tuple(u0), tuple(u1))] = B
                sup_base = max(sup_base, len(B))
                hist[len(B)] += 1
        # interleaved pairs (mod code per column): exhaustive or sampled
        if exh:
            it = itertools.product(itertools.product(reps, repeat=t), itertools.product(reps, repeat=t))
        else:
            it = ((tuple(rng.choice(reps) for _ in range(t)), tuple(rng.choice(reps) for _ in range(t)))
                  for _ in range(30000))
        sup_int, nint, viol_l, union_gap = 0, 0, 0, 0
        for c0s, c1s in it:
            U0 = [list(r) for r in zip(*c0s)]
            U1 = [list(r) for r in zip(*c1s)]
            B = mca_bad_set(code, U0, U1, t)
            nint += 1
            sup_int = max(sup_int, len(B))
            if B:
                # find a row functional l != 0 with B subset Bad(l.U)
                found = False
                for l in itertools.product(range(F.q), repeat=t):
                    if not any(l):
                        continue
                    v0 = [0] * code.n
                    v1 = [0] * code.n
                    for c in range(t):
                        if l[c]:
                            v0 = [a ^ F.mul(l[c], b) for a, b in zip(v0, c0s[c])]
                            v1 = [a ^ F.mul(l[c], b) for a, b in zip(v1, c1s[c])]
                    if B <= mca_bad_set(code, [[a] for a in v0], [[a] for a in v1], 1):
                        found = True
                        break
                viol_l += not found
                # union bound (Zook L3.15) is the sum over columns; record when it is strictly looser
                s = sum(len(mca_bad_set(code, [[a] for a in c0s[c]], [[a] for a in c1s[c]], 1)) for c in range(t))
                union_gap += s > len(B)
        record("P1 GF(%d) n=%d K=%d e=%d t=%d (%s, %d interleaved pairs): exists l with Bad(U) <= Bad(l.U); "
               "sup_int <= sup_base <= n" % (F.q, code.n, K, e, t, "exhaustive" if exh else "sampled", nint),
               viol_l == 0 and sup_int <= sup_base <= code.n,
               "sup_base=%d sup_int=%d n=%d (bound n/q=%d/%d); base histogram %s; pairs where the column-union "
               "bound is strictly looser: %d" % (sup_base, sup_int, code.n, code.n, F.q, dict(sorted(hist.items())),
                                                  union_gap))


# ---------------------------------------------------------------- P2 fold round (interleaved halves)
def part_fold(rng):
    print("P2 fold round (U-E3): GF(16), RS[8,2] (d=7, e=3), m'=4 columns -> halves of width 2")
    F = GF(4, 0b10011)
    code = RS(F, [8 ^ s for s in range(8)], 2, 3)
    n, K, mp, h = 8, 2, 4, 2
    viol = viol_fold = viol_cnt = 0
    worst_far = worst_close = 0
    cause = Counter()
    for trial in range(600):
        mode = trial % 4
        msgs = [[rng.randrange(F.q) for _ in range(K)] for _ in range(mp)]
        cols = [code.enc(m) for m in msgs]
        th0 = rng.randrange(1, F.q)
        if mode == 1:  # random sparse errors (often still close)
            for _ in range(rng.choice([1, 2, 3, 4, 5])):
                x = rng.randrange(n)
                c = rng.randrange(mp)
                cols[c][x] ^= rng.randrange(1, F.q)
        elif mode in (2, 3):  # far prefix whose fold at th0 cancels: e_hi = e_lo (1+th0)/th0
            f = F.mul(1 ^ th0, F.inv(th0))
            supp = rng.sample(range(n), rng.choice([4, 5, 6]))
            for i in range(h):
                for x in supp:
                    ev = rng.randrange(1, F.q)
                    cols[i][x] ^= ev
                    cols[i + h][x] ^= F.mul(f, ev)
            if mode == 3:  # second lucky seed on another support for column 0 only
                th1 = rng.randrange(1, F.q)
                f1 = F.mul(1 ^ th1, F.inv(th1))
                for x in rng.sample(range(n), 2):
                    ev = rng.randrange(1, F.q)
                    cols[0][x] ^= ev
                    cols[h][x] ^= F.mul(f1, ev)
        O = [[cols[c][x] for c in range(mp)] for x in range(n)]
        kern = [[rng.randrange(F.q) for _ in range(K)] for _ in range(mp)]
        run = rng.randrange(F.q)
        dO = inter_decode(code, O, mp)
        prev = dO is not None and sum_xor(F, (dot(F, dO[0][c], kern[c]) for c in range(mp))) == run
        if prev:
            continue  # only false prefixes constrain the round
        lo = [r[:h] for r in O]
        hi = [r[h:] for r in O]
        lohi = [[a ^ b for a, b in zip(r0, r1)] for r0, r1 in zip(lo, hi)]
        hstar = None
        if dO is not None:
            v = dO[0]
            hstar = poly_hstar(F, v, kern, h)
        # adversarial prover message (c0, c2): satisfy the claim at a lucky seed when possible
        c2 = rng.randrange(F.q)
        c0 = rng.randrange(F.q)
        tgt = th0 if mode in (2, 3) else rng.randrange(F.q)
        fold_t = [[a ^ F.mul(tgt, a ^ b) for a, b in zip(r[:h], r[h:])] for r in O]
        kf_t = [[a ^ F.mul(tgt, a ^ b) for a, b in zip(kern[i], kern[i + h])] for i in range(h)]
        df_t = inter_decode(code, fold_t, h)
        if df_t is not None:
            val = sum_xor(F, (dot(F, df_t[0][i], kf_t[i]) for i in range(h)))
            c0 = val ^ F.mul(run ^ c2, tgt) ^ F.mul(c2, F.mul(tgt, tgt))
        c1 = run ^ c2
        far = dO is None
        Bmca = mca_bad_set(code, lo, lohi, h) if far else frozenset()
        cnt = 0
        for th in range(F.q):
            fold = [[a ^ F.mul(th, a ^ b) for a, b in zip(r[:h], r[h:])] for r in O]
            kf = [[a ^ F.mul(th, a ^ b) for a, b in zip(kern[i], kern[i + h])] for i in range(h)]
            df = inter_decode(code, fold, h)
            h_th = c0 ^ F.mul(c1, th) ^ F.mul(c2, F.mul(th, th))
            nxt = df is not None and sum_xor(F, (dot(F, df[0][i], kf[i]) for i in range(h))) == h_th
            if dO is not None:
                vf = [[a ^ F.mul(th, a ^ b) for a, b in zip(dO[0][i], dO[0][i + h])] for i in range(h)]
                if df is None or df[0] != vf:
                    viol_fold += 1
            if not nxt:
                continue
            cnt += 1
            if far:
                ok = th in Bmca and jointly_close(code, lo, hi, h) is False
                cause["mca"] += ok
            else:
                hs = hstar[0] ^ F.mul(hstar[1], th) ^ F.mul(hstar[2], F.mul(th, th))
                ok = hs == h_th and (c0, c1, c2) != tuple(hstar)
                cause["root"] += ok
            viol += not ok
        if far:
            worst_far = max(worst_far, cnt)
            viol_cnt += cnt > len(Bmca) or len(Bmca) > n
        else:
            worst_close = max(worst_close, cnt)
            viol_cnt += cnt > 2
    record("P2 fold: [~D_{j-1} & D_j] in MCA_line(lo,lo+hi) on C^(x)2 (far) or Root(h-h*) (close); "
           "dec(fold O) = fold(dec O); count <= #MCA <= n (far), <= 2 (close)",
           viol == 0 and viol_fold == 0 and viol_cnt == 0 and cause["mca"] > 0 and cause["root"] > 0,
           "violations=%d fold-decoding violations=%d count violations=%d; explained MCA=%d root=%d; "
           "worst per-prefix count far=%d (bound n=%d) close=%d (bound 2); per-round error max(n,2)/q = %d/%d"
           % (viol, viol_fold, viol_cnt, cause["mca"], cause["root"], worst_far, n, worst_close, max(n, 2), F.q))


def sum_xor(F, it):
    s = 0
    for v in it:
        s ^= v
    return s


def poly_hstar(F, v, kern, h):
    """coefficients (a0,a1,a2) of h*(th) = sum_i <(1+th) v_i + th v_{i+h}, (1+th) k_i + th k_{i+h}>."""
    a0 = a1 = a2 = 0
    for i in range(h):
        lo_v, d_v = v[i], [a ^ b for a, b in zip(v[i], v[i + h])]
        lo_k, d_k = kern[i], [a ^ b for a, b in zip(kern[i], kern[i + h])]
        a0 ^= dot(F, lo_v, lo_k)
        a1 ^= dot(F, lo_v, d_k) ^ dot(F, d_v, lo_k)
        a2 ^= dot(F, d_v, d_k)
    return (a0, a1, a2)


# ---------------------------------------------------------------- P3 switch round
def part_switch(rng):
    print("P3 switch round (U-E3): GF(16); C_s = RS[8,4] (e_s=2); next oracle 2 columns of RS[8,2] (e=3); "
          "reshape K_s = 4 = 2 x 2; t = 2; exhaustive over (Q, zeta) in (Fin 8)^2 x F^2")
    F = GF(4, 0b10011)
    L = [8 ^ s for s in range(8)]
    Cs = RS(F, L, 4, 2)
    Cn = RS(F, L, 2, 3)
    n, t, q = 8, 2, F.q
    viol = exact_viol = 0
    tested = 0
    worst_ratio = 0.0
    attained = 0
    Astar = -(-(n * (n - Cs.e)) // n) - 1  # ceil((1-delta) n) - 1 with delta = e/n
    for trial in range(200):
        mode = trial % 4
        v = [rng.randrange(q) for _ in range(4)]
        Fw = Cs.enc(v)
        nerr = Cs.e + 1 if mode == 3 else rng.choice([0, 1, 2, 3, 4, 6, 8])
        for x in rng.sample(range(n), nerr):
            Fw[x] ^= rng.randrange(1, q)
        kp = [rng.randrange(q) for _ in range(4)]
        run = dot(F, v, kp) if mode == 3 else rng.randrange(q)
        dF = Cs.decode(Fw)
        if dF is not None and dot(F, dF[0], kp) == run:
            continue  # D_{s,mu} true
        if mode == 3:  # tightness: far F with |agree(Enc v, F)| = A* and a TRUE kernel claim for v (c0 = 0)
            w = list(v)
        elif mode == 0 and dF is not None:
            w = list(dF[0])  # consistent next word, false kernel claim
        else:
            w = [rng.randrange(q) for _ in range(4)]
            j = next((i for i in range(4) if kp[i]), None)
            if j is not None:  # make the kernel claim true for w (inconsistent with F)
                w[j] ^= F.mul(dot(F, w, kp) ^ run, F.inv(kp[j]))
        colsn = [Cn.enc(w[0:2]), Cn.enc(w[2:4])]
        On = [[colsn[0][x], colsn[1][x]] for x in range(n)]
        if rng.random() < 0.4:
            for x in rng.sample(range(n), rng.choice([1, 2, 3])):
                On[x][rng.randrange(2)] ^= rng.randrange(1, q)  # still decodable (<= 3 bad rows)
        dn = inter_decode(Cn, On, 2)
        tested += 1
        cnt = 0
        if dn is not None:
            wd = dn[0][0] + dn[0][1]  # column-major flatten = reshape^{-1}
            for Q in itertools.product(range(n), repeat=t):
                for zeta in itertools.product(range(q), repeat=t):
                    kh = list(kp)
                    rhs = run
                    for x, z in zip(Q, zeta):
                        kh = [a ^ F.mul(z, b) for a, b in zip(kh, Cs.bas(x))]
                        rhs ^= F.mul(z, Fw[x])
                    if dot(F, wd, kh) == rhs:
                        cnt += 1
            Ew = Cs.enc(wd)
            A = sum(Ew[x] == Fw[x] for x in range(n))
            c0 = dot(F, wd, kp) ^ run
            close_w = A >= n - Cs.e
            exact = (c0 == 0) * (A ** t) * (q ** t) + (n ** t - A ** t) * q ** (t - 1)
            exact_viol += cnt != exact
            if close_w and c0 == 0:
                viol += 1  # would contradict ~D_{s,mu}
        frac = cnt / (n ** t * q ** t)
        bound = (Astar / n) ** t + (1 - (Astar / n) ** t) / q
        worst_ratio = max(worst_ratio, frac / bound)
        attained += abs(frac - bound) < 1e-12
        viol += frac > bound + 1e-12
    record("P3 switch: exact count #bad = [c0=0]|A|^t q^t + (n^t-|A|^t) q^(t-1); Pr <= (A*/n)^t + (1-(A*/n)^t)/q "
           "<= (1-delta)^t + 1/q (A* = ceil((1-delta)n)-1 = %d)" % Astar,
           viol == 0 and exact_viol == 0 and tested > 60,
           "violations=%d exact-formula mismatches=%d over %d false prefixes x %d (Q,zeta); worst Pr/bound=%.4f; "
           "bound attained in %d prefixes" % (viol, exact_viol, tested, n ** t * q ** t, worst_ratio, attained))


# ---------------------------------------------------------------- P4 gamma round, two codes
def part_gamma(rng):
    print("P4 gamma round (N6' interleaved): GF(16); C0 = RS[8,2]^(x)2 (e=3), C2 = RS[8,2] (e=3)")
    F = GF(4, 0b10011)
    L = [8 ^ s for s in range(8)]
    C = RS(F, L, 2, 3)
    n, q = 8, F.q
    viol = 0
    worst = Counter()
    tested = 0
    sum_loose = 0
    for trial in range(400):
        mode = trial % 4
        g1 = [[rng.randrange(q) for _ in range(2)] for _ in range(2)]
        f1 = [[rng.randrange(q) for _ in range(2)] for _ in range(2)]
        g2 = [rng.randrange(q) for _ in range(2)]
        f2 = [rng.randrange(q) for _ in range(2)]
        G1c = [C.enc(m) for m in g1]
        W1c = [C.enc(m) for m in f1]
        G2, W2 = C.enc(g2), C.enc(f2)
        ga0 = rng.randrange(1, q)
        if mode in (1, 3):  # far pair 1 with lucky gamma: e_W = e_G / ga0 (G + ga0 W cancels)
            iv = F.inv(ga0)
            for x in rng.sample(range(n), rng.choice([4, 5])):
                for c in range(2):
                    ev = rng.randrange(1, q)
                    G1c[c][x] ^= ev
                    W1c[c][x] ^= F.mul(iv, ev)
        if mode in (2, 3):  # far pair 2 with lucky gamma
            ga2 = ga0 if mode == 3 else rng.randrange(1, q)
            iv = F.inv(ga2)
            for x in rng.sample(range(n), rng.choice([4, 5])):
                ev = rng.randrange(1, q)
                G2[x] ^= ev
                W2[x] ^= F.mul(iv, ev)
        if mode == 0:
            for x in rng.sample(range(n), rng.choice([0, 1, 2])):
                W1c[0][x] ^= rng.randrange(1, q)
        G1 = [[G1c[0][x], G1c[1][x]] for x in range(n)]
        W1 = [[W1c[0][x], W1c[1][x]] for x in range(n)]
        s1 = [[rng.randrange(q) for _ in range(2)] for _ in range(2)]
        s2 = [rng.randrange(q) for _ in range(2)]
        mu = rng.randrange(q)
        D1 = inter_decode(C, W1, 2)
        D2 = C.decode(W2)
        if D1 is not None and D2 is not None and \
                (dot(F, D1[0][0], s1[0]) ^ dot(F, D1[0][1], s1[1]) ^ dot(F, D2[0], s2)) == mu:
            continue  # C_eta true
        # adversarial mu': make the claim hold at ga0 if possible
        mup = rng.randrange(q)
        O = comb_rows(F, G1, W1, ga0)
        Y = [a ^ F.mul(ga0, b) for a, b in zip(G2, W2)]
        dO, dY = inter_decode(C, O, 2), C.decode(Y)
        if dO is not None and dY is not None:
            mup = dot(F, dO[0][0], s1[0]) ^ dot(F, dO[0][1], s1[1]) ^ dot(F, dY[0], s2) ^ F.mul(ga0, mu)
        tested += 1
        cnt = 0
        for ga in range(q):
            O = comb_rows(F, G1, W1, ga)
            Y = [a ^ F.mul(ga, b) for a, b in zip(G2, W2)]
            dO, dY = inter_decode(C, O, 2), C.decode(Y)
            if dO is None or dY is None:
                continue
            if (dot(F, dO[0][0], s1[0]) ^ dot(F, dO[0][1], s1[1]) ^ dot(F, dY[0], s2)) == (mup ^ F.mul(ga, mu)):
                cnt += 1
        far1 = not jointly_close(C, G1, W1, 2)
        far2 = not jointly_close(C, [[a] for a in G2], [[a] for a in W2], 1)
        m0 = len(mca_bad_set(C, G1, W1, 2))
        m2 = len(mca_bad_set(C, [[a] for a in G2], [[a] for a in W2], 1))
        case = ("far" if far1 else "close") + "/" + ("far" if far2 else "close")
        cap = {"far/far": min(m0, m2), "far/close": m0, "close/far": m2, "close/close": 1}[case]
        viol += cnt > cap or cnt > max(m0, m2, 1)
        worst[case] = max(worst[case], cnt)
        sum_loose += (m0 + m2 + 1) > max(m0, m2, 1)
    record("P4 gamma: per-prefix #{gamma: ~C_eta & C_gamma} <= case cap (far/far: min, far/close: #MCA0, "
           "close/far: #MCA2, close/close: 1) <= max(#MCA0, #MCA2, 1)",
           viol == 0 and tested > 100 and worst["close/close"] >= 1 and worst["far/close"] >= 1,
           "violations=%d over %d prefixes; worst counts by case %s; prefixes where SPEC's sum (1+#MCA0+#MCA2) "
           "exceeds the max: %d" % (viol, tested, dict(worst), sum_loose))


# ---------------------------------------------------------------- P5 batching variants
def part_batching(rng):
    print("P5 batching variants for the switch claim  c0 + sum_q z_q r_q = 0  (GF(16), exhaustive)")
    F = GF(4, 0b10011)
    q = F.q
    worst_ind = worst_pow1 = 0
    bad_shared = 0
    t = 2  # independent coefficients, exhaustive over (c0, r, zeta)
    for c0 in range(q):
        for r in itertools.product(range(q), repeat=t):
            if not any(r) and c0 == 0:
                continue  # zero form: excluded by ~D (c0 != 0) or by a failed spot check (r != 0)
            ind = sum(1 for z in itertools.product(range(q), repeat=t)
                      if c0 ^ sum_xor(F, (F.mul(a, b) for a, b in zip(z, r))) == 0)
            worst_ind = max(worst_ind, ind / q ** t)
    t = 3  # one seed zeta, powers
    for c0 in range(q):
        for r in itertools.product(range(q), repeat=t):
            if not any(r) and c0 == 0:
                continue
            pw = sum(1 for z in range(q)
                     if c0 ^ sum_xor(F, (F.mul(pow_(F, z, i + 1), r[i]) for i in range(t))) == 0)
            sh = sum(1 for z in range(q)
                     if c0 ^ sum_xor(F, (F.mul(pow_(F, z, i), r[i]) for i in range(t))) == 0)
            worst_pow1 = max(worst_pow1, pw / q)
            bad_shared = max(bad_shared, sh / q)
    record("P5 independent zeta in F^2: Pr <= 1/q; powers zeta^q (q=1..3): Pr <= t/q",
           worst_ind <= 1 / q + 1e-12 and worst_pow1 <= 3 / q + 1e-12,
           "worst independent=%.4f (1/q=%.4f); worst powers=%.4f (t/q=%.4f)" % (worst_ind, 1 / q, worst_pow1, 3 / q))
    record("P5 control: powers zeta^(q-1) that share the constant slot with the kernel claim are UNSOUND",
           bad_shared == 1.0,
           "worst Pr over nonzero forms = %.4f (e.g. c0 = r_1 != 0, r_2 = r_3 = 0 holds for every zeta)" % bad_shared)


def pow_(F, z, e):
    r = 1
    for _ in range(e):
        r = F.mul(r, z)
    return r


def main():
    rng = random.Random(20261119)
    part_interleaving(rng)
    part_fold(rng)
    part_switch(rng)
    part_gamma(rng)
    part_batching(rng)
    ok = all(o for _, o in RESULTS)
    print("SUMMARY: %d/%d checks passed%s" % (sum(o for _, o in RESULTS), len(RESULTS),
                                             "" if ok else "  ** FAILURES **"))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
