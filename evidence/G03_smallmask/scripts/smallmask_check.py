#!/usr/bin/env python3
"""Regression checks for the small-mask back end (evidence/G03_smallmask/DESIGN.md).

Toy field GF(2^8).  REGRESSION EVIDENCE ONLY, NOT A PROOF.

The back end opens a hidden linear claim  <f1,sigma1> + <f2,sigma2> = mu  on two committed
words (W1: interleaved, pads per column; W2: small aux word holding the fold masks).
For fixed challenges and fixed messages every cell the verifier reads is an affine function
of the prover's coins, so the law of the view is decided by exact linear algebra:

  view = a(message) + B * coins,   coins uniform.

Checks
  K  completeness: honest proofs satisfy every verifier check (as identities of affine forms)
  M  fold mask: sum over the cube is 0 for all coins; the map coins -> (c0,c2) observations
     is a challenge-independent bijection
  Z  exact law: for two messages with the same public data, a(m) - a(m') lies in col(B)
  S  simulator: the core cells Y have full rank (so Y is uniform) and every other read cell
     equals the public function Psi(Y) as an identity of affine forms
  N  negative controls: each removed protection makes Z fail

Codes are Reed-Solomon in the monomial basis on distinct nonzero points (pads are low
coefficients).  The design note explains why the argument does not depend on the basis.
"""
import random
import sys

# ----------------------------------------------------------------------------- GF(2^8)
EXP, LOG = [0] * 512, [0] * 256      # generator 3 (2 is not primitive modulo 0x11B)
_x = 1
for _i in range(255):
    EXP[_i] = _x
    LOG[_x] = _i
    _y = _x << 1
    if _y & 0x100:
        _y ^= 0x11B
    _x = _y ^ _x            # multiply by 3
for _i in range(255, 512):
    EXP[_i] = EXP[_i - 255]


def mul(a, b):
    if a == 0 or b == 0:
        return 0
    return EXP[LOG[a] + LOG[b]]


def inv(a):
    return EXP[255 - LOG[a]]


def fpow(a, e):
    r = 1
    for _ in range(e):
        r = mul(r, a)
    return r


# ----------------------------------------------------------------------------- affine forms
class Ctx:
    """Coin registry.  A form is a list of length ncoins+1; the last entry is the constant."""

    def __init__(self):
        self.names = []

    def coin(self, name):
        self.names.append(name)
        return len(self.names) - 1

    def finish(self):
        self.n = len(self.names)

    def var(self, idx):
        f = [0] * (self.n + 1)
        f[idx] = 1
        return f

    def const(self, c):
        f = [0] * (self.n + 1)
        f[-1] = c
        return f


def fadd(a, b):
    return [x ^ y for x, y in zip(a, b)]


def fscale(c, a):
    return [mul(c, x) for x in a]


def fsum(forms, n):
    out = [0] * (n + 1)
    for f in forms:
        out = fadd(out, f)
    return out


def fdot(forms, scalars, n):
    out = [0] * (n + 1)
    for f, s in zip(forms, scalars):
        if s:
            out = fadd(out, fscale(s, f))
    return out


def rank(rows):
    rows = [r[:] for r in rows]
    rk, ncol = 0, (len(rows[0]) if rows else 0)
    for c in range(ncol):
        piv = next((i for i in range(rk, len(rows)) if rows[i][c]), None)
        if piv is None:
            continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        iv = inv(rows[rk][c])
        rows[rk] = [mul(iv, v) for v in rows[rk]]
        for i in range(len(rows)):
            if i != rk and rows[i][c]:
                f = rows[i][c]
                rows[i] = [v ^ mul(f, w) for v, w in zip(rows[i], rows[rk])]
        rk += 1
    return rk


def in_colspace(B_rows, delta):
    """Is the vector delta (one entry per view cell) in the column space of B (cells x coins)?"""
    aug = [r + [d] for r, d in zip(B_rows, delta)]
    return rank(B_rows) == rank(aug)


# ----------------------------------------------------------------------------- codes
def bas(x, K):
    return [fpow(x, i) for i in range(K)]


def enc_at(coefs, x, n):
    return fdot(coefs, bas(x, len(coefs)), n)


def fold_cols(cols, th, n):
    h = len(cols) // 2
    return [[fadd(a, fscale(th, fadd(a, b))) for a, b in zip(cols[i], cols[i + h])] for i in range(h)]


def fold_scal(cols, th):
    h = len(cols) // 2
    return [[a ^ mul(th, a ^ b) for a, b in zip(cols[i], cols[i + h])] for i in range(h)]


# ----------------------------------------------------------------------------- fold mask
def mask_coins(ctx, tag, mu):
    c = {"m1": ctx.coin(f"{tag}.m1"), "tail": ctx.coin(f"{tag}.tail")}
    for j in range(2, mu + 1):
        c[f"m{j}1"] = ctx.coin(f"{tag}.m{j}1")
        c[f"m{j}2"] = ctx.coin(f"{tag}.m{j}2")
    return c


def mask_eval_coeffs(mc, theta):
    """Public coefficients of M(theta) on the mask coins: {coin index: coefficient}."""
    mu = len(theta)
    suf = [1] * (mu + 2)
    for j in range(mu, 0, -1):
        suf[j] = mul(suf[j + 1], theta[j - 1])        # suf[j] = prod_{l >= j} theta_l
    out = {mc["tail"]: 1}
    t1 = theta[0]
    out[mc["m1"]] = mul(mul(t1, t1) ^ t1, suf[2])
    for j in range(2, mu + 1):
        tj = theta[j - 1]
        out[mc[f"m{j}1"]] = mul(tj, suf[j + 1])
        out[mc[f"m{j}2"]] = mul(mul(tj, tj), suf[j + 1])
    return out


def mask_value(vals, theta_or_bits):
    """M at a point, for concrete coin values vals (dict name -> value)."""
    mu = len(theta_or_bits)
    X = theta_or_bits
    tot = vals["tail"]
    for j in range(1, mu + 1):
        y = X[j - 1]
        if j == 1:
            s = mul(vals["m1"], mul(y, y) ^ y)
        else:
            s = mul(vals[f"m{j}1"], y) ^ mul(vals[f"m{j}2"], mul(y, y))
        for l in range(j + 1, mu + 1):
            s = mul(s, X[l - 1])
        tot ^= s
    return tot


# ----------------------------------------------------------------------------- protocol
class Params:
    def __init__(self, levels, kap2, t2, n2, naux=3, pads=True, masks=True, blind=True, extra_row=None):
        # levels: list of dicts mu (fold bits, m = 2^mu), kap (pads per column), t (queries), n
        self.levels, self.kap2, self.t2, self.n2, self.naux = levels, kap2, t2, n2, naux
        self.pads, self.masks, self.blind, self.extra_row = pads, masks, blind, extra_row


def domain(n, offset):
    return [EXP[(offset + i) % 255] for i in range(n)]      # distinct nonzero points


def run_protocol(P, L0, msg, aux, sig1, sig2aux, ch):
    """Returns (ctx, view cells, core cells Y, non-core cells with their Psi forms, checks)."""
    ctx = Ctx()
    S = len(P.levels)
    lv0 = P.levels[0]
    m0 = 1 << lv0["mu"]
    # ---- coins, in the triangular order of the design note
    pad = [[[ctx.coin(f"p{0}.{c}.{j}") for j in range(lv0["kap"])] for c in range(m0)]]
    Mc = [mask_coins(ctx, "M0", lv0["mu"])]
    for s in range(1, S):
        ms = 1 << P.levels[s]["mu"]
        pad.append([[ctx.coin(f"p{s}.{c}.{j}") for j in range(P.levels[s]["kap"])] for c in range(ms)])
        Mc.append(mask_coins(ctx, f"M{s}", P.levels[s]["mu"]))
    p2 = [ctx.coin(f"p2.{j}") for j in range(P.kap2)]
    n = None
    # shapes
    K = [lv0["kap"] + L0]
    for s in range(1, S):
        ms = 1 << P.levels[s]["mu"]
        K.append(P.levels[s]["kap"] + -(-K[s - 1] // ms))
    KT = K[S - 1]                                            # terminal length
    ga = [ctx.coin(f"ga.{i}") for i in range(KT)]
    f2len = P.kap2 + P.naux + sum(len(mc) for mc in Mc)
    g2 = [ctx.coin(f"g2.{i}") for i in range(f2len)]
    ctx.finish()
    n = ctx.n
    Z = ctx.const(0)

    def V(i, on=True):
        return ctx.var(i) if on else ctx.const(0)

    # ---- committed messages
    F = [[V(i, P.pads) for i in pad[0][c]] + [ctx.const(v) for v in msg[c]] for c in range(m0)]
    f2 = [V(i) for i in p2] + [ctx.const(a) for a in aux]
    mpos = []                                                # position of each mask coin in f2
    for mc in Mc:
        d = {}
        for name, idx in mc.items():
            d[idx] = len(f2)
            f2.append(V(idx, P.masks))
        mpos.append(d)
    sig2 = [0] * P.kap2 + list(sig2aux) + [0] * (f2len - P.kap2 - P.naux)
    kern = [[0] * lv0["kap"] + list(sig1[c]) for c in range(m0)]
    mu_pub = 0
    for c in range(m0):
        for v, k in zip(msg[c], sig1[c]):
            mu_pub ^= mul(v, k)
    for a, k in zip(aux, sig2aux):
        mu_pub ^= mul(a, k)
    run = ctx.const(mu_pub)

    doms = [domain(P.levels[s]["n"], 1 + 40 * s) for s in range(S)]
    dom2 = domain(P.n2, 200)
    view, core, checks = [], [], []
    oracle_cols = F
    rows_read = {}
    for s in range(S):
        lv = P.levels[s]
        mu, ms = lv["mu"], 1 << lv["mu"]
        theta = ch["theta"][s]
        cols, k = oracle_cols, kern
        cform = fdot(f2, sig2, n)                            # hidden constant <f2, sigma2>
        # ---- masked fold sumcheck
        for j in range(1, mu + 1):
            h = len(cols) // 2
            f0 = fsum([fdot(cols[i], k[i], n) for i in range(h)], n)
            f2c = fsum([fdot([fadd(a, b) for a, b in zip(cols[i], cols[i + h])],
                             [a ^ b for a, b in zip(k[i], k[i + h])], n) for i in range(h)], n)
            mc = Mc[s]
            if j < mu:
                m0c = fadd(V(mc[f"m{j+1}1"], P.masks), V(mc[f"m{j+1}2"], P.masks))
            else:
                m0c = V(mc["tail"], P.masks)
            m2c = V(mc["m1"], P.masks) if j == 1 else V(mc[f"m{j}2"], P.masks)
            c0, c2 = fadd(f0, m0c), fadd(f2c, m2c)
            view += [c0, c2]
            core += [c0, c2]
            th = theta[j - 1]
            c1 = fadd(run, c2)
            run = fadd(c0, fadd(fscale(th, c1), fscale(mul(th, th), c2)))
            cols, k = fold_cols(cols, th, n), fold_scal(k, th)
        v, kp = cols[0], k[0]
        # sigma2 update: (prod theta) * sigma2 + mask evaluation coefficients
        pt = 1
        for th in theta:
            pt = mul(pt, th)
        sig2 = [mul(pt, x) for x in sig2]
        for idx, coef in mask_eval_coeffs(Mc[s], theta).items():
            sig2[mpos[s][idx]] ^= coef
        # completeness identity of the fold stage
        checks.append(("fold claim", fadd(run, fadd(fdot(v, kp, n), fdot(f2, sig2, n)))))
        # ---- rows of this oracle (read at the switch / terminal query set)
        Q = ch["Q"][s]
        qs = sorted(set(Q))
        row = {}
        for q in qs:
            x = doms[s][q]
            cells = [enc_at(oracle_cols[c], x, n) for c in range(ms)]
            row[q] = cells
            view += cells
            core += cells
        if P.extra_row is not None and P.extra_row[0] == s:
            xq = P.extra_row[1]
            view += [enc_at(oracle_cols[c], doms[s][xq], n) for c in range(ms)]
        rows_read[s] = row

        def foldrow(cells):
            r = [[c] for c in cells]
            for th in theta:
                r = fold_cols(r, th, n)
            return r[0][0]

        if s < S - 1:
            # ---- switch: commit the folded vector with fresh pads, batch the consistency claims
            nxt = P.levels[s + 1]
            mn = 1 << nxt["mu"]
            chunk = -(-len(v) // mn)
            vpad = v + [Z] * (mn * chunk - len(v))
            oracle_cols = [[V(i, P.pads) for i in pad[s + 1][c]] + vpad[c * chunk:(c + 1) * chunk]
                           for c in range(mn)]
            khat = kp[:]
            for q, z in zip(Q, ch["zeta"][s]):
                b = bas(doms[s][q], len(v))
                khat = [a ^ mul(z, bb) for a, bb in zip(khat, b)]
                run = fadd(run, fscale(z, foldrow(row[q])))
            kpad = khat + [0] * (mn * chunk - len(v))
            kern = [[0] * nxt["kap"] + kpad[c * chunk:(c + 1) * chunk] for c in range(mn)]
        else:
            # ---- blinded terminal on (v, f2)
            gam = ch["gamma"]
            gaf = [V(i, P.blind) for i in ga]
            g2f = [V(i) for i in g2]
            mup = fadd(fdot(gaf, kp, n), fdot(g2f, sig2, n))
            ua = [fadd(g, fscale(gam, x)) for g, x in zip(gaf, v)]
            u2 = [fadd(g, fscale(gam, x)) for g, x in zip(g2f, f2)]
            view += ua + u2
            core += ua + u2
            S2 = sorted(set(ch["S2"]))
            w2c = [enc_at(f2, dom2[x], n) for x in S2]
            view += w2c
            core += w2c
            # non-core cells and their Psi forms
            psi = []
            psi.append((mup, fadd(fadd(fdot(ua, kp, n), fdot(u2, sig2, n)), fscale(gam, run))))
            for q in qs:
                x = doms[s][q]
                Ga = enc_at(gaf, x, n)
                psi.append((Ga, fadd(enc_at(ua, x, n), fscale(gam, foldrow(row[q])))))
            for x, wc in zip(S2, w2c):
                G2 = enc_at(g2f, dom2[x], n)
                psi.append((G2, fadd(enc_at(u2, dom2[x], n), fscale(gam, wc))))
            view += [a for a, _ in psi]
            for a, b in psi:
                checks.append(("psi", fadd(a, b)))
    return ctx, view, core, checks


def is_zero(f):
    return not any(f)


# ----------------------------------------------------------------------------- experiments
def rand_instance(rng, P, L0):
    m0 = 1 << P.levels[0]["mu"]
    sig1 = [[rng.randrange(256) for _ in range(L0)] for _ in range(m0)]
    sig2aux = [rng.randrange(1, 256) for _ in range(P.naux)]
    msg = [[rng.randrange(256) for _ in range(L0)] for _ in range(m0)]
    aux = [rng.randrange(256) for _ in range(P.naux)]
    return msg, aux, sig1, sig2aux


def same_claim_message(rng, P, L0, msg, aux, sig1, sig2aux):
    """A different (message, aux) with the same value of <f1,sigma1> + <f2,sigma2>."""
    m0 = len(msg)
    msg2 = [[rng.randrange(256) for _ in range(L0)] for _ in range(m0)]
    aux2 = [rng.randrange(256) for _ in range(P.naux)]

    def val(m, a):
        t = 0
        for c in range(m0):
            for v, k in zip(m[c], sig1[c]):
                t ^= mul(v, k)
        for v, k in zip(a, sig2aux):
            t ^= mul(v, k)
        return t
    d = val(msg, aux) ^ val(msg2, aux2)
    aux2[0] ^= mul(d, inv(sig2aux[0]))
    assert val(msg, aux) == val(msg2, aux2)
    return msg2, aux2


def challenges(rng, P, pattern):
    S = len(P.levels)
    z = (pattern == "zero")
    ch = {"theta": [], "Q": [], "zeta": []}
    for s in range(S):
        lv = P.levels[s]
        ch["theta"].append([0 if z else rng.randrange(256) for _ in range(lv["mu"])])
        if pattern == "repeat":
            q = rng.randrange(lv["n"])
            ch["Q"].append([q] * lv["t"])
        else:
            ch["Q"].append([rng.randrange(lv["n"]) for _ in range(lv["t"])])
        ch["zeta"].append([0 if z else rng.randrange(256) for _ in range(lv["t"])])
    ch["gamma"] = 0 if z else rng.randrange(1, 256)
    ch["S2"] = [rng.randrange(P.n2) for _ in range(P.t2)]
    if pattern == "one":
        ch["theta"] = [[1] * len(t) for t in ch["theta"]]
    return ch


def law_equal(P, L0, inst, inst2, ch):
    msg, aux, sig1, sig2aux = inst
    _, v1, _, _ = run_protocol(P, L0, msg, aux, sig1, sig2aux, ch)
    _, v2, _, _ = run_protocol(P, L0, inst2[0], inst2[1], sig1, sig2aux, ch)
    B1 = [r[:-1] for r in v1]
    B2 = [r[:-1] for r in v2]
    if B1 != B2:
        return False
    delta = [a[-1] ^ b[-1] for a, b in zip(v1, v2)]
    return in_colspace(B1, delta)


SCHEDULES = {
    "S=2, m0=2, m1=2": (4, dict(levels=[dict(mu=1, kap=2, t=2, n=16), dict(mu=1, kap=2, t=2, n=16)],
                               kap2=2, t2=2, n2=24)),
    "S=2, m0=4, m1=2": (3, dict(levels=[dict(mu=2, kap=2, t=2, n=16), dict(mu=1, kap=3, t=3, n=16)],
                               kap2=2, t2=2, n2=24)),
    "S=3, m0=4, m1=2, m2=2": (3, dict(levels=[dict(mu=2, kap=2, t=2, n=16), dict(mu=1, kap=2, t=2, n=16),
                                               dict(mu=1, kap=2, t=2, n=12)], kap2=3, t2=3, n2=24)),
    "S=2, m0=8, m1=4": (2, dict(levels=[dict(mu=3, kap=2, t=2, n=12), dict(mu=2, kap=2, t=2, n=12)],
                               kap2=2, t2=2, n2=32)),
}


def main():
    rng = random.Random(20261119)
    ok_all = True

    def report(tag, ok, text):
        nonlocal ok_all
        ok_all &= ok
        print(f"  [{'PASS' if ok else 'FAIL'}] {tag} {text}")

    # ---- M: mask algebra
    good = True
    for mu in range(1, 5):
        for _ in range(40):
            names = ["m1", "tail"] + [f"m{j}{e}" for j in range(2, mu + 1) for e in (1, 2)]
            vals = {nm: rng.randrange(256) for nm in names}
            tot = 0
            for b in range(1 << mu):
                tot ^= mask_value(vals, [(b >> i) & 1 for i in range(mu)])
            good &= (tot == 0)
    report("M1", good, "fold mask sums to 0 over the cube for all coins, mu = 1..4 (160 samples)")

    # ---- K, Z, S on all schedules and patterns
    nk = nz = ns = 0
    kok = zok = sok = True
    for name, (L0, kw) in SCHEDULES.items():
        P = Params(**kw)
        for pattern in ("random", "random", "zero", "repeat", "one"):
            inst = rand_instance(rng, P, L0)
            inst2 = same_claim_message(rng, P, L0, *inst)
            ch = challenges(rng, P, pattern)
            ctx, view, core, checks = run_protocol(P, L0, *inst, ch)
            kok &= all(is_zero(f) for _, f in checks)
            nk += len(checks)
            zok &= law_equal(P, L0, inst, inst2, ch)
            nz += 1
            Bcore = [r[:-1] for r in core]
            sok &= (rank(Bcore) == len(core))
            ns += 1
    report("K1", kok, f"completeness and Psi identities hold as affine forms ({nk} identities)")
    report("Z1", zok, f"exact law: view(m) = view(m') for equal public data ({nz} schedule x pattern cases)")
    report("S1", sok, f"core cells Y have full rank, so Y is uniform and view = Psi(Y) ({ns} cases)")

    # ---- M2: observation map coins -> (c0,c2) is the same for every challenge (challenge-free)
    name, (L0, kw) = list(SCHEDULES.items())[3]
    P = Params(**kw)
    inst = rand_instance(rng, P, L0)
    sigs = set()
    for _ in range(6):
        ch = challenges(rng, P, "random")
        ctx, view, core, _ = run_protocol(P, L0, *inst, ch)
        mu = P.levels[0]["mu"]
        mcols = [i for i, nm in enumerate(ctx.names) if nm.startswith("M0.")]
        obs = core[:2 * mu]
        sub = tuple(tuple(r[i] for i in mcols) for r in obs)
        sigs.add(sub)
        okb = rank([list(r) for r in sub]) == 2 * mu
    report("M2", len(sigs) == 1 and okb,
           "level-0 mask block: coins -> (c0,c2) matrix is challenge-independent and invertible (mu = 3)")

    # ---- N: negative controls (each must break the exact law)
    def broken(tag, text, **over):
        cnt = 0
        trials = 12
        for _ in range(trials):
            name, (L0, kw) = list(SCHEDULES.items())[1]
            kw2 = dict(kw)
            lv = [dict(d) for d in kw2["levels"]]
            extra = {}
            for k_, v_ in over.items():
                if k_ == "kap1":
                    lv[1]["kap"] = v_
                elif k_ == "kap0":
                    lv[0]["kap"] = v_
                else:
                    extra[k_] = v_
            kw2["levels"] = lv
            P = Params(**kw2, **extra)
            inst = rand_instance(rng, P, L0)
            inst2 = same_claim_message(rng, P, L0, *inst)
            ch = challenges(rng, P, "random")
            # force distinct query positions so the pad budget is really exceeded
            for s in range(len(lv)):
                ch["Q"][s] = rng.sample(range(lv[s]["n"]), lv[s]["t"])
            if not law_equal(P, L0, inst, inst2, ch):
                cnt += 1
        report(tag, cnt > 0, f"{text}: laws differ in {cnt}/{trials} trials")

    broken("N1", "no fold masks", masks=False)
    broken("N2", "terminal vector sent without a blinder", blind=False)
    broken("N3", "level-1 pads below the read count (kappa_1 = t_1 - 1)", kap1=2)
    broken("N4", "level-0 pads below the read count (kappa_0 = t_0 - 1)", kap0=1)
    broken("N5", "one extra level-1 row read beyond the budget", extra_row=(1, 0))
    broken("N6", "one extra level-0 row read beyond the budget", extra_row=(0, 0))

    print("SUMMARY: " + ("ALL CHECKS PASSED" if ok_all else "SOME CHECKS FAILED"))
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
