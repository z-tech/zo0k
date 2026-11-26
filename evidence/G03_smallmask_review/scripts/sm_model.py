"""Independent executable model of the small-mask construction B^sm[Sigma] (G03_smallmask/DESIGN.md sect. 1-3)
INCLUDING the unchanged SPEC v2 front end (sect. 4), and of its simulator S^sm.

Written for the review from the DESIGN/SPEC text only.  Nothing is imported from evidence/G03_smallmask/.
All honest round polynomials are computed by BRUTE-FORCE hypercube sums and interpolation, not from the
closed forms SM2/SM3, so the model also tests those lemmas.

Exactness.  For a fixed challenge sequence rho, every read cell is an affine function of the prover coins
(front masks, pads p_s, fold masks M_s, p2, g_a, g2) and of the block (rho1, rho2, PI := rho1*rho2), i.e.
   view = A c + b0 + rho1 b1 + rho2 b2 + rho1 rho2 b3.
Its law is the uniform mixture over (rho1,rho2) in F^2 of the uniform laws on the cosets b(rho1,rho2) + Im A.
The simulator's view has the same shape in (T,U):  A_s y + d0 + T d1 + U d2 + T U d3.
Two such laws are equal iff Im A = Im A_s and the coset MULTISETS agree (cosets are disjoint).  This is decided
exactly (law_of / laws_equal).  REGRESSION EVIDENCE ON TOY FIELDS, NOT A PROOF.
"""
from collections import Counter
from smr_lib import GF, NovelBasis, NovelCode, Reg, Span, rank, independent_betas, clog2


# ============================================================================================ small helpers
def bits_of(r, k):
    return [(r >> i) & 1 for i in range(k)]


def eq_eval(F, u, X):
    """eq(u, X) = prod_i (u_i X_i + (1+u_i)(1+X_i))."""
    r = 1
    for ui, xi in zip(u, X):
        r = F.mul(r, F.mul(ui, xi) ^ F.mul(1 ^ ui, 1 ^ xi))
    return r


def vandermonde_inverse(F, pts):
    n = len(pts)
    M = [[F.pw(p, k) for k in range(n)] + [1 if i == j else 0 for j in range(n)] for i, p in enumerate(pts)]
    for c in range(n):
        piv = next(i for i in range(c, n) if M[i][c])
        M[c], M[piv] = M[piv], M[c]
        iv = F.inv(M[c][c])
        M[c] = [F.mul(iv, v) for v in M[c]]
        for i in range(n):
            if i != c and M[i][c]:
                f = M[i][c]
                M[i] = [v ^ F.mul(f, w) for v, w in zip(M[i], M[c])]
    inv = [row[n:] for row in M]          # inv = V^{-1}, V[i][k] = pts_i^k  ->  coeff_k = sum_i inv[k][i] val_i
    return inv


def interpolate(reg, F, pts_inv, vals):
    """vals: forms at the points; returns coefficient forms [c0, c1, ...]."""
    n = len(vals)
    return [reg.lin(vals, [pts_inv[k][i] for i in range(n)]) for k in range(n)]


def eqw(F, theta, mu):
    """row weights eqw(theta)_c = prod_j (bit_{mu-j}(c) ? theta_j : 1+theta_j); first challenge on the top bit."""
    out = []
    for c in range(1 << mu):
        w = 1
        for j in range(1, mu + 1):
            b = (c >> (mu - j)) & 1
            w = F.mul(w, theta[j - 1] if b else 1 ^ theta[j - 1])
        out.append(w)
    return out


# ============================================================================================ instance
class Instance:
    """Square-ish R1CS over F: Mrows = 2^l rows, z = (x, w); two witnesses w1, w2 satisfying the same (A,B,C,x)."""

    def __init__(self, F, rng, p=1, q=3):
        self.F, self.p, self.q = F, p, q
        self.l = clog2(p + q)
        self.Mrows = 1 << self.l
        nz = p + q
        while True:
            x = [rng.randrange(1, F.q) for _ in range(p)]
            w1 = [rng.randrange(F.q) for _ in range(q)]
            w2 = [rng.randrange(F.q) for _ in range(q)]
            if w1 == w2:
                continue
            z1, z2 = x + w1, x + w2
            A = [[rng.randrange(F.q) for _ in range(nz)] for _ in range(self.Mrows)]
            B = [[rng.randrange(F.q) for _ in range(nz)] for _ in range(self.Mrows)]
            C = []
            ok = True
            for r in range(self.Mrows):
                a1, b1 = self.dot(A[r], z1), self.dot(B[r], z1)
                a2, b2 = self.dot(A[r], z2), self.dot(B[r], z2)
                row = self.solve_row(rng, z1, z2, F.mul(a1, b1), F.mul(a2, b2))
                if row is None:
                    ok = False
                    break
                C.append(row)
            if ok:
                break
        self.x, self.w1, self.w2, self.A, self.B, self.C = x, w1, w2, A, B, C
        assert self.sat(w1) and self.sat(w2)

    def dot(self, a, b):
        F = self.F
        r = 0
        for u, v in zip(a, b):
            r ^= F.mul(u, v)
        return r

    def solve_row(self, rng, z1, z2, t1, t2):
        """random C-row with <C,z1> = t1, <C,z2> = t2 (dense: all free coordinates random)."""
        F = self.F
        nz = len(z1)
        for i in range(nz):
            for j in range(i + 1, nz):
                det = F.mul(z1[i], z2[j]) ^ F.mul(z1[j], z2[i])
                if det == 0:
                    continue
                row = [rng.randrange(F.q) for _ in range(nz)]
                r1 = t1 ^ self.dot(row, z1) ^ F.mul(row[i], z1[i]) ^ F.mul(row[j], z1[j])
                r2 = t2 ^ self.dot(row, z2) ^ F.mul(row[i], z2[i]) ^ F.mul(row[j], z2[j])
                idet = F.inv(det)
                row[i] = F.mul(idet, F.mul(r1, z2[j]) ^ F.mul(r2, z1[j]))
                row[j] = F.mul(idet, F.mul(z1[i], r2) ^ F.mul(z2[i], r1))
                assert self.dot(row, z1) == t1 and self.dot(row, z2) == t2
                return row
        return None

    def sat(self, w):
        F = self.F
        z = self.x + w
        return all(F.mul(self.dot(self.A[r], z), self.dot(self.B[r], z)) == self.dot(self.C[r], z)
                   for r in range(self.Mrows))

    def mat_vec(self, M, z):
        return [self.dot(M[r], z) for r in range(self.Mrows)]

    def mle(self, y, X):
        F = self.F
        acc = 0
        for r in range(self.Mrows):
            if y[r]:
                acc ^= F.mul(eq_eval(F, bits_of(r, self.l), X), y[r])
        return acc


# ============================================================================================ schedule
class Schedule:
    """levels: list of dicts {mu, kap, t, d, affine[, B0]}; aux code {kap2, t2, d2, affine2}.  m_s = 2^mu_s.
    layout = "padfirst"  : DESIGN sect. 1 default, column c = (kap_s fresh pads || chunk_c(incoming vector)).
    layout = "bodyfirst" : the exact-reshape + dense-pad layout sketched in DESIGN sect. 5 (made precise here):
                           column c = (body B_s || kap_s fresh pads || carried C_s), body = exact power-of-two
                           reshape of the incoming body (B_s = B_{s-1}/m_s), everything else (folded pads, carried
                           cells, level-0 overflow) chunked into the carried region; pads are an aligned high block
                           [B_s, B_s+kap_s) (highPadHom, L=1), so PAD(s) needs the affine domain and kap_s <= B_s."""

    def __init__(self, levels, kap2, t2, d2, affine2=True, layout="padfirst"):
        self.levels, self.kap2, self.t2, self.d2, self.affine2 = levels, kap2, t2, d2, affine2
        self.S = len(levels)
        self.layout = layout


def plan(inst, sch, kap=None):
    """Column layout of every level: {m, K, pads (positions), place (flat incoming index -> (col, pos)), B}."""
    l = inst.l
    N1 = inst.q + 3 * l + 1
    kap = list(kap) if kap is not None else [lv["kap"] for lv in sch.levels]
    out, prevlen, prevB = [], N1, None
    for s, lv in enumerate(sch.levels):
        m, k = 1 << lv["mu"], kap[s]
        if sch.layout == "padfirst":
            ch = -(-prevlen // m)
            place = [(i // ch, k + i % ch) for i in range(prevlen)]
            pads, K, B = list(range(k)), k + ch, None
        else:
            B = lv["B0"] if s == 0 else prevB // m
            assert s == 0 or prevB == m * B, "exact reshape of the body"
            nb = m * B if s == 0 else prevB
            assert nb <= prevlen
            rest = prevlen - nb
            C = -(-rest // m) if rest else 0
            place = [(i // B, i % B) if i < nb else ((i - nb) // C, B + k + (i - nb) % C) for i in range(prevlen)]
            pads, K = list(range(B, B + k)), B + k + C
            assert k <= B, "aligned high-pad block needs kap <= B"
            prevB = B
        out.append(dict(m=m, K=K, pads=pads, place=place, B=B))
        prevlen = K
    Kaux = sch.kap2 + 4 + 2 * sum(lv["mu"] for lv in sch.levels)
    return dict(N1=N1, Kaux=Kaux, levels=out)


def lay_out(reg, P_s, incoming, pad_forms, zero):
    """columns of one level: pads at their positions, the incoming flat vector at its placement, zeros elsewhere."""
    cols = [[zero() for _ in range(P_s["K"])] for _ in range(P_s["m"])]
    for c in range(P_s["m"]):
        for j, pos in enumerate(P_s["pads"]):
            cols[c][pos] = pad_forms[c][j]
    for i, (c, pos) in enumerate(P_s["place"]):
        cols[c][pos] = incoming[i]
    return cols


def lay_out_scalar(P_s, incoming):
    cols = [[0] * P_s["K"] for _ in range(P_s["m"])]
    for i, (c, pos) in enumerate(P_s["place"]):
        cols[c][pos] = incoming[i]
    return cols


def build_codes(F, NB, inst, sch):
    P = plan(inst, sch)
    codes = [NovelCode(NB, lv["d"], P["levels"][s]["K"], lv.get("affine", True)) for s, lv in enumerate(sch.levels)]
    code2 = NovelCode(NB, sch.d2, P["Kaux"], sch.affine2)
    return codes, code2


# ============================================================================================ challenges
def draw_challenges(F, rng, inst, sch, pattern="random"):
    """pattern: random | zero | repeat | ones (theta=1) | gamma0 | eps0 | lam0 | thetabin."""
    l = inst.l
    z = pattern == "zero"

    def fe(nonzero=False):
        if z:
            return 0
        return rng.randrange(1 if nonzero else 0, F.q)
    ch = {"tau": [fe() for _ in range(l)], "eps": fe(), "alpha": [fe() for _ in range(l)],
          "lam": fe(), "eta": fe(), "theta": [], "Q": [], "zeta": []}
    for s, lv in enumerate(sch.levels):
        n = 1 << lv["d"]
        ch["theta"].append([fe() for _ in range(lv["mu"])])
        if z:
            ch["Q"].append([0] * lv["t"])
        elif pattern == "repeat":
            qq = rng.randrange(n)
            ch["Q"].append([qq] * (lv["t"] - 1) + [rng.randrange(n)])
        else:
            ch["Q"].append([rng.randrange(n) for _ in range(lv["t"])])
        ch["zeta"].append([fe() for _ in range(lv["t"])])
    ch["gamma"] = 0 if pattern in ("zero", "gamma0") else rng.randrange(1, F.q)
    n2 = 1 << sch.d2
    ch["S2"] = [0] * sch.t2 if z else [rng.randrange(n2) for _ in range(sch.t2)]
    if pattern == "ones":
        ch["theta"] = [[1] * len(t) for t in ch["theta"]]
    if pattern == "thetabin":
        ch["theta"] = [[rng.randrange(2) for _ in t] for t in ch["theta"]]
    if pattern == "eps0":
        ch["eps"] = 0
    if pattern == "lam0":
        ch["lam"] = 0
    return ch


def distinct_Q(F, rng, sch, ch):
    """force distinct query positions (used by the negative controls)."""
    for s, lv in enumerate(sch.levels):
        ch["Q"][s] = rng.sample(range(1 << lv["d"]), lv["t"])
    ch["S2"] = rng.sample(range(1 << sch.d2), sch.t2)
    return ch


# ============================================================================================ public front-end data
def front_public(F, inst, ch):
    """public quantities the verifier (and simulator) computes: r_M^pub/w(alpha), E, sigma1^msg, sigma2 (aux part)."""
    l, p, q = inst.l, inst.p, inst.q
    al, tau = ch["alpha"], ch["tau"]
    eqa = [eq_eval(F, bits_of(r, l), al) for r in range(inst.Mrows)]

    def rcomb(M):
        pub = [0] * p
        wit = [0] * q
        for r in range(inst.Mrows):
            for j in range(p + q):
                v = F.mul(eqa[r], M[r][j])
                if j < p:
                    pub[j] ^= v
                else:
                    wit[j - p] ^= v
        return pub, wit
    rA, rB, rC = rcomb(inst.A), rcomb(inst.B), rcomb(inst.C)
    a_pub = inst.dot(rA[0], inst.x)
    b_pub = inst.dot(rB[0], inst.x)
    c_pub = inst.dot(rC[0], inst.x)
    E = eq_eval(F, tau, al)
    lam, eta, eps = ch["lam"], ch["eta"], ch["eps"]
    eta2 = F.mul(eta, eta)
    lam2 = F.mul(lam, lam)
    eE = F.mul(eps, E)
    sig1 = []
    for i in range(q):
        v = F.mul(lam, rA[1][i]) ^ F.mul(F.mul(eta, lam), rB[1][i]) ^ F.mul(F.mul(eta2, F.mul(lam2, eE)), rC[1][i])
        sig1.append(v)
    for j in range(1, l + 1):
        suf = 1
        for i in range(j + 1, l + 1):
            suf = F.mul(suf, al[i - 1])
        for e in range(1, 4):
            sig1.append(F.mul(F.mul(eta2, lam2), F.mul(F.pw(al[j - 1], e), suf)))
    sig1.append(F.mul(eta2, lam2))                                    # tail
    sig2aux = [1, eta, F.mul(eta2, eE), F.mul(F.mul(eta2, eE), lam)]  # (rho1, rho2, pi, sigma)
    return dict(rA=rA, rB=rB, rC=rC, a_pub=a_pub, b_pub=b_pub, c_pub=c_pub, E=E, sig1=sig1, sig2aux=sig2aux)


def mu_form(reg, F, pub, ch, T, U, TU, R):
    """mu = T + lam a_pub + eta (U + lam b_pub) + eta^2 (lam^2 R + eps E T U + lam^2 eps E c_pub)  (forms)."""
    lam, eta, eps = ch["lam"], ch["eta"], ch["eps"]
    eta2, lam2 = F.mul(eta, eta), F.mul(lam, lam)
    eE = F.mul(eps, pub["E"])
    f = reg.add(T, reg.const(F.mul(lam, pub["a_pub"])))
    f = reg.add(f, reg.scale(eta, reg.add(U, reg.const(F.mul(lam, pub["b_pub"])))))
    inner = reg.add(reg.scale(lam2, R), reg.scale(eE, TU))
    inner = reg.add(inner, reg.const(F.mul(lam2, F.mul(eE, pub["c_pub"]))))
    return reg.add(f, reg.scale(eta2, inner))


def front_rec(reg, F, ch, tsc):
    """verifier recursion R := Rec_alpha(T_sc): tsc = [mu~, (c0,c2,c3)_j ...] forms."""
    run = tsc[0]
    for j in range(len(ch["alpha"])):
        c0, c2, c3 = tsc[1 + 3 * j], tsc[2 + 3 * j], tsc[3 + 3 * j]
        c1 = reg.add(run, reg.add(c2, c3))
        a = ch["alpha"][j]
        run = reg.lin([c0, c1, c2, c3], [1, a, F.mul(a, a), F.pw(a, 3)])
    return run


# ============================================================================================ fold-stage mask
def fold_mask_eval(reg, F, mc, X):
    """M(X) = tail + m1 (X1^2 + X1) prod_{l>1} X_l + sum_{j>=2} (m_j1 X_j + m_j2 X_j^2) prod_{l>j} X_l  (form)."""
    mu = len(X)
    out = mc["tail"][:]
    for j in range(1, mu + 1):
        y = X[j - 1]
        suf = 1
        for l_ in range(j + 1, mu + 1):
            suf = F.mul(suf, X[l_ - 1])
        if j == 1:
            reg.axpy(out, F.mul(F.mul(y, y) ^ y, suf), mc["m1"])
        else:
            reg.axpy(out, F.mul(y, suf), mc["m%d1" % j])
            reg.axpy(out, F.mul(F.mul(y, y), suf), mc["m%d2" % j])
    return out


def mask_coin_names(mu):
    names = ["m1", "tail"]
    for j in range(2, mu + 1):
        names += ["m%d1" % j, "m%d2" % j]
    return names


# ============================================================================================ the real protocol
def real_run(F, inst, sch, codes, code2, ch, w, opt=None):
    """Honest prover + verifier read program on (x, w) for fixed challenges.  Returns
    (reg, view: dict key -> form, checks: list of (label, form that must be identically 0 for Sat w))."""
    opt = opt or {}
    l, p, q = inst.l, inst.p, inst.q
    S = sch.S
    kap = [lv["kap"] for lv in sch.levels]
    for s, v in opt.get("kap_override", {}).items():
        kap[s] = v
    # layout plan (with overridden pads the column dims may shrink; codes keep their nominal K as an upper bound)
    PL = plan(inst, sch, kap)
    N1, Kaux = PL["N1"], PL["Kaux"]
    Kreal = [P_["K"] for P_ in PL["levels"]]
    reg = Reg(F)
    # ---- coins in the triangular order of DESIGN sect. 3
    cm = [reg.coin("front.m%d%d" % (j, e)) for j in range(1, l + 1) for e in range(1, 4)]
    ctail = reg.coin("front.tail")
    crho1, crho2, cPI = reg.coin("rho1"), reg.coin("rho2"), reg.coin("PI")
    cpad, cmask = [], []
    for s, lv in enumerate(sch.levels):
        ms = 1 << lv["mu"]
        cpad.append([[reg.coin("pad%d.%d.%d" % (s, c, i)) for i in range(kap[s])] for c in range(ms)])
        cmask.append({nm: reg.coin("M%d.%s" % (s, nm)) for nm in mask_coin_names(lv["mu"])} if lv["mu"] >= 1 else {})
    cp2 = [reg.coin("paux.%d" % i) for i in range(sch.kap2)]
    cga = [reg.coin("ga.%d" % i) for i in range(Kreal[S - 1])]
    cg2 = [reg.coin("g2.%d" % i) for i in range(Kaux)]
    reg.close()
    V = reg.var
    Z = reg.zero
    view, checks = {}, []

    # ---- R1CS data
    z = inst.x + w
    yA, yB, yC = inst.mat_vec(inst.A, z), inst.mat_vec(inst.B, z), inst.mat_vec(inst.C, z)
    tau, eps, al = ch["tau"], ch["eps"], ch["alpha"]

    def P_tau(X):
        return F.mul(eq_eval(F, tau, X), F.mul(inst.mle(yA, X), inst.mle(yB, X)) ^ inst.mle(yC, X))

    mf = {(j, e): V(cm[(j - 1) * 3 + (e - 1)]) for j in range(1, l + 1) for e in range(1, 4)}
    tailf = V(ctail)

    def Mfront(X):
        out = tailf[:]
        for j in range(1, l + 1):
            suf = 1
            for i in range(j + 1, l + 1):
                suf = F.mul(suf, X[i - 1])
            for e in range(1, 4):
                reg.axpy(out, F.mul(F.pw(X[j - 1], e), suf), mf[(j, e)])
        return out

    def Qf(X):
        return reg.add(reg.const(F.mul(eps, P_tau(X))), Mfront(X))

    # ---- round 2: SPEC sect. 6 sends mu~ := s_1(1) = m11 + m12 + m13 (equals sum_b Q(b) iff res~(tau) = 0)
    cube = Z()
    for r in range(1 << l):
        cube = reg.add(cube, Qf(bits_of(r, l)))
    mut = reg.add(mf[(1, 1)], reg.add(mf[(1, 2)], mf[(1, 3)]))
    checks.append(("front: mu~ = sum_b Q(b)", reg.add(cube, mut)))
    view[("mu~",)] = mut
    tsc = [mut]
    pts4 = [0, 1, 2, 3]
    inv4 = vandermonde_inverse(F, pts4)
    for j in range(1, l + 1):
        vals = []
        for Y in pts4:
            acc = Z()
            for r in range(1 << (l - j)):
                X = list(al[: j - 1]) + [Y] + bits_of(r, l - j)
                acc = reg.add(acc, Qf(X))
            vals.append(acc)
        c0, c1, c2, c3 = interpolate(reg, F, inv4, vals)
        view[("sc", j, 0)], view[("sc", j, 2)], view[("sc", j, 3)] = c0, c2, c3
        tsc += [c0, c2, c3]
    Rv = front_rec(reg, F, ch, tsc)
    a, b, c = inst.mle(yA, al), inst.mle(yB, al), inst.mle(yC, al)
    E = eq_eval(F, tau, al)
    checks.append(("front: Rec(T_sc) = eps E (ab+c) + M(alpha)",
                   reg.add(Rv, reg.add(reg.const(F.mul(F.mul(eps, E), F.mul(a, b) ^ c)), Mfront(al)))))

    # ---- W1 = O_0: msg1 = (w || masks || tail), placed by the layout plan (pads at their positions)
    msg1 = [reg.const(v) for v in w] + [mf[(j, e)] for j in range(1, l + 1) for e in range(1, 4)] + [tailf]
    m0 = 1 << sch.levels[0]["mu"]
    padon = not opt.get("no_pads", False)
    cols = lay_out(reg, PL["levels"][0], msg1,
                   [[V(i) if padon else Z() for i in cpad[0][cc]] for cc in range(m0)], Z)

    # ---- W2: f2 = (p2 || rho1, rho2, pi, sigma || fold masks of every stage)
    rho1, rho2, PI = V(crho1), V(crho2), V(cPI)
    sigf = reg.add(reg.scale(b, rho1), reg.scale(a, rho2))
    f2 = [V(i) for i in cp2] + [rho1, rho2, PI, sigf]
    mpos = []
    for s, lv in enumerate(sch.levels):
        d = {}
        for nm in mask_coin_names(lv["mu"]) if lv["mu"] >= 1 else []:
            d[nm] = len(f2)
            f2.append(V(cmask[s][nm]) if s not in opt.get("no_mask", ()) else Z())
        mpos.append(d)
    assert len(f2) == Kaux
    T = reg.add(rho1, reg.const(F.mul(ch["lam"], a)))
    U = reg.add(rho2, reg.const(F.mul(ch["lam"], b)))
    view[("T",)], view[("U",)] = T, U
    lam = ch["lam"]
    TU = reg.add(PI, reg.add(reg.scale(lam, sigf), reg.const(F.mul(F.mul(lam, lam), F.mul(a, b)))))
    reg.extra = {"TU": TU}          # T*U as an affine form (used by the Psi-identity check)
    pub = front_public(F, inst, ch)
    mu_v = mu_form(reg, F, pub, ch, T, U, TU, Rv)

    # ---- kernel sigma1 as an m0 x K0 matrix (pads 0), sigma2 on f2
    kern = lay_out_scalar(PL["levels"][0], pub["sig1"])
    sig2 = [0] * sch.kap2 + pub["sig2aux"] + [0] * (Kaux - sch.kap2 - 4)
    lhs = reg.zero()
    for cc in range(m0):
        lhs = reg.add(lhs, reg.lin(cols[cc], kern[cc]))
    lhs = reg.add(lhs, reg.lin(f2, sig2))
    checks.append(("front: <f1,s1> + <f2,s2> = mu", reg.add(lhs, mu_v)))

    run = mu_v
    pts3 = [0, 1, 2]
    inv3 = vandermonde_inverse(F, pts3)
    for s in range(S):
        lv = sch.levels[s]
        mu, ms = lv["mu"], 1 << lv["mu"]
        code = codes[s]
        theta = ch["theta"][s]
        cform = reg.lin(f2, sig2)                                  # hidden constant <f2, sigma2>
        if ("reveal_c", s) in opt.get("reveals", ()):
            view[("rev_c", s)] = cform
        maskon = s not in opt.get("no_mask", ())
        mc = {nm: (V(cmask[s][nm]) if maskon else Z()) for nm in cmask[s]}

        def G(X):
            wts = eqw(F, X, mu) if mu else [1]
            FX = [reg.lin([cols[cc][i] for cc in range(ms)], wts) for i in range(len(cols[0]))]
            kX = []
            for i in range(len(cols[0])):
                acc = 0
                for cc in range(ms):
                    acc ^= F.mul(wts[cc], kern[cc][i])
                kX.append(acc)
            out = reg.lin(FX, kX)
            if mu >= 1:
                out = reg.add(out, fold_mask_eval(reg, F, mc, X))
            pr = 1
            for xx in X:
                pr = F.mul(pr, xx)
            return reg.axpy(out, pr, cform)

        # completeness at the start of the stage: sum_b G(b) = run
        tot = reg.zero()
        for r in range(1 << mu):
            tot = reg.add(tot, G([(r >> (mu - 1 - i)) & 1 for i in range(mu)]))
        checks.append(("stage %d: sum_b G(b) = run (SM1 + hidden constant)" % s, reg.add(tot, run)))
        for j in range(1, mu + 1):
            vals = []
            for Y in pts3:
                acc = reg.zero()
                for r in range(1 << (mu - j)):
                    X = list(theta[: j - 1]) + [Y] + [(r >> (mu - j - 1 - i)) & 1 for i in range(mu - j)]
                    acc = reg.add(acc, G(X))
                vals.append(acc)
            h0, h1, h2 = interpolate(reg, F, inv3, vals)
            view[("fold", s, j, 0)], view[("fold", s, j, 2)] = h0, h2
            if ("reveal_c1", s, j) in opt.get("reveals", ()):
                view[("rev_c1", s, j)] = h1
            # verifier
            c1v = reg.add(run, h2)
            checks.append(("stage %d round %d: c1 = run + c2" % (s, j), reg.add(c1v, h1)))
            th = theta[j - 1]
            run = reg.lin([h0, c1v, h2], [1, th, F.mul(th, th)])
        # outgoing claim pieces
        wts = eqw(F, theta, mu) if mu else [1]
        v = [reg.lin([cols[cc][i] for cc in range(ms)], wts) for i in range(len(cols[0]))]
        kp = []
        for i in range(len(cols[0])):
            acc = 0
            for cc in range(ms):
                acc ^= F.mul(wts[cc], kern[cc][i])
            kp.append(acc)
        if mu >= 1:
            Mth = fold_mask_eval(reg, F, mc, list(theta))
            if ("reveal_Mtheta", s) in opt.get("reveals", ()):
                view[("rev_Mth", s)] = Mth
            # sigma2 update: (prod theta) sigma2 + coefficients of M(theta) on the mask cells
            pt = 1
            for th in theta:
                pt = F.mul(pt, th)
            sig2 = [F.mul(pt, x) for x in sig2]
            for nm, pos in mpos[s].items():
                sig2[pos] ^= Mth[cmask[s][nm]] if maskon else 0
                if not maskon:
                    # the verifier still uses the public coefficient; with masks removed the cell is 0 anyway
                    probe = fold_mask_eval(reg, F, {k_: (V(cmask[s][k_])) for k_ in cmask[s]}, list(theta))
                    sig2[pos] ^= probe[cmask[s][nm]]
        checks.append(("stage %d: <v,k'> + <f2,sigma2'> = run" % s, reg.add(run, reg.add(reg.lin(v, kp), reg.lin(f2, sig2)))))
        # rows of O_s at set Q_s (+ extra reads for controls)
        Qs = ch["Q"][s]
        rows = {}
        for x in sorted(set(Qs) | set(e_[1] for e_ in opt.get("extra_rows", ()) if e_[0] == s)):
            rows[x] = [reg.lin(cols[cc], code.Bas[x][:len(cols[cc])]) for cc in range(ms)]
            for cc in range(ms):
                view[("row", s, x, cc)] = rows[x][cc]

        def zrow(x):
            return reg.lin(rows[x], wts)
        if s < S - 1:
            mn = 1 << sch.levels[s + 1]["mu"]
            khat = kp[:]
            for x, zt in zip(Qs, ch["zeta"][s]):
                for i in range(len(khat)):
                    khat[i] ^= F.mul(zt, code.Bas[x][i])
                run = reg.axpy(run, zt, zrow(x))
            cols = lay_out(reg, PL["levels"][s + 1], v,
                           [[V(i) if padon else reg.zero() for i in cpad[s + 1][cc]] for cc in range(mn)], reg.zero)
            kern = lay_out_scalar(PL["levels"][s + 1], khat)
            claim = reg.zero()
            for cc in range(mn):
                claim = reg.add(claim, reg.lin(cols[cc], kern[cc]))
            checks.append(("switch %d: claim carried (pads have kernel 0)" % s,
                           reg.add(run, reg.add(claim, reg.lin(f2, sig2)))))
        else:
            # ---- blinded terminal: G_a, G2, mu' ; gamma ; u_a, u2 ; (Q_{S-1}, S2)
            gam = ch["gamma"]
            blind = not opt.get("no_blind", False)
            ga = [V(i) if blind else reg.zero() for i in cga]
            g2 = [V(i) for i in cg2]
            mup = reg.add(reg.lin(ga, kp), reg.lin(g2, sig2))
            ua = [reg.add(gi, reg.scale(gam, vi)) for gi, vi in zip(ga, v)]
            u2 = [reg.add(gi, reg.scale(gam, fi)) for gi, fi in zip(g2, f2)]
            view[("mu'",)] = mup
            for i, f in enumerate(ua):
                view[("ua", i)] = f
            for i, f in enumerate(u2):
                view[("u2", i)] = f
            for x in sorted(set(Qs) | set(opt.get("extra_Ga", ()))):
                view[("Ga", x)] = reg.lin(ga, code.Bas[x][:len(ga)])
            S2 = sorted(set(ch["S2"]) | set(opt.get("extra_W2", ())))
            for x in S2:
                view[("W2", x)] = reg.lin(f2, code2.Bas[x])
                view[("G2", x)] = reg.lin(g2, code2.Bas[x])
            # decision (completeness identities)
            checks.append(("terminal: <u_a,k'> + <u2,s2> = mu' + gamma run",
                           reg.add(reg.add(reg.lin(ua, kp), reg.lin(u2, sig2)), reg.add(mup, reg.scale(gam, run)))))
            for x in sorted(set(Qs)):
                checks.append(("terminal: G_a row %d" % x,
                               reg.add(reg.lin(ua, code.Bas[x][:len(ua)]),
                                       reg.add(view[("Ga", x)], reg.scale(gam, zrow(x))))))
            for x in sorted(set(ch["S2"])):
                checks.append(("terminal: G2 cell %d" % x,
                               reg.add(reg.lin(u2, code2.Bas[x]), reg.add(view[("G2", x)], reg.scale(gam, view[("W2", x)])))))
    return reg, view, checks


# ============================================================================================ the simulator
def sim_run(F, inst, sch, codes, code2, ch, opt=None):
    """S^sm: core vector Y uniform (as coins); every other read cell = Psi(x, rho, Y).  No witness."""
    opt = opt or {}
    l, S = inst.l, sch.S
    PL = plan(inst, sch)
    Kaux = PL["Kaux"]
    K = [P_["K"] for P_ in PL["levels"]]
    reg = Reg(F)
    ytsc = [reg.coin("Y.tsc.%d" % i) for i in range(3 * l + 1)]
    yT, yU, yTU = reg.coin("Y.T"), reg.coin("Y.U"), reg.coin("Y.TU")
    yrows, yfold = {}, {}
    for s, lv in enumerate(sch.levels):
        ms = 1 << lv["mu"]
        for x in sorted(set(ch["Q"][s])):
            for cc in range(ms):
                yrows[(s, x, cc)] = reg.coin("Y.row.%d.%d.%d" % (s, x, cc))
        for j in range(1, lv["mu"] + 1):
            yfold[(s, j, 0)] = reg.coin("Y.fold.%d.%d.0" % (s, j))
            yfold[(s, j, 2)] = reg.coin("Y.fold.%d.%d.2" % (s, j))
    yW2 = {x: reg.coin("Y.W2.%d" % x) for x in sorted(set(ch["S2"]))}
    yua = [reg.coin("Y.ua.%d" % i) for i in range(K[S - 1])]
    yu2 = [reg.coin("Y.u2.%d" % i) for i in range(Kaux)]
    reg.close()
    V = reg.var
    view = {}
    tsc = [V(i) for i in ytsc]
    view[("mu~",)] = tsc[0]
    for j in range(1, l + 1):
        view[("sc", j, 0)], view[("sc", j, 2)], view[("sc", j, 3)] = tsc[1 + 3 * (j - 1)], tsc[2 + 3 * (j - 1)], tsc[3 + 3 * (j - 1)]
    T, U, TU = V(yT), V(yU), V(yTU)
    view[("T",)], view[("U",)] = T, U
    pub = front_public(F, inst, ch)
    R = front_rec(reg, F, ch, tsc)
    run = mu_form(reg, F, pub, ch, T, U, TU, R)
    kern = lay_out_scalar(PL["levels"][0], pub["sig1"])
    sig2 = [0] * sch.kap2 + pub["sig2aux"] + [0] * (Kaux - sch.kap2 - 4)
    mpos, off = [], sch.kap2 + 4
    for lv in sch.levels:
        d = {}
        for nm in mask_coin_names(lv["mu"]) if lv["mu"] >= 1 else []:
            d[nm] = off
            off += 1
        mpos.append(d)
    for s in range(S):
        lv = sch.levels[s]
        mu, ms = lv["mu"], 1 << lv["mu"]
        theta = ch["theta"][s]
        code = codes[s]
        for j in range(1, mu + 1):
            h0, h2 = V(yfold[(s, j, 0)]), V(yfold[(s, j, 2)])
            view[("fold", s, j, 0)], view[("fold", s, j, 2)] = h0, h2
            c1 = reg.add(run, h2)
            th = theta[j - 1]
            run = reg.lin([h0, c1, h2], [1, th, F.mul(th, th)])
            # kernel fold (public)
            h = len(kern) // 2
            kern = [[x ^ F.mul(th, x ^ y) for x, y in zip(kern[i], kern[i + h])] for i in range(h)]
        kp = kern[0]
        if mu >= 1:
            # public sigma2 update (coefficients of M(theta) on mask cells, by evaluation of a probe form)
            pt = 1
            for th in theta:
                pt = F.mul(pt, th)
            sig2 = [F.mul(pt, x) for x in sig2]
            pr = Reg(F)
            idx = {nm: pr.coin(nm) for nm in mask_coin_names(mu)}
            pr.close()
            probe = fold_mask_eval(pr, F, {nm: pr.var(i) for nm, i in idx.items()}, list(theta))
            for nm, pos in mpos[s].items():
                sig2[pos] ^= probe[idx[nm]]
        wts = eqw(F, theta, mu) if mu else [1]
        Qs = ch["Q"][s]
        rows = {x: [V(yrows[(s, x, cc)]) for cc in range(ms)] for x in sorted(set(Qs))}
        for x, r_ in rows.items():
            for cc in range(ms):
                view[("row", s, x, cc)] = r_[cc]

        def zrow(x):
            return reg.lin(rows[x], wts)
        if s < S - 1:
            khat = kp[:]
            for x, zt in zip(Qs, ch["zeta"][s]):
                for i in range(len(khat)):
                    khat[i] ^= F.mul(zt, code.Bas[x][i])
                run = reg.axpy(run, zt, zrow(x))
            kern = lay_out_scalar(PL["levels"][s + 1], khat)
        else:
            gam = ch["gamma"]
            ua, u2 = [V(i) for i in yua], [V(i) for i in yu2]
            for i, f in enumerate(ua):
                view[("ua", i)] = f
            for i, f in enumerate(u2):
                view[("u2", i)] = f
            view[("mu'",)] = reg.add(reg.add(reg.lin(ua, kp), reg.lin(u2, sig2)), reg.scale(gam, run))
            for x in sorted(set(Qs)):
                view[("Ga", x)] = reg.add(reg.lin(ua, code.Bas[x][:len(ua)]), reg.scale(gam, zrow(x)))
            for x in sorted(set(ch["S2"])):
                view[("W2", x)] = V(yW2[x])
                view[("G2", x)] = reg.add(reg.lin(u2, code2.Bas[x]), reg.scale(gam, V(yW2[x])))
    return reg, view


# ============================================================================================ exact laws
def law_of(F, reg, view, keys, nl_names):
    """view restricted to `keys` = A c + b0 + X b1 + Y b2 + XY b3 with (X, Y, XY) the coins nl_names.
    Returns (Span of Im A, Counter of canonical coset representatives over (X,Y) in F^2)."""
    nlX, nlY, nlXY = (reg.index[n] for n in nl_names)
    rows = [view[k] for k in keys]
    Vn = len(rows)
    lin_cols = [i for i in range(reg.n) if i not in (nlX, nlY, nlXY)]
    colvecs = [[r[i] for r in rows] for i in lin_cols]
    sp = Span(F, colvecs, Vn)
    b0 = sp.reduce([r[-1] for r in rows])
    b1 = sp.reduce([r[nlX] for r in rows])
    b2 = sp.reduce([r[nlY] for r in rows])
    b3 = sp.reduce([r[nlXY] for r in rows])
    free = [i for i in range(Vn) if i not in set(sp.pivots())]
    B0 = [b0[i] for i in free]
    B1 = [b1[i] for i in free]
    B2 = [b2[i] for i in free]
    B3 = [b3[i] for i in free]
    cnt = Counter()
    mul = F.mul
    for X in range(F.q):
        tX = [B0[i] ^ mul(X, B1[i]) for i in range(len(free))]
        for Y in range(F.q):
            XY = mul(X, Y)
            cnt[tuple(tX[i] ^ mul(Y, B2[i]) ^ mul(XY, B3[i]) for i in range(len(free)))] += 1
    return sp, cnt, free


def laws_equal(F, la, lb):
    spa, ca, fa = la
    spb, cb, fb = lb
    if not spa.same_as(spb):
        return False
    if fa != fb:   # same span => same pivots => same free coordinates (fully reduced form is canonical)
        return False
    return ca == cb


REAL_NL = ("rho1", "rho2", "PI")
SIM_NL = ("Y.T", "Y.U", "Y.TU")
