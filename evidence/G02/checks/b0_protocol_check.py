"""G02 end-to-end algebraic check of the recommended characteristic-two construction "B0".

Over GF(2^8) (characteristic 2) with a small general R1CS (arbitrary field witness):
  round 1   P: W1 = Enc(w || maskcoins ; pads1)          V: tau in F^k
  round 2   P: mu~ (= mask hypercube sum = s_1(1))       V: eps
  rounds    P: compressed cubic round poly (c0,c2,c3)    V: alpha_j        (k rounds)
  aux       P: W2 = Enc(rho1,rho2,rho1*rho2,rho1*b+rho2*a ; pads2)   V: lam
  resp      P: T = rho1 + lam*a, U = rho2 + lam*b        V: eta
  blind     P: G1 = Enc(g1), G2 = Enc(g2), mu' = <g, sl> V: gam
  open      P: u1 = g1 + gam*(msg1||pads1), u2 = ...     V: S (t distinct positions)
  decide:   sumcheck checks, batched hidden linear claim <u,sl> = mu' + gam*mu,
            Enc(u_i)[S] = G_i[S] + gam*W_i[S].
Checks:
  C1 completeness for two different satisfying witnesses (all challenge patterns incl. zeros);
  C2 perfect-HVZK witness swap: for every (w1, coins1, rho) an explicit coin vector coins2
     gives view(w2, coins2, rho) == view(w1, coins1, rho), and the swap is invertible
     (bijection of the finite coin space for each fixed rho);
  C3 inner-mask variant A0: masked virtual polynomials agree with Mz on the cube, the
     revealed value is offset by c_M*alpha_k*(alpha_k+1), and the last round degree becomes 5.

Run:  python3 -I evidence/G02/checks/b0_protocol_check.py
"""
import itertools
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gf import GF256, interpolate, poly_eval, rank, solve  # noqa: E402

F = GF256()
add, mul = F.add, F.mul
random.seed(391)


def rnd():
    return random.randrange(F.q)


def fsum(xs):
    s = 0
    for x in xs:
        s ^= x
    return s


def dot(u, v):
    return fsum(mul(a, b) for a, b in zip(u, v))


def cube(n):
    return list(itertools.product((0, 1), repeat=n))


def eq(xs, ys):
    r = 1
    for x, y in zip(xs, ys):
        r = mul(r, add(mul(x, y), mul(add(1, x), add(1, y))))  # char 2: 1-x = 1+x
    return r


# ----------------------------- instance -----------------------------------
K = 2                      # row variables, m = 4 constraints
M_ROWS = 1 << K
N_PUB = 2                  # z = (1, x1, w...)
N_W = 4
N = N_PUB + N_W
D = 3                      # cubic sumcheck
N_MASK = D * K + 1
T_Q = 3                    # queries per codeword = pad count
DOMAIN = list(range(1, 33))  # 32 distinct NONZERO evaluation points


def make_instance():
    x1 = rnd()
    w1 = [rnd() for _ in range(N_W)]
    w2 = [rnd() for _ in range(N_W)]
    z1 = [1, x1] + w1
    z2 = [1, x1] + w2
    A = [[rnd() for _ in range(N)] for _ in range(M_ROWS)]
    B = [[rnd() for _ in range(N)] for _ in range(M_ROWS)]
    C = []
    for i in range(M_ROWS):
        t1 = mul(dot(A[i], z1), dot(B[i], z1))
        t2 = mul(dot(A[i], z2), dot(B[i], z2))
        # find C row with C.z1 = t1, C.z2 = t2 (random particular solution + kernel noise)
        base = solve(F, [z1, z2], [t1, t2])
        assert base is not None
        # add a random kernel element: pick free coords then re-solve
        free = [rnd() for _ in range(N - 2)]
        sol = solve(F, [z1[:2], z2[:2]], [add(t1, dot(z1[2:], free)), add(t2, dot(z2[2:], free))])
        row = sol + free if sol is not None else base
        assert dot(row, z1) == t1 and dot(row, z2) == t2
        C.append(row)
    return x1, w1, w2, A, B, C


def mle_rows(Mat, z):
    v = [dot(r, z) for r in Mat]
    rows = cube(K)
    return lambda X: fsum(mul(eq(rows[i], X), v[i]) for i in range(M_ROWS))


def row_comb(Mat, alpha):
    rows = cube(K)
    return [fsum(mul(eq(rows[i], alpha), Mat[i][j]) for i in range(M_ROWS)) for j in range(N)]


# ----------------------------- masks --------------------------------------

def mask_poly(a, tail):
    def M(X):
        s = tail
        for j in range(K):
            t = poly_eval(F, [0] + a[j], X[j])
            for l in range(j + 1, K):
                t = mul(t, X[l])
            s = add(s, t)
        return s
    return M


def observe(a, tail):
    obs = [fsum(a[0])]
    for j in range(K):
        obs.append(tail if j == K - 1 else fsum(a[j + 1]))
        obs.extend(a[j][1:])
    return obs


def recover(obs):
    a = [[0] * D for _ in range(K)]
    pos = 1
    c0s = []
    for j in range(K):
        c0s.append(obs[pos])
        a[j][1:] = obs[pos + 1: pos + D]
        pos += D
    tail = c0s[K - 1]
    for j in range(K):
        prev = obs[0] if j == 0 else c0s[j - 1]
        a[j][0] = add(prev, fsum(a[j][1:]))
    return a, tail


def suffix_coeffs(alpha):
    """coefficient vector of M(alpha) over (a_{j,e}) and tail."""
    co = []
    for j in range(K):
        pre = 1
        for l in range(j + 1, K):
            pre = mul(pre, alpha[l])
        p = 1
        for e in range(1, D + 1):
            p = mul(p, alpha[j])
            co.append(mul(pre, p))
    co.append(1)
    return co


XS = [0, 1, 2, 3]


def round_poly(Q, prefix, j):
    ys = []
    for x in XS:
        ys.append(fsum(Q(tuple(prefix) + (x,) + b) for b in cube(K - j - 1)))
    return interpolate(F, XS, ys)


# ----------------------------- code ---------------------------------------

def enc(coeffs, x):
    return poly_eval(F, coeffs, x)


def enc_at(coeffs, S):
    return [enc(coeffs, DOMAIN[s]) for s in S]


def pad_matrix(msg_len, S):
    return [[F_pow(DOMAIN[s], msg_len + j) for j in range(T_Q)] for s in S]


def F_pow(x, e):
    r = 1
    for _ in range(e):
        r = mul(r, x)
    return r


# ----------------------------- protocol -----------------------------------

def run(inst, w, coins, rho):
    x1, _, _, A, B, C = inst
    z = [1, x1] + w
    a_m, tail, pads1, r1, r2, pads2, g1, g2 = coins
    tau, eps, alpha, lam, eta, gam, S = rho
    Az, Bz, Cz = mle_rows(A, z), mle_rows(B, z), mle_rows(C, z)
    P = lambda X: mul(eq(tau, X), add(mul(Az(X), Bz(X)), Cz(X)))
    Mk = mask_poly(a_m, tail)
    Q = lambda X: add(mul(eps, P(X)), Mk(X))
    view = []
    msg1 = w + [c for row in a_m for c in row] + [tail]
    W1 = msg1 + pads1
    mu_t = fsum(Mk(b) for b in cube(K))
    view.append(("mu~", mu_t))
    rounds = []
    for j in range(K):
        h = round_poly(Q, alpha[:j], j)
        rounds.append(h)
        view.append(("round", j, h[0], h[2], h[3]))
    a, b, c = Az(tuple(alpha)), Bz(tuple(alpha)), Cz(tuple(alpha))
    aux = [r1, r2, mul(r1, r2), add(mul(r1, b), mul(r2, a))]
    W2 = aux + pads2
    T = add(r1, mul(lam, a))
    U = add(r2, mul(lam, b))
    view.append(("TU", T, U))
    # verifier-side reconstruction of the running claim
    running = mu_t  # claimed sum eps*0 + mu~
    for j, h in enumerate(rounds):
        c1 = add(running, add(h[2], h[3]))
        running = poly_eval(F, [h[0], c1, h[2], h[3]], alpha[j])
    Rk = running
    E = eq(tau, alpha)
    rA, rB, rC = row_comb(A, alpha), row_comb(B, alpha), row_comb(C, alpha)
    a_pub, b_pub, c_pub = dot(rA[:N_PUB], [1, x1]), dot(rB[:N_PUB], [1, x1]), dot(rC[:N_PUB], [1, x1])
    eE = mul(eps, E)
    l2 = mul(lam, lam)
    eta2 = mul(eta, eta)
    sl_w = [fsum([mul(lam, rA[N_PUB + i]), mul(mul(eta, lam), rB[N_PUB + i]),
                  mul(mul(eta2, mul(l2, eE)), rC[N_PUB + i])]) for i in range(N_W)]
    sl_m = [mul(mul(eta2, l2), cc) for cc in suffix_coeffs(alpha)]
    sl1 = sl_w + sl_m
    sl2 = [1, eta, mul(eta2, eE), mul(eta2, mul(eE, lam))]
    mu = fsum([add(T, mul(lam, a_pub)), mul(eta, add(U, mul(lam, b_pub))),
               mul(eta2, fsum([mul(l2, Rk), mul(eE, mul(T, U)), mul(l2, mul(eE, c_pub))]))])
    mu_p = add(dot(g1[:len(msg1)], sl1), dot(g2[:4], sl2))
    view.append(("mu'", mu_p))
    u1 = [add(gv, mul(gam, wv)) for gv, wv in zip(g1, W1)]
    u2 = [add(gv, mul(gam, wv)) for gv, wv in zip(g2, W2)]
    view.append(("u1", tuple(u1)))
    view.append(("u2", tuple(u2)))
    view.append(("W1[S]", tuple(enc_at(W1, S))))
    view.append(("W2[S]", tuple(enc_at(W2, S))))
    view.append(("G1[S]", tuple(enc_at(g1, S))))
    view.append(("G2[S]", tuple(enc_at(g2, S))))
    # decision (verifier only uses view + public data)
    ok = True
    ok &= (add(mul(eE, add(mul(a, b), c)), Mk(tuple(alpha))) == Rk)  # sanity (prover side)
    ok &= add(dot(u1[:len(msg1)], sl1), dot(u2[:4], sl2)) == add(mu_p, mul(gam, mu))
    ok &= all(add(e_u, add(e_g, mul(gam, e_w))) == 0 for e_u, e_g, e_w in
              zip(enc_at(u1, S), enc_at(g1, S), enc_at(W1, S)))
    ok &= all(add(e_u, add(e_g, mul(gam, e_w))) == 0 for e_u, e_g, e_w in
              zip(enc_at(u2, S), enc_at(g2, S), enc_at(W2, S)))
    # honest linear claim itself
    ok &= add(dot(msg1, sl1), dot(aux, sl2)) == mu
    return tuple(view), ok, dict(P=P, a=a, b=b, msg1=msg1, aux=aux)


def random_coins():
    a_m = [[rnd() for _ in range(D)] for _ in range(K)]
    tail = rnd()
    pads1 = [rnd() for _ in range(T_Q)]
    r1, r2 = rnd(), rnd()
    pads2 = [rnd() for _ in range(T_Q)]
    g1 = [rnd() for _ in range(N_W + N_MASK + T_Q)]
    g2 = [rnd() for _ in range(4 + T_Q)]
    return (a_m, tail, pads1, r1, r2, pads2, g1, g2)


def random_rho(pattern):
    tau = [rnd() for _ in range(K)]
    alpha = [rnd() for _ in range(K)]
    eps, lam, eta, gam = rnd(), rnd(), rnd(), rnd()
    if pattern == 1:
        tau, alpha, eps, lam, eta, gam = [0] * K, [0] * K, 0, 0, 0, 0
    elif pattern == 2:
        tau, alpha = [1] * K, [1] * K
    elif pattern == 3:
        alpha = [0, rnd()]
        gam = 0
    S = random.sample(range(len(DOMAIN)), T_Q)
    return (tau, eps, alpha, lam, eta, gam, S)


def swap(inst, w_from, w_to, coins, rho):
    """Explicit coin map: view(w_to, swap(coins)) == view(w_from, coins)."""
    x1, _, _, A, B, C = inst
    a_m, tail, pads1, r1, r2, pads2, g1, g2 = coins
    tau, eps, alpha, lam, eta, gam, S = rho
    vf, _, df = run(inst, w_from, coins, rho)
    # 1. masks: observe(m2) = observe(m1) + eps*(Ppart(w_from) - Ppart(w_to))
    def ppart(w):
        z = [1, x1] + w
        Az, Bz, Cz = mle_rows(A, z), mle_rows(B, z), mle_rows(C, z)
        P = lambda X: mul(eq(tau, X), add(mul(Az(X), Bz(X)), Cz(X)))
        out = [0]  # P contributes 0 to mu~ (mask-only message)
        for j in range(K):
            h = round_poly(P, alpha[:j], j)
            out.extend([h[0], h[2], h[3]])
        return out, Az(tuple(alpha)), Bz(tuple(alpha))
    pf, a_f, b_f = ppart(w_from)
    pt, a_t, b_t = ppart(w_to)
    obs = observe(a_m, tail)
    target = [add(o, mul(eps, add(x, y))) for o, x, y in zip(obs, pf, pt)]
    a2, tail2 = recover(target)
    # 2. product-gadget coins
    r1b = add(r1, mul(lam, add(a_f, a_t)))
    r2b = add(r2, mul(lam, add(b_f, b_t)))
    aux2 = [r1b, r2b, mul(r1b, r2b), add(mul(r1b, b_t), mul(r2b, a_t))]
    # 3. pads so that queried cells agree
    msg1_to = w_to + [c for row in a2 for c in row] + [tail2]
    W1_from = df["msg1"] + pads1
    W2_from = df["aux"] + pads2
    rhs1 = [add(v, enc(msg1_to, DOMAIN[s])) for v, s in zip(enc_at(W1_from, S), S)]
    pads1b = solve(F, pad_matrix(len(msg1_to), S), rhs1)
    rhs2 = [add(v, enc(aux2, DOMAIN[s])) for v, s in zip(enc_at(W2_from, S), S)]
    pads2b = solve(F, pad_matrix(4, S), rhs2)
    # 4. blinders absorb the full responses
    W1_to = msg1_to + pads1b
    W2_to = aux2 + pads2b
    u1 = [add(gv, mul(gam, wv)) for gv, wv in zip(g1, W1_from)]
    u2 = [add(gv, mul(gam, wv)) for gv, wv in zip(g2, W2_from)]
    g1b = [add(uv, mul(gam, wv)) for uv, wv in zip(u1, W1_to)]
    g2b = [add(uv, mul(gam, wv)) for uv, wv in zip(u2, W2_to)]
    return (a2, tail2, pads1b, r1b, r2b, pads2b, g1b, g2b)


def simulate(inst, rho, Y):
    """Witness-free Phi(rho, Y): rebuild the complete view from the uniform block Y =
    (mu~, compressed rounds, T, U, u1, u2, W1[S], W2[S]) and public data only."""
    x1, _, _, A, B, C = inst
    tau, eps, alpha, lam, eta, gam, S = rho
    mu_t, rounds, T, U, u1, u2, W1S, W2S = Y
    running = mu_t
    for j, (c0, c2, c3) in enumerate(rounds):
        c1 = add(running, add(c2, c3))
        running = poly_eval(F, [c0, c1, c2, c3], alpha[j])
    Rk = running
    E = eq(tau, alpha)
    rA, rB, rC = row_comb(A, alpha), row_comb(B, alpha), row_comb(C, alpha)
    a_pub, b_pub, c_pub = dot(rA[:N_PUB], [1, x1]), dot(rB[:N_PUB], [1, x1]), dot(rC[:N_PUB], [1, x1])
    eE, l2, eta2 = mul(eps, E), mul(lam, lam), mul(eta, eta)
    sl_w = [fsum([mul(lam, rA[N_PUB + i]), mul(mul(eta, lam), rB[N_PUB + i]),
                  mul(mul(eta2, mul(l2, eE)), rC[N_PUB + i])]) for i in range(N_W)]
    sl1 = sl_w + [mul(mul(eta2, l2), cc) for cc in suffix_coeffs(alpha)]
    sl2 = [1, eta, mul(eta2, eE), mul(eta2, mul(eE, lam))]
    mu = fsum([add(T, mul(lam, a_pub)), mul(eta, add(U, mul(lam, b_pub))),
               mul(eta2, fsum([mul(l2, Rk), mul(eE, mul(T, U)), mul(l2, mul(eE, c_pub))]))])
    n1 = N_W + N_MASK
    mu_p = add(add(dot(u1[:n1], sl1), dot(u2[:4], sl2)), mul(gam, mu))
    G1S = tuple(add(e, mul(gam, wv)) for e, wv in zip(enc_at(list(u1), S), W1S))
    G2S = tuple(add(e, mul(gam, wv)) for e, wv in zip(enc_at(list(u2), S), W2S))
    view = [("mu~", mu_t)] + [("round", j, *r) for j, r in enumerate(rounds)]
    view += [("TU", T, U), ("mu'", mu_p), ("u1", tuple(u1)), ("u2", tuple(u2)),
             ("W1[S]", tuple(W1S)), ("W2[S]", tuple(W2S)), ("G1[S]", G1S), ("G2[S]", G2S)]
    return tuple(view)


def extract_Y(view):
    d = {}
    rounds = []
    for item in view:
        if item[0] == "round":
            rounds.append(item[2:])
        else:
            d[item[0]] = item[1:]
    return (d["mu~"][0], rounds, d["TU"][0], d["TU"][1], d["u1"][0], d["u2"][0],
            d["W1[S]"][0], d["W2[S]"][0])


def c3_inner_masks():
    """A0 variant: V_M(X) = Mz~(X) + c_M * X_k (X_k + 1)."""
    inst = make_instance()
    x1, w1, _, A, B, C = inst
    z = [1, x1] + w1
    ok_cube = ok_val = True
    deg_last = deg_other = None
    for _ in range(20):
        cA = rnd()
        Az = mle_rows(A, z)
        VA = lambda X: add(Az(X), mul(cA, mul(X[-1], add(X[-1], 1))))
        for i, bpt in enumerate(cube(K)):
            if VA(bpt) != dot(A[i], z):
                ok_cube = False
        al = tuple(rnd() for _ in range(K))
        if add(VA(al), Az(al)) != mul(cA, mul(al[-1], add(al[-1], 1))):
            ok_val = False
    # degree of round polys of eq*(VA*VB - VC) with inner masks on X_k
    cA, cB, cC = rnd(), rnd(), rnd()
    Az, Bz, Cz = mle_rows(A, z), mle_rows(B, z), mle_rows(C, z)
    inner = lambda f, cc: (lambda X: add(f(X), mul(cc, mul(X[-1], add(X[-1], 1)))))
    VA, VB, VC = inner(Az, cA), inner(Bz, cB), inner(Cz, cC)
    tau = [rnd() for _ in range(K)]
    P = lambda X: mul(eq(tau, X), add(mul(VA(X), VB(X)), VC(X)))
    xs = list(range(7))
    gam = [rnd() for _ in range(K)]
    degs = []
    for j in range(K):
        ys = [fsum(P(tuple(gam[:j]) + (x,) + b) for b in cube(K - j - 1)) for x in xs]
        co = interpolate(F, xs, ys)
        d = max([i for i, v in enumerate(co) if v != 0], default=-1)
        degs.append(d)
    return ok_cube, ok_val, degs


def main():
    lines = []
    inst = make_instance()
    x1, w1, w2, A, B, C = inst
    assert w1 != w2
    comp = swaps = inverse = 0
    trials = 60
    for t in range(trials):
        rho = random_rho(t % 4)
        coins = random_coins()
        v1, ok1, _ = run(inst, w1, coins, rho)
        coins_b = random_coins()
        _, ok2, _ = run(inst, w2, coins_b, rho)
        comp += ok1 and ok2
        c2 = swap(inst, w1, w2, coins, rho)
        v2, ok3, _ = run(inst, w2, c2, rho)
        swaps += (v1 == v2) and ok3
        c1back = swap(inst, w2, w1, c2, rho)
        inverse += (c1back == coins)
    # Negative controls: each ingredient is load-bearing.  Replace one block of the
    # swapped coins by the original coins and check that the view now differs.
    names = ["masks(a)", "tail", "pads1", "rho1", "rho2", "pads2", "g1", "g2"]
    differs = {n: 0 for n in names}
    same_coins_differs = 0
    for t in range(20):
        rho = random_rho(0)
        coins = random_coins()
        v1, _, _ = run(inst, w1, coins, rho)
        same_coins_differs += run(inst, w2, coins, rho)[0] != v1
        c2 = list(swap(inst, w1, w2, coins, rho))
        for idx, n in enumerate(names):
            c2b = list(c2)
            c2b[idx] = coins[idx]
            if c2b[idx] == c2[idx]:
                continue
            differs[n] += run(inst, w2, tuple(c2b), rho)[0] != v1
    lines.append(f"N0 same coins, different witness -> different view: {same_coins_differs}/20")
    lines.append("N1 undoing one swapped coin block -> view differs (out of 20): " +
                 ", ".join(f"{n}={c}" for n, c in differs.items()))
    # C4: the complete view is a witness-free function Phi(rho, Y) of the block Y whose
    # coordinates each absorb one fresh coin block (masks, rho1/rho2, pads, blinders).
    phi_ok = 0
    for t in range(trials):
        rho = random_rho(t % 4)
        w = w1 if t % 2 == 0 else w2
        v, _, _ = run(inst, w, random_coins(), rho)
        phi_ok += simulate(inst, rho, extract_Y(v)) == v
    # diagonal blocks of the triangular coin->Y map: pad evaluation at S is invertible
    pad_inv = all(len(set(S)) == T_Q and rank(F, pad_matrix(L, S)) == T_Q
                  for S in (random.sample(range(len(DOMAIN)), T_Q) for _ in range(50))
                  for L in (N_W + N_MASK, 4))
    lines.append(f"C4 view == Phi(rho, Y) with witness-free Phi: {phi_ok}/{trials}; "
                 f"pad blocks full rank (t x t) at 50 random distinct nonzero query sets: {pad_inv}")
    lines.append(f"C1 completeness (two satisfying witnesses, incl. zero/one challenge patterns): {comp}/{trials}")
    lines.append(f"C2 witness-swap gives identical complete view: {swaps}/{trials}")
    lines.append(f"C2 swap is invertible (swap back returns the original coins): {inverse}/{trials}")
    oc, ov, degs = c3_inner_masks()
    lines.append(f"C3 inner masks agree with Mz on the cube: {oc}; value offset c*a_k(a_k+1): {ov}; "
                 f"round degrees with inner masks on X_k: {degs} (needs outer mask degree >= max)")
    print("\n".join(lines))


if __name__ == "__main__":
    main()
