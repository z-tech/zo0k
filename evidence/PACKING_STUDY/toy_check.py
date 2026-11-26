"""PACKING_STUDY toy check over GF(2^4) (packing degree 4 = 2 packed variables, 8 packed cells = 32 bits).
Exhaustive or seeded-random checks of the algebraic claims the study marks as DERIVED. [COMP]: never a proof.

  T1 ring-switch decomposition (Flock App. B.2 Eq. 5; Binius64 Blueprint Sec. 4.8 step 2)
  T2 tensor batching target s_rs = <pi, t_rs> with t_rs(g) = Lambda_r''(eq(r_hi, g)) (Binius64 Sec. 4.8 steps 3-4)
  T3 s_rs(V) = sum_j eq(r'', j) * transpose(V)_j for arbitrary V (why an RS pad must be bit-certified)
  T4 attack: committing U and a separate 'transpose' X (no bit certification) lets a FALSE claim pass every r''
  T5 conjugate evaluations: pi~(Frob^-j(r_hi)) = sum_i beta_i Frob^-j(s_i)  (trace-dual responses from Flock's s)
  T6 trace-dual linking: z~(r) = sum_k D_k Frob^k(Y_k); masked responses e_k = Frob^-k(D_k) Y_k + sigma_k satisfy
     horner(e) = z~(r) + horner(sigma)   (Lean: Bizook.Packing K04/K05/K07 in general form)
  T7 binding kernel sum_k eta_k Frob^-k(D_k) eq(Frob^-k(r_hi), g) = Phi(eq(r_hi, g)) with Phi F2-linear
  T8 masked responses e have a witness-independent (uniform) law
  T9 univariate-skip mask eq(r,x) V_S(Y) g(Y): the transmitted values on Lambda have a witness-independent law
Run: python3 -I -B evidence/PACKING_STUDY/toy_check.py > evidence/PACKING_STUDY/toy_check.out
"""
import itertools
import random

MOD, E = 0b10011, 4          # GF(16) = F2[x]/(x^4 + x + 1)
Q = 1 << E


def mul(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        b >>= 1
        a <<= 1
        if a & Q:
            a ^= MOD
    return r


def pw(a, n):
    r = 1
    for _ in range(n):
        r = mul(r, a)
    return r


def frob(a, k):                      # a^(2^k), k taken mod E (negative k = inverse Frobenius)
    for _ in range(k % E):
        a = mul(a, a)
    return a


def tr(a):
    return a ^ frob(a, 1) ^ frob(a, 2) ^ frob(a, 3)


BETA = [1 << i for i in range(E)]                                  # polynomial basis
DUAL = [next(d for d in range(Q) if all(tr(mul(BETA[i], d)) == (i == j) for i in range(E))) for j in range(E)]
assert all(tr(mul(BETA[i], DUAL[j])) == (i == j) for i in range(E) for j in range(E))


def coord(x, j):                     # j-th F2 coordinate w.r.t. BETA, via the trace-dual basis
    return tr(mul(x, DUAL[j]))


def eq(r, g):                        # r, g tuples; char 2: 1 - r = 1 + r
    out = 1
    for rk, gk in zip(r, g):
        out = mul(out, rk if gk else 1 ^ rk)
    return out


def bits(n, w):
    return tuple((n >> k) & 1 for k in range(w))


NHI, NLO = 3, 2                       # 8 cells, 4 bits per cell
CELLS = [bits(n, NHI) for n in range(1 << NHI)]
LOS = [bits(n, NLO) for n in range(1 << NLO)]


def pack(z):                         # z[g][i] in {0,1}
    return [sum_xor(mul(BETA[i], z[g][i]) for i in range(E)) for g in range(len(CELLS))]


def sum_xor(it):
    s = 0
    for v in it:
        s ^= v
    return s


def mle_bits(z, r_hi, r_lo):
    return sum_xor(mul(mul(eq(r_hi, CELLS[g]), eq(r_lo, LOS[i])), z[g][i]) for g in range(len(CELLS))
                   for i in range(E))


def mle_cells(pi, c):
    return sum_xor(mul(eq(c, CELLS[g]), pi[g]) for g in range(len(CELLS)))


def s_hat(z, r_hi):
    return [sum_xor(mul(eq(r_hi, CELLS[g]), z[g][i]) for g in range(len(CELLS))) for i in range(E)]


def lam(r2, x):                      # Lambda_r''(x) = sum_j eq(r'', j) coord_j(x)
    return sum_xor(mul(eq(r2, LOS[j]), coord(x, j)) for j in range(E))


def s_rs(r2, v):
    return sum_xor(mul(BETA[i], lam(r2, v[i])) for i in range(E))


def transpose(v):
    return [sum_xor(mul(BETA[i], coord(v[i], j)) for i in range(E)) for j in range(E)]


def horner(v):
    return sum_xor(frob(v[k], k) for k in range(E))


rng = random.Random(20261121)
ok = {}


def rand_z():
    return [[rng.randrange(2) for _ in range(E)] for _ in CELLS]


trials = 200
t1 = t2 = t5 = t6 = t7 = True
for _ in range(trials):
    z = rand_z()
    pi = pack(z)
    r_hi = tuple(rng.randrange(Q) for _ in range(NHI))
    r_lo = tuple(rng.randrange(Q) for _ in range(NLO))
    r2 = tuple(rng.randrange(Q) for _ in range(NLO))
    s = s_hat(z, r_hi)
    v = mle_bits(z, r_hi, r_lo)
    t1 &= v == sum_xor(mul(eq(r_lo, LOS[i]), s[i]) for i in range(E))
    t2 &= s_rs(r2, s) == sum_xor(mul(lam(r2, eq(r_hi, CELLS[g])), pi[g]) for g in range(len(CELLS)))
    Y = [mle_cells(pi, tuple(frob(c, -j) for c in r_hi)) for j in range(E)]
    t5 &= all(Y[j] == sum_xor(mul(BETA[i], frob(s[i], -j)) for i in range(E)) for j in range(E))
    D = [sum_xor(mul(eq(r_lo, LOS[i]), frob(DUAL[i], k)) for i in range(E)) for k in range(E)]
    t6a = v == sum_xor(mul(D[k], frob(Y[k], k)) for k in range(E))
    sigma = [rng.randrange(Q) for _ in range(E)]
    e = [mul(frob(D[k], -k), Y[k]) ^ sigma[k] for k in range(E)]
    t6 &= t6a and horner(e) == v ^ horner(sigma)
    eta = [rng.randrange(Q) for _ in range(E)]
    for g in range(len(CELLS)):
        lhs = sum_xor(mul(mul(eta[k], frob(D[k], -k)), eq(tuple(frob(c, -k) for c in r_hi), CELLS[g]))
                      for k in range(E))
        x = eq(r_hi, CELLS[g])
        rhs = sum_xor(mul(eta[k], frob(mul(D[k], x), -k)) for k in range(E))
        t7 &= lhs == rhs
    # F2-linearity of Phi(x) = sum_k eta_k Frob^-k(D_k x)
    phi = lambda x: sum_xor(mul(eta[k], frob(mul(D[k], x), -k)) for k in range(E))
    t7 &= all(phi(a ^ b) == phi(a) ^ phi(b) for a in range(Q) for b in range(Q))
ok["T1 ring-switch decomposition"] = t1
ok["T2 tensor batching target"] = t2
ok["T5 conjugate evaluations from s_hat"] = t5
ok["T6 trace-dual linking + masked Horner"] = t6
ok["T7 binding kernel is an F2-linear image of eq"] = t7

# T3: s_rs(V) = sum_j eq(r'', j) transpose(V)_j, exhaustive over r'' for random V
t3 = True
for _ in range(50):
    V = [rng.randrange(Q) for _ in range(E)]
    VT = transpose(V)
    for r2 in itertools.product(range(Q), repeat=NLO):
        t3 &= s_rs(r2, V) == sum_xor(mul(eq(r2, LOS[j]), VT[j]) for j in range(E))
ok["T3 s_rs(V) = <eq(r''), transpose(V)>"] = t3

# T4: attack on an RS pad whose transpose is committed separately (not bit-certified)
z = rand_z()
pi = pack(z)
r_hi = tuple(rng.randrange(Q) for _ in range(NHI))
r_lo = tuple(rng.randrange(Q) for _ in range(NLO))
s = s_hat(z, r_hi)
w = [eq(r_lo, LOS[i]) for i in range(E)]
t_true = sum_xor(mul(w[i], s[i]) for i in range(E))
t_false = t_true ^ 1                                  # a FALSE evaluation claim
# choose Delta with <w, Delta> = t_false + t_true (one K-linear equation in 4 unknowns)
i0 = next(i for i in range(E) if w[i])
inv = next(x for x in range(1, Q) if mul(x, w[i0]) == 1)
Delta = [0] * E
Delta[i0] = mul(t_false ^ t_true, inv)
U = [rng.randrange(Q) for _ in range(E)]              # honest-looking pad
X = transpose([U[i] ^ Delta[i] for i in range(E)])    # committed 'transpose' cells, chosen by the cheater
s_sent = [s[i] ^ Delta[i] ^ U[i] for i in range(E)]   # masked message
passes = 0
for r2 in itertools.product(range(Q), repeat=NLO):
    c1 = t_false == sum_xor(mul(w[i], s_sent[i] ^ U[i]) for i in range(E))
    lhs = sum_xor(mul(lam(r2, eq(r_hi, CELLS[g])), pi[g]) for g in range(len(CELLS)))
    c2 = lhs == s_rs(r2, s_sent) ^ sum_xor(mul(eq(r2, LOS[j]), X[j]) for j in range(E))
    passes += c1 and c2
ok["T4 uncertified RS-pad transpose admits a false claim (passes %d/%d r'')" % (passes, Q ** NLO)] = \
    passes == Q ** NLO

# T8: law of e = Frob^-k(D_k) Y_k + sigma_k over uniform sigma is the same for two witnesses (exhaustive sigma)
r_hi = tuple(rng.randrange(Q) for _ in range(NHI))
r_lo = tuple(rng.randrange(Q) for _ in range(NLO))
D = [sum_xor(mul(eq(r_lo, LOS[i]), frob(DUAL[i], k)) for i in range(E)) for k in range(E)]
laws = []
for _ in range(2):
    zz = rand_z()
    pp = pack(zz)
    Y = [mle_cells(pp, tuple(frob(c, -j) for c in r_hi)) for j in range(E)]
    law = {}
    for sigma in itertools.product(range(Q), repeat=E):
        e = tuple(mul(frob(D[k], -k), Y[k]) ^ sigma[k] for k in range(E))
        law[e] = law.get(e, 0) + 1
    laws.append(law)
ok["T8 masked trace-dual responses: witness-independent law"] = laws[0] == laws[1]

# T9: univariate-skip mask. S = span{1, x} (|S| = 4), Lambda = S + x^2. Honest P = V_S * P0, deg P0 <= 2.
S = [0, 1, 2, 3]
LAMBDA = [s ^ 4 for s in S]


def vs(y):
    out = 1
    for s0 in S:
        out = mul(out, y ^ s0)
    return out


def poly(c, y):
    return sum_xor(mul(c[i], pw(y, i)) for i in range(len(c)))


laws = []
eps = rng.randrange(1, Q)
for _ in range(2):
    P0 = [rng.randrange(Q) for _ in range(3)]
    law = {}
    for gco in itertools.product(range(Q), repeat=3):
        msg = tuple(mul(vs(y), mul(eps, poly(P0, y)) ^ poly(gco, y)) for y in LAMBDA)
        law[msg] = law.get(msg, 0) + 1
    laws.append(law)
ok["T9 skip-round mask V_S*g (3 coins): witness-independent law on Lambda (support %d of %d)"
   % (len(laws[0]), Q ** 4)] = laws[0] == laws[1]

for name, val in ok.items():
    print("%-90s %s" % (name, "PASS" if val else "FAIL"))
print("ALL PASS" if all(ok.values()) else "SOME CHECK FAILED")
