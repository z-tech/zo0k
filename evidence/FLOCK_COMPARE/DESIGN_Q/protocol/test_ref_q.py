#!/usr/bin/env python3
"""Tests of the PROTOCOL_Q reference (ref_q.py).   Run:  python3 -I -B test_ref_q.py   (about 4 minutes)

T1  honest proofs verify (two shapes; pad rule 1 and pad rule 2 at later levels; Fiat-Shamir with Merkle and proof-of-work)
T2  false witnesses are rejected (the prover algorithm is run unchanged on a non-satisfying witness)
T3  every tampered message is rejected
T4  zero-knowledge smoke tests with FIXED verifier randomness (honest verifier):
    a. the simulator's transcript is accepted;
    b. rank test: with (rho1, rho2, rho_sq) fixed, the map  coins -> revealed core vector Y  is affine over K and
       has full row rank, for two different witnesses; with (T, U, z_sq) being translations of the three fixed coins,
       Y is then uniform for both witnesses, hence equally distributed;
    c. negative controls: with a mask switched off, or the level-0 pads frozen, the rank drops.
T5  the verifier's factored form of the link kernel (256 K-tensors) equals the dense kernel
These are tests of the algebra at toy sizes, not proofs.
"""
import copy, os, random, sys, time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ref_q as R

T0 = time.time()
RESULTS = []


def report(name, ok, extra=""):
    RESULTS.append((name, ok))
    print("[%7.1fs] %-58s %s %s" % (time.time() - T0, name, "PASS" if ok else "FAIL", extra))
    sys.stdout.flush()


def fs_prove(P, circ, zb, seed, **kw):
    return R.prove(P, circ, zb, R.FS(), coins=R.Coins(random.Random(seed)), salt_rng=random.Random(seed + 1), **kw)


# ------------------------------------------------------------------------------------------ T1
PA = R.Params(KS=2, CB=2, LB=1, NB=2, mus=(1, 2), tq=3, t2=3)       # level 1 uses pad rule 1, level 2 pad rule 2
PB = R.Params(KS=3, CB=3, LB=2, NB=1, mus=(2,), tq=4, t2=4)         # 4 lanes, 8-point skip domain, two levels
print(PA.describe())
print(PB.describe())
circA, circB = R.Circuit(PA, seed=1), R.Circuit(PB, seed=2)
zA, zB = circA.gen_witness(11), circB.gen_witness(12)
assert circA.satisfied(zA) and circB.satisfied(zB)
prA = fs_prove(PA, circA, zA, 100)
report("T1 honest proof verifies (shape A)", R.verify(PA, circA, prA, R.FS())[0])
prB = fs_prove(PB, circB, zB, 200)
report("T1 honest proof verifies (shape B)", R.verify(PB, circB, prB, R.FS())[0])
report("T1 proof for circuit A rejected under another circuit", not R.verify(PA, R.Circuit(PA, seed=9), prA, R.FS())[0])
report("T1 proof rejected under another statement seed", not R.verify(PA, circA, prA, R.FS(seed=b"other"))[0])

# ------------------------------------------------------------------------------------------ T5
# The link kernel as a sum of 256 K-tensors at Frobenius-conjugate points (INTERFACES 5.1) equals the kernel
# the reference builds with byte tables of the F2-linear maps Lambda_iota.
def t5(P, circ):
    rng = random.Random(55)
    f = lambda n: [rng.getrandbits(128) for _ in range(n)]
    pub = dict(r=R.zc_point(P, f(P.L - P.NPIN)), z=f(1)[0], rho=f(P.L), lam=f(1)[0], T=f(1)[0], U=f(1)[0], alpha=f(1)[0],
               beta=f(1)[0], rL=f(P.L2), eta=f(1)[0], mu=f(1)[0], zsq=f(1)[0], etap=f(1)[0], run_zc=f(1)[0], run_lc=f(1)[0])
    k0, _, _, aux = R.hlc(P, circ, pub)
    tens = [0] * (4 << (P.CB + P.NB))
    for lam, x in ((aux["lamC"], aux["xC"]), (aux["lamAB"], aux["xAB"])):
        for k in range(128):
            e = R.eqtab([R.finv(c, k) for c in x])
            for idx in range(len(tens)):
                tens[idx] ^= R.gmul(lam[k], e[idx])
    ok = True
    for k in range(3):
        for i in range(P.nblk):
            for c in range(1 << P.CB):
                row, lane = R.cell_pos(P, c, i, k)
                ok = ok and k0[row][lane] == tens[c + (i << P.CB) + (k << (P.CB + P.NB))]
    return ok


report("T5 link kernel = 256 conjugate K-tensors (shape A)", t5(PA, circA))
report("T5 link kernel = 256 conjugate K-tensors (shape B)", t5(PB, circB))

# ------------------------------------------------------------------------------------------ T2
def false_witnesses(P, circ, z):
    JB = P.JB
    out = []
    w = copy.deepcopy(z)                          # flip the output of one AND row
    tid = next(t for t in circ.order[::-1] if circ.kind[t] == "and")
    w[1][tid] ^= 1
    out.append(("flip one AND output", w))
    w = copy.deepcopy(z)                          # flip an input without recomputing what depends on it
    used = set(c for t in range(3 * JB) if circ.kind[t] in ("and", "xor") for c in circ.A[t] + circ.B[t])
    tid = next(t for t in circ.order if circ.kind[t] == "input" and t in used)
    for i in range(len(w)):
        w[i][tid] ^= 1
    out.append(("flip a used input bit only", w))
    w = circ.gen_witness(11, zero_triples=(0,))    # all-zero triple: every product row holds, only the pin is violated
    out.append(("all-zero triple (constant pin)", w))
    w = copy.deepcopy(z)
    tid = next(t for t in circ.order if circ.kind[t] == "zero")
    w[0][tid] = 1
    out.append(("non-zero bit in a zero row", w))
    return out


for name, w in false_witnesses(PA, circA, zA):
    assert not circA.satisfied(w)
    pr = fs_prove(PA, circA, w, 300, check=False)
    ok, why = R.verify(PA, circA, pr, R.FS())
    report("T2 false witness rejected: " + name, not ok, "(%s)" % why)

# ------------------------------------------------------------------------------------------ T3
def tampers(P, pr):
    """(name, mutator) list; each mutator edits a deep copy of the proof in place."""
    flip = lambda x: x ^ 1
    fb = lambda b: bytes([b[0] ^ 1]) + b[1:]
    out = []

    def add(name, fn):
        out.append((name, fn))
    add("root of O_0", lambda p: p.__setitem__("root0", fb(p["root0"])))
    for i in (0, len(pr["skip"]) - 1):
        add("skip message [%d]" % i, lambda p, i=i: p["skip"].__setitem__(i, flip(p["skip"][i])))
    for j in (0, P.L // 2, P.L - 1):
        for e in range(3):
            add("zero-check round %d coefficient %d" % (j + 1, e), lambda p, j=j, e=e: p["zc"].__setitem__(j, tuple(flip(x) if t == e else x for t, x in enumerate(p["zc"][j]))))
    add("T", lambda p: p.__setitem__("TU", (flip(p["TU"][0]), p["TU"][1])))
    add("U", lambda p: p.__setitem__("TU", (p["TU"][0], flip(p["TU"][1]))))
    for j in (0, P.L2 - 1):
        for e in range(2):
            add("lincheck round %d coefficient %d" % (j + 1, e), lambda p, j=j, e=e: p["lc"].__setitem__(j, tuple(flip(x) if t == e else x for t, x in enumerate(p["lc"][j]))))
    add("root of W2", lambda p: p.__setitem__("rootW2", fb(p["rootW2"])))
    add("z_sq", lambda p: p.__setitem__("zsq", flip(p["zsq"])))
    for s in range(P.S):
        for j in range(P.levels[s].mu):
            for e in range(2):
                add("fold (%d,%d) coefficient %d" % (s, j + 1, e), lambda p, s=s, j=j, e=e: p["folds"][s].__setitem__(j, tuple(flip(x) if t == e else x for t, x in enumerate(p["folds"][s][j]))))
    for s in range(P.S - 1):
        add("root of O_%d" % (s + 1), lambda p, s=s: p["roots"].__setitem__(s, fb(p["roots"][s])))
    for s in range(P.S):
        add("proof-of-work nonce %d" % s, lambda p, s=s: p["pow"].__setitem__(s, fb(p["pow"][s])))
    add("root of G_a", lambda p: p.__setitem__("rootGa", fb(p["rootGa"])))
    add("root of G2", lambda p: p.__setitem__("rootG2", fb(p["rootG2"])))
    add("mu'", lambda p: p.__setitem__("mup", flip(p["mup"])))
    for i in (0, P.NS - 1):
        add("u_a[%d]" % i, lambda p, i=i: p["ua"].__setitem__(i, flip(p["ua"][i])))
    for i in (0, P.o_link, P.o_link + 5, P.o_masks, P.K2 - 1):
        add("u2[%d]" % i, lambda p, i=i: p["u2"].__setitem__(i, flip(p["u2"][i])))

    def edit_open(p, key, s, part):
        d = p["open"][key] if s is None else p["open"][key][s]
        q = sorted(d)[0]
        row, salt, path = d[q]
        if part == "cell":
            row = [flip(row[0])] + row[1:]
        elif part == "salt":
            salt = fb(salt)
        elif part == "path":
            path = [fb(path[0])] + path[1:]
        d[q] = (row, salt, path)
    for s in range(P.S):
        for part in ("cell", "salt", "path"):
            add("opening of O_%d: %s" % (s, part), lambda p, s=s, part=part: edit_open(p, "O", s, part))
    for key in ("Ga", "W2", "G2"):
        for part in ("cell", "salt", "path"):
            add("opening of %s: %s" % (key, part), lambda p, key=key, part=part: edit_open(p, key, None, part))

    def drop(p):
        d = p["open"]["O"][0]
        del d[sorted(d)[0]]
    add("missing opened row of O_0", drop)

    def swap(p):
        d = p["open"]["O"][0]
        q = sorted(d)[0]
        d[(q + 1) % P.levels[0].n if (q + 1) % P.levels[0].n not in d else (q + 2) % P.levels[0].n] = d.pop(q)
    add("opened row of O_0 moved to another position", swap)
    add("truncated u_a", lambda p: p["ua"].pop())
    add("non-field cell in u2", lambda p: p["u2"].__setitem__(1, 1 << 130))
    return out


bad = []
tl = tampers(PA, prA)
for name, fn in tl:
    p = copy.deepcopy(prA)
    fn(p)
    ok, why = R.verify(PA, circA, p, R.FS())
    if ok:
        bad.append(name)
report("T3 all %d tampered proofs rejected" % len(tl), not bad, ("accepted: %r" % bad) if bad else "")
report("T3 untouched copy still verifies", R.verify(PA, circA, copy.deepcopy(prA), R.FS())[0])

# ------------------------------------------------------------------------------------------ T4
PZ = R.Params(KS=2, CB=2, LB=1, NB=1, mus=(1,), tq=3, t2=3)
print(PZ.describe())
circZ = R.Circuit(PZ, seed=3)
w1, w2 = circZ.gen_witness(21), circZ.gen_witness(22)
assert w1 != w2 and circZ.satisfied(w1) and circZ.satisfied(w2)
R.MEMO_ON = True

# verifier randomness: taken from one Fiat-Shamir run, then held fixed
log = []
R.prove(PZ, circZ, w1, R.FS(log=log), coins=R.Coins(random.Random(5)), salt_rng=random.Random(6), merkle=False)
CH = list(log)
CTX = dict(P=PZ, circ=circZ, CH=CH)


def run_fixed(w, coin_list=None, seed=None, dead=()):
    coins = R.Coins(rng=random.Random(seed), replay=coin_list)
    pr = R.prove(CTX["P"], CTX["circ"], w, R.Fixed(CTX["CH"]), coins=coins, merkle=False, check=False, dead=dead)
    return pr, coins


pr1, c1 = run_fixed(w1, seed=31)
report("T4 honest proof accepted with fixed challenges (w1)", R.verify(PZ, circZ, pr1, R.Fixed(CH), merkle=False)[0])
pr2, c2 = run_fixed(w2, seed=32)
report("T4 honest proof accepted with fixed challenges (w2)", R.verify(PZ, circZ, pr2, R.Fixed(CH), merkle=False)[0])
sim = R.simulate(PZ, circZ, CH, random.Random(77))
report("T4a simulated transcript accepted (no witness used)", R.verify(PZ, circZ, sim, R.Fixed(CH), merkle=False)[0])
n1, y1 = R.core_vector(PZ, pr1)
ns, ys = R.core_vector(PZ, sim)
report("T4a simulated and real views have the same shape", n1 == ns, "(%d core cells)" % len(n1))


def rank(rows):
    """rank over GF(2^128) of a list of rows (lists of field elements)"""
    rows = [list(r) for r in rows]
    ncol = len(rows[0]) if rows else 0
    rk = 0
    for col in range(ncol):
        piv = next((i for i in range(rk, len(rows)) if rows[i][col]), None)
        if piv is None:
            continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        inv = R.ginv(rows[rk][col])
        prow = [(j, R.gmul(inv, v)) for j, v in enumerate(rows[rk]) if v and j >= col]
        for i in range(len(rows)):
            if i != rk and rows[i][col]:
                f = rows[i][col]
                ri = rows[i]
                for j, v in prow:
                    ri[j] ^= R.gmul(f, v)
        rk += 1
        if rk == len(rows):
            break
    return rk


FIXED_COINS = ("rho12", "rho_sq")
FIXED_VIEW = ("TU", "zsq")


def jacobian(w, base_coins, dead=(), frozen=()):
    """columns: free coins; rows: core cells other than T, U, z_sq.  Returns (matrix as list of rows, info)."""
    pr0, cs = run_fixed(w, coin_list=base_coins, dead=dead)
    names, y0 = R.core_vector(CTX["P"], pr0)
    keep = [i for i, (nm, _) in enumerate(names) if nm not in FIXED_VIEW]
    free = [i for i, (nm, _) in enumerate(cs.names) if nm not in FIXED_COINS and nm not in frozen]
    cols = []
    for i in free:
        c = list(base_coins)
        c[i] ^= 1
        _, y = R.core_vector(CTX["P"], run_fixed(w, coin_list=c, dead=dead)[0])
        cols.append([y[t] ^ y0[t] for t in keep])
    # affinity over K: a random K-combination of perturbations moves Y by the same combination of columns
    rng = random.Random(99)
    aff = True
    for _ in range(3):
        c = list(base_coins)
        exp = [0] * len(keep)
        for idx in rng.sample(range(len(free)), 12):
            a = rng.getrandbits(128)
            c[free[idx]] ^= a
            exp = [e ^ R.gmul(a, v) for e, v in zip(exp, cols[idx])]
        _, y = R.core_vector(CTX["P"], run_fixed(w, coin_list=c, dead=dead)[0])
        aff = aff and [y[t] ^ y0[t] for t in keep] == exp
    # (T, U, z_sq) are translations of (rho1, rho2, rho_sq)
    tr = True
    for nm, j, view, vj in (("rho12", 0, "TU", 0), ("rho12", 1, "TU", 1), ("rho_sq", 0, "zsq", 0)):
        c = list(base_coins)
        a = rng.getrandbits(128)
        c[cs.names.index((nm, j))] ^= a
        _, y = R.core_vector(CTX["P"], run_fixed(w, coin_list=c, dead=dead)[0])
        tr = tr and (y[names.index((view, vj))] ^ y0[names.index((view, vj))] == a)
    mat = [[cols[c][t] for c in range(len(cols))] for t in range(len(keep))]
    return mat, dict(rows=len(keep), cols=len(free), affine=aff, translations=tr)


base1, base2 = list(c1.vals), list(c2.vals)
for label, w, base in (("w1", w1, base1), ("w2", w2, base2)):
    mat, info = jacobian(w, base)
    rk = rank(mat)
    report("T4b %s: coins -> view is affine over K" % label, info["affine"])
    report("T4b %s: (T, U, z_sq) are translations of (rho1, rho2, rho_sq)" % label, info["translations"])
    report("T4b %s: full row rank" % label, rk == info["rows"], "(rank %d, %d view cells, %d free coins)" % (rk, info["rows"], info["cols"]))
# same coins, different witness: the views differ (the witness does enter), so the rank test is not vacuous
_, ya = R.core_vector(PZ, run_fixed(w1, coin_list=base1)[0])
_, yb = R.core_vector(PZ, run_fixed(w2, coin_list=base1)[0])
report("T4b the view depends on the witness for fixed coins", ya != yb)

for dead in ("skip", "zc", "lc", "fold"):
    mat, info = jacobian(w1, base1, dead=(dead,))
    rk = rank(mat)
    report("T4c control: mask '%s' off -> rank drops" % dead, rk < info["rows"], "(rank %d of %d)" % (rk, info["rows"]))
mat, info = jacobian(w1, base1, frozen=("pad0",))
rk = rank(mat)
report("T4c control: level-0 pads frozen -> rank drops", rk < info["rows"], "(rank %d of %d)" % (rk, info["rows"]))
mat, info = jacobian(w1, base1, frozen=("g2",))
rk = rank(mat)
report("T4c control: terminal blinder g2 frozen -> rank drops", rk < info["rows"], "(rank %d of %d)" % (rk, info["rows"]))

# a second shape in which level 1 uses pad rule 1 (pads directly above a body 3 * 2^x) as well
PY = R.Params(KS=2, CB=2, LB=1, NB=2, mus=(1,), tq=3, t2=3)
print(PY.describe())
circY = R.Circuit(PY, seed=4)
wy = circY.gen_witness(23)
log = []
R.prove(PY, circY, wy, R.FS(log=log), coins=R.Coins(random.Random(7)), salt_rng=random.Random(8), merkle=False)
CTX = dict(P=PY, circ=circY, CH=list(log))
pry, cy = run_fixed(wy, seed=41)
report("T4 shape Y: honest proof accepted with fixed challenges", R.verify(PY, circY, pry, R.Fixed(CTX["CH"]), merkle=False)[0])
report("T4a shape Y: simulated transcript accepted", R.verify(PY, circY, R.simulate(PY, circY, CTX["CH"], random.Random(78)), R.Fixed(CTX["CH"]), merkle=False)[0])
mat, info = jacobian(wy, list(cy.vals))
rk = rank(mat)
report("T4b shape Y: affine, translations", info["affine"] and info["translations"])
report("T4b shape Y: full row rank", rk == info["rows"], "(rank %d, %d view cells, %d free coins)" % (rk, info["rows"], info["cols"]))
mat, info = jacobian(wy, list(cy.vals), frozen=("pad1",))
rk = rank(mat)
report("T4c shape Y control: level-1 pads frozen -> rank drops", rk < info["rows"], "(rank %d of %d)" % (rk, info["rows"]))

print()
nfail = sum(1 for _, ok in RESULTS if not ok)
print("%d tests, %d failed, %.0f s" % (len(RESULTS), nfail, time.time() - T0))
sys.exit(1 if nfail else 0)
