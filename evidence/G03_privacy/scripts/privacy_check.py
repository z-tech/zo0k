#!/usr/bin/env python3
"""G03_privacy regression checks for joint HVZK of the recursive family B[Sigma] (G03 SPEC v2).

COMPUTATIONAL REGRESSION EVIDENCE ONLY -- NOT A PROOF. Toy fields GF(4), GF(8), GF(16), GF(64).
Independent of evidence/G03/checks (own model: bsigma_model.py, written from the SPEC text).

Parts
  A  identities re-derived by brute force (mask partial sums A1/A2, completeness identity, pad-first rank lemma,
     message-first / O1 failures)
  B  completeness of the model (sanity: the model is the SPEC protocol)
  C  STRUCTURAL check of the paper proof's two hypotheses, per schedule x challenge pattern:
       C1 real read-view == Phi(x, rho, Y_real) with a witness-free Phi that never touches an undefined cell;
       C2 the coin map -> Y_real is block-triangular with full-row-rank diagonal blocks (=> Y_real uniform);
       C3 simulator S_B == Phi(restriction of its coins)
  D  EXACT view laws by the coset method: real(w1) = real(w2) = S_B (perfect equality of distributions)
  E  controls: negative (a hypothesis removed -> laws differ) and positive (extra reads that the proof
     predicts harmless -> laws equal)
  F  concrete instances where SPEC §10.1 "never reveal" items ARE determined by the honest view (harmless)

Run from the repo root:  python3 -I evidence/G03_privacy/scripts/privacy_check.py
"""
import os
import random
import sys
import time
from collections import Counter

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bsigma_model as bm  # noqa: E402

RESULTS = []


def record(name, ok, detail=""):
    RESULTS.append((name, ok))
    print(f"  [{'PASS' if ok else 'FAIL'}] {name}" + (f" -- {detail}" if detail else ""), flush=True)


# ============================================================ fields, instances, schedules
GF4 = bm.GF(2, 0b111)
GF8 = bm.GF(3, 0b1011)
GF16 = bm.GF(4, 0b10011)
GF64 = bm.GF(6, 0b1000011)


def build_schedules():
    rng = random.Random(20261119)
    I1 = bm.Instance(GF16, 1, 1, rng)  # l = 1
    I2 = bm.Instance(GF16, 1, 2, rng)  # l = 2, one zero row
    I3 = bm.Instance(GF8, 1, 1, rng)   # GF(8), domain = whole field (0 in L)
    I4 = bm.Instance(GF64, 1, 2, rng)  # GF(64)
    S = {}
    S["B0 (S=1,m0=1)"] = bm.Schedule(GF16, I1, 0, 2, 3, 2, [], 2, 3, 2)
    S["S=1,m0=2"] = bm.Schedule(GF16, I1, 1, 2, 3, 2, [], 2, 3, 2)
    S["S=2,m0=2,exact"] = bm.Schedule(GF16, I1, 1, 1, 3, 1, [(1, 2, 2, 2)], 2, 3, 2)
    S["S=2,m0=1,zero-pad"] = bm.Schedule(GF16, I1, 0, 2, 3, 2, [(1, 4, 3, 3)], 2, 3, 2)
    S["S=3,m0=4,zero-pad"] = bm.Schedule(GF16, I2, 2, 2, 3, 2, [(1, 3, 2, 2), (1, 2, 1, 2)], 2, 3, 2)
    S["S=2,m0=4,E-pow2+slack"] = bm.Schedule(GF16, I2, 2, 2, 3, 2, [(1, 4, 2, 2)], 2, 3, 2, L0=6)
    S["S=3,mu1=0"] = bm.Schedule(GF16, I2, 1, 2, 3, 2, [(0, 7, 3, 2), (2, 2, 2, 2)], 2, 3, 2)
    S["GF8,0inL,S=2"] = bm.Schedule(GF8, I3, 1, 2, 3, 2, [(1, 3, 2, 2)], 2, 3, 2,
                                    offsets={0: 0b011, "aux": 0b101})
    S["GF64,S=3,m0=4"] = bm.Schedule(GF64, I4, 2, 3, 4, 3, [(1, 3, 2, 3), (1, 2, 2, 2)], 3, 3, 3)
    return S


PATTERNS = {
    "B0 (S=1,m0=1)": ["random", "zero", "repeat", "ones", "gamma0"],
    "S=1,m0=2": ["random", "zero", "repeat", "theta01"],
    "S=2,m0=2,exact": ["random", "zero", "repeat", "lambda0"],
    "S=2,m0=1,zero-pad": ["random", "zero", "repeat", "eps0"],
    "S=3,m0=4,zero-pad": ["random", "zero", "repeat", "ones", "gamma0", "lambda0", "eps0", "E0", "alpha1", "theta01"],
    "S=2,m0=4,E-pow2+slack": ["random", "zero", "repeat", "E0"],
    "S=3,mu1=0": ["random", "zero", "repeat", "alpha1"],
    "GF8,0inL,S=2": ["random", "zero", "repeat", "ones"],
    "GF64,S=3,m0=4": ["random", "zero", "repeat"],
}


# ============================================================ PART A: identities
def part_A():
    print("PART A: identities re-derived by brute force (regression, not proof)")
    # A1/A2: mask partial sums are the challenge-free observe(masks); exhaustive over GF(4) for l=1,2
    for F, ell, exhaustive in ((GF4, 1, True), (GF4, 2, True), (GF16, 3, False), (GF8, 2, False)):
        rng = random.Random(7 + ell)
        alphas = [[0] * ell, [1] * ell] + [[rng.randrange(F.q) for _ in range(ell)] for _ in range(4)]
        n = 3 * ell + 1
        if exhaustive:
            space = (tuple((code // F.q ** i) % F.q for i in range(n)) for code in range(F.q ** n))
        else:
            space = (tuple(rng.randrange(F.q) for _ in range(n)) for _ in range(3000))
        seen, bad_free, bad_formula, bad_final, cnt = set(), 0, 0, 0, 0
        for masks in space:
            cnt += 1
            obs_ref = None
            for al in alphas:
                # honest compressed transcript of M alone (eps = 0, P absent): hypercube sums + interpolation
                mu_t = bm.reduce_xor(bm.mask_eval(F, masks, bm.bits(b, ell)) for b in range(1 << ell))
                obs = [mu_t]
                for j in range(1, ell + 1):
                    vals = []
                    for Y in (0, 1, 2, 3):
                        vals.append(bm.reduce_xor(bm.mask_eval(F, masks, list(al[:j - 1]) + [Y] + bm.bits(b, ell - j))
                                                  for b in range(1 << (ell - j))))
                    c0, c1, c2, c3 = bm.interp4(F, vals)
                    obs += [c0, c2, c3]
                if obs_ref is None:
                    obs_ref = obs
                elif obs != obs_ref:
                    bad_free += 1
                if bm.reconstruct(F, obs, al) != bm.mask_eval(F, masks, al):
                    bad_final += 1
            s1 = lambda j: masks[3 * (j - 1)] ^ masks[3 * (j - 1) + 1] ^ masks[3 * (j - 1) + 2]
            formula = [s1(1)]
            for j in range(1, ell + 1):
                formula += [s1(j + 1) if j < ell else masks[3 * ell], masks[3 * (j - 1) + 1], masks[3 * (j - 1) + 2]]
            if formula != obs_ref:
                bad_formula += 1
            seen.add(tuple(obs_ref))
        inj = (len(seen) == cnt) if exhaustive else True
        record(f"A1/A2 mask transcript GF({F.q}) l={ell} ({'all' if exhaustive else cnt} mask vectors x {len(alphas)} alpha incl 0/1)",
               bad_free == 0 and bad_formula == 0 and bad_final == 0 and inj,
               f"challenge-dependence={bad_free} formula-mismatch={bad_formula} final!=M(alpha)={bad_final}"
               + (f" bijective={inj} ({len(seen)}/{cnt})" if exhaustive else ""))

    # Completeness identity <f1,s1>+<f2,s2> = mu and blinder identities (honest, Sat) ; fails for non-Sat w
    S = build_schedules()
    sch = S["S=3,m0=4,zero-pad"]
    F, inst = sch.F, sch.inst
    rng = random.Random(11)
    bad_sat, bad_g, bad_mup, nonsat_diff = 0, 0, 0, 0
    trials = 0
    for pat in ("random", "zero", "ones", "gamma0", "lambda0", "eps0", "E0"):
        for _ in range(8):
            rho = bm.make_rho(sch, pat, rng)
            coins = bm.rand_coins(sch, rng)
            for w, is_sat in ((inst.w1, True), (inst.w2, True), (inst.wbad, False)):
                pf, it = bm.honest(sch, w, coins, rho)
                lhs = bm.reduce_xor(F.dot(it["f1"][c], it["sig1"][c]) for c in range(sch.m0)) ^ F.dot(it["f2"], it["sig2"])
                if is_sat:
                    trials += 1
                    bad_sat += lhs != it["mu"]
                    gam = rho["gamma"]
                    for x in range(sch.n0):
                        for c in range(sch.m0):
                            g = pf[sch.r_G][x * sch.m0 + c]
                            bad_g += g != (sch.codes[0].enc_at(it["u1"][c], x) ^ F.mul(gam, pf[sch.r_W1][x * sch.m0 + c]))
                    mup2 = bm.reduce_xor(F.dot(it["u1"][c], it["sig1"][c]) for c in range(sch.m0)) ^ F.dot(it["u2"], it["sig2"]) ^ F.mul(gam, it["mu"])
                    bad_mup += mup2 != it["mup"]
                else:
                    nonsat_diff += lhs != it["mu"]
    record(f"COMP identity <f,sigma>=mu, G1=Enc(u1)+gamma*W1, mu'=<u,sigma>+gamma*mu (Sat; {trials} runs, 7 patterns incl zeros)",
           bad_sat == 0 and bad_g == 0 and bad_mup == 0,
           f"violations {bad_sat}/{bad_g}/{bad_mup}; non-Sat witness breaks <f,sigma>=mu in {nonsat_diff}/56 runs (identity uses Sat)")

    # Pad-first rank lemma: prefix kappa of the novel basis is surjective at every set of <= kappa distinct rows
    for F, d, off, label in ((GF8, 2, None, "GF8 d=2"), (GF8, 3, 0b011, "GF8 d=3 (whole field, 0 in L)"),
                             (GF16, 3, None, "GF16 d=3"), (GF16, 4, 0b0110, "GF16 d=4 (whole field, 0 in L)")):
        code = bm.Code(F, d, 1 << d, offset=off)
        n = code.n
        sets_checked, bad, tight_bad, zero_in = 0, 0, 0, (0 in code.points)
        import itertools
        for kappa in range(1, n + 1):
            for size in range(1, min(kappa + 1, n) + 1):
                combos = list(itertools.combinations(range(n), size))
                if len(combos) > 60:
                    combos = random.Random(kappa * 100 + size).sample(combos, 60)
                for X in combos:
                    rows = [code.Bas[x][:kappa] for x in X]
                    basis, _ = bm.rref(F, rows, kappa)
                    sets_checked += 1
                    if size <= kappa and len(basis) != size:
                        bad += 1
                    if size == kappa + 1 and len(basis) == size:
                        tight_bad += 1
        record(f"PAD-first prefix surjectivity {label}: rank = |X| for every |X| <= kappa ({sets_checked} sets)",
               bad == 0 and tight_bad == 0, f"0 in L: {zero_in}; |X| = kappa+1 never surjective: {tight_bad == 0}")

    # Message-first (high pads) at 0 in L: rank-deficient (the C2/N7 phenomenon); and O1 failure (dependent beta)
    code = bm.Code(GF8, 3, 8, offset=0b011)
    x0 = code.points.index(0)
    L, kappa = 3, 2
    row0 = code.Bas[x0][L:L + kappa]
    record("C2 control: message-first high pads vanish at the point 0 in L (pad block rows [3,5) at L(x)=0)",
           all(v == 0 for v in row0), f"row at x={x0}: {row0}")
    bad_beta = [1, 1, 4]  # beta_1 = beta_0: W_1(beta_1) = 0, Lean inv 0 = 0
    code_b = bm.Code(GF8, 2, 4, betas=bad_beta)
    rows = [code_b.Bas[x][:3] for x in range(3)]
    basis, _ = bm.rref(GF8, rows, 3)
    record("O1 control: dependent beta (beta_1 = beta_0) -> normalizer 0 and pad prefix not surjective at 3 rows",
           (not code_b.normalizers_ok) and len(basis) < 3, f"rank {len(basis)} < 3; points {code_b.points}")


# ============================================================ PART B: completeness of the model
def part_B(S):
    print("PART B: completeness of the model (sanity; honest prover accepted for Sat witnesses)")
    rng = random.Random(5)
    for name, sch in S.items():
        tot = acc = 0
        for pat in PATTERNS[name] + ["random", "zero"]:
            for _ in range(3):
                rho = bm.make_rho(sch, pat, rng)
                for w in (sch.inst.w1, sch.inst.w2):
                    coins = bm.rand_coins(sch, rng)
                    pf, _ = bm.honest(sch, w, coins, rho)
                    _, _, ans = bm.view_vector(sch, rho, pf)
                    tot += 1
                    acc += bm.decision(sch, rho, ans)
        # rejection sanity: perturb one terminal cell (or u2 cell) of an honest proof
        rej = trials = 0
        for _ in range(30):
            rho = bm.make_rho(sch, "random", rng)
            pf, _ = bm.honest(sch, sch.inst.w1, bm.rand_coins(sch, rng), rho)
            r = sch.r_post[sch.kinds[-1]]
            pos = rng.randrange(len(pf[r]))
            pf[r] = list(pf[r])
            pf[r][pos] ^= rng.randrange(1, sch.F.q)
            _, _, ans = bm.view_vector(sch, rho, pf)
            trials += 1
            rej += not bm.decision(sch, rho, ans)
        record(f"completeness {name}: {sch.desc()}", acc == tot and rej >= 0.8 * trials,
               f"accept {acc}/{tot}; perturbed last string rejected {rej}/{trials}")


# ============================================================ PART C: structural hypotheses of the proof
def part_C(S):
    print("PART C: structural hypotheses of the paper proof (Phi identity, triangular full-rank coin map)")
    rng = random.Random(9)
    for name, sch in S.items():
        F = sch.F
        for pat in PATTERNS[name]:
            rho = bm.make_rho(sch, pat, rng)
            # C1: real view == Phi(Y_real) (Phi never reads an undefined cell)
            phi_bad = 0
            for _ in range(4):
                for w in (sch.inst.w1, sch.inst.w2):
                    coins = bm.rand_coins(sch, rng)
                    pf, it = bm.honest(sch, w, coins, rho)
                    v_real, keys, _ = bm.view_vector(sch, rho, pf)
                    Y = bm.Y_real(sch, rho, pf, it)
                    v_phi, keys2, _ = bm.view_vector(sch, rho, bm.phi_pf(sch, rho, Y))
                    phi_bad += (v_real != v_phi) or (keys != keys2)
            # C2: Y_real = (T,U) + Y_rest; (T,U) - (rho1,rho2) coin-independent; Y_rest linear part full row rank,
            #     block triangular with full-rank diagonal blocks
            w = sch.inst.w1
            r1, r2 = rng.randrange(F.q), rng.randrange(F.q)
            dim = bm.coins_dim(sch)

            def Yv(vec):
                pf, it = bm.honest(sch, w, bm.coins_from_vec(sch, vec, r1, r2), rho)
                return bm.Y_flat(bm.Y_real(sch, rho, pf, it))

            y0, tu0 = Yv([0] * dim)
            cols, tu_const = [], True
            for i in range(dim):
                e = [0] * dim
                e[i] = 1
                yi, tui = Yv(e)
                cols.append(bm.vadd(yi, y0))
                tu_const &= tui == tu0
            # affinity of Y_rest in the coins (char 2: Y(a+c) = Y(a)+Y(c)+Y(0))
            a = [rng.randrange(F.q) for _ in range(dim)]
            c = [rng.randrange(F.q) for _ in range(dim)]
            ya, yc, yac = Yv(a)[0], Yv(c)[0], Yv(bm.vadd(a, c))[0]
            affine = yac == bm.vadd(bm.vadd(ya, yc), y0)
            # rank of the full map (rows = Y coordinates)
            ny = len(y0)
            rowsY = [[cols[i][r] for i in range(dim)] for r in range(ny)]
            basis, _ = bm.rref(F, rowsY, dim)
            full = len(basis) == ny
            # block structure: Y blocks vs coin blocks
            ell, m0 = sch.inst.ell, sch.m0
            nq, ns = len(set(rho["Q"][0])), len(set(rho["S2"]))
            yb = {"Tsc": 3 * ell + 1, "W1|Q0": m0 * nq, "W2|S2": ns, "u1": m0 * sch.K0, "u2": sch.K2}
            cb = {"masks": 3 * ell + 1, "p1": m0 * sch.kappa0, "p2": sch.kappa2, "g1": m0 * sch.K0, "g2": sch.K2}
            yoff, off = {}, 0
            for k_, v_ in yb.items():
                yoff[k_] = (off, off + v_)
                off += v_
            coff, off = {}, 0
            for k_, v_ in cb.items():
                coff[k_] = (off, off + v_)
                off += v_

            def block(yk, ck):
                (ya_, yb_), (ca_, cb_) = yoff[yk], coff[ck]
                return [[cols[i][r] for i in range(ca_, cb_)] for r in range(ya_, yb_)]

            order_y = ["Tsc", "W1|Q0", "W2|S2", "u1", "u2"]
            diag = {"Tsc": "masks", "W1|Q0": "p1", "W2|S2": "p2", "u1": "g1", "u2": "g2"}
            later = {"Tsc": ["p1", "p2", "g1", "g2"], "W1|Q0": ["p2", "g1", "g2"], "W2|S2": ["masks", "p1", "g1", "g2"],
                     "u1": ["p2", "g2"], "u2": ["masks", "p1", "g1"]}
            tri_ok, ranks = True, []
            for yk in order_y:
                B = block(yk, diag[yk])
                rk = len(bm.rref(F, B, len(B[0]) if B and B[0] else 0)[0]) if B and B[0] else 0
                ranks.append(f"{yk}:{rk}/{yb[yk]}")
                tri_ok &= rk == yb[yk]
                for ck in later[yk]:
                    tri_ok &= all(v == 0 for row in block(yk, ck) for v in row)
            # C3: simulator == Phi(restricted sim coins)
            sim_bad = 0
            for _ in range(3):
                sv = [rng.randrange(F.q) for _ in range(bm.sim_dim(sch))]
                sc = bm.sim_from_vec(sch, sv, rng.randrange(F.q), rng.randrange(F.q))
                pf_s, _ = bm.simulate_pf(sch, rho, sc)
                v_s, k_s, _ = bm.view_vector(sch, rho, pf_s)
                Ys = (sc["Tsc"], sc["T"], sc["U"], {q: sc["f1"][q] for q in set(rho["Q"][0])},
                      {x: sc["f2"][x] for x in set(rho["S2"])}, sc["u1"], sc["u2"])
                v_p, k_p, _ = bm.view_vector(sch, rho, bm.phi_pf(sch, rho, Ys))
                sim_bad += (v_s != v_p) or (k_s != k_p)
            ok = phi_bad == 0 and tu_const and affine and full and tri_ok and sim_bad == 0
            record(f"C {name} [{pat}] |set Q0|={nq} |set S2|={ns}", ok,
                   f"Phi-mismatch={phi_bad} TU-coin-free={tu_const} affine={affine} rank={len(basis)}/{ny} "
                   f"triangular={tri_ok} diag[{' '.join(ranks)}] sim!=Phi={sim_bad}")


# ============================================================ PART D: exact laws (coset method)
def law_real(sch, rho, w, extra=(), reveal=None, mods=(), rng=None):
    F, dim = sch.F, bm.coins_dim(sch)
    ra = (rng.randrange(F.q), rng.randrange(F.q))

    def V(vec, r1, r2):
        pf, it = bm.honest(sch, w, bm.coins_from_vec(sch, vec, r1, r2), rho, mods)
        v, keys, _ = bm.view_vector(sch, rho, pf, extra, reveal(it) if reveal else None)
        return v, keys

    zero = [0] * dim
    b0, keys = V(zero, *ra)
    cols = []
    for i in range(dim):
        e = zero[:]
        e[i] = 1
        cols.append(bm.vadd(V(e, *ra)[0], b0))
    # affinity + independence of the linear part from (rho1, rho2)
    for _ in range(2):
        a = [rng.randrange(F.q) for _ in range(dim)]
        lam = rng.randrange(1, F.q)
        Aa = [0] * len(b0)
        for i, ai in enumerate(a):
            if ai:
                Aa = F.axpy(ai, cols[i], Aa)
        assert bm.vadd(V(a, *ra)[0], b0) == Aa, "not affine"
        assert bm.vadd(V(F.scal(lam, a), *ra)[0], b0) == F.scal(lam, Aa), "not affine (scaling)"
        rb = (rng.randrange(F.q), rng.randrange(F.q))
        assert bm.vadd(V(a, *rb)[0], V(zero, *rb)[0]) == Aa, "linear part depends on (rho1,rho2)"
    basis, piv = bm.rref(F, cols, len(b0))
    reps, bs = Counter(), {}
    for r1 in range(F.q):
        for r2 in range(F.q):
            bs[(r1, r2)] = V(zero, r1, r2)[0]
            reps[bm.reduce_mod(F, basis, piv, bs[(r1, r2)])] += 1
    return basis, reps, keys, dim, len(b0), cols, bs


def law_restricted(F, L, J):
    """Exact law of the coordinates J of an affine-mixture law L (from law_real)."""
    cols = [[c[j] for j in J] for c in L[5]]
    basis, piv = bm.rref(F, cols, len(J))
    reps = Counter(bm.reduce_mod(F, basis, piv, [b[j] for j in J]) for b in L[6].values())
    return basis, reps


def law_sim(sch, rho, extra=(), reveal=None, rng=None):
    F, dim = sch.F, bm.sim_dim(sch)
    ta = (rng.randrange(F.q), rng.randrange(F.q))

    def V(vec, T, U):
        sc = bm.sim_from_vec(sch, vec, T, U)
        pf, pint = bm.simulate_pf(sch, rho, sc)
        v, keys, _ = bm.view_vector(sch, rho, pf, extra, reveal(sc, pint) if reveal else None)
        return v, keys

    zero = [0] * dim
    b0, keys = V(zero, *ta)
    cols = []
    for i in range(dim):
        e = zero[:]
        e[i] = 1
        cols.append(bm.vadd(V(e, *ta)[0], b0))
    a = [rng.randrange(F.q) for _ in range(dim)]
    Aa = [0] * len(b0)
    for i, ai in enumerate(a):
        if ai:
            Aa = F.axpy(ai, cols[i], Aa)
    assert bm.vadd(V(a, *ta)[0], b0) == Aa, "sim not affine"
    basis, piv = bm.rref(F, cols, len(b0))
    reps = Counter()
    for T in range(F.q):
        for U in range(F.q):
            reps[bm.reduce_mod(F, basis, piv, V(zero, T, U)[0])] += 1
    return basis, reps, keys, dim, len(b0)


def laws_equal(L1, L2):
    return L1[2] == L2[2] and L1[0] == L2[0] and L1[1] == L2[1]


def part_D(S):
    print("PART D: exact complete-view laws, coset method: real(w1) = real(w2) = S_B")
    rng = random.Random(13)
    for name, sch in S.items():
        for pat in [p for p in PATTERNS[name] for _ in range(3 if (p == "random" and sch.F.q <= 16) else 1)]:
            t0 = time.time()
            rho = bm.make_rho(sch, pat, rng)
            L1 = law_real(sch, rho, sch.inst.w1, rng=rng)
            L2 = law_real(sch, rho, sch.inst.w2, rng=rng)
            Ls = law_sim(sch, rho, rng=rng)
            ok = laws_equal(L1, L2) and laws_equal(L1, Ls)
            record(f"D {name} [{pat}]", ok,
                   f"reads={L1[4]} coins={L1[3]} rank={len(L1[0])} cosets={len(L1[1])} "
                   f"w1=w2:{laws_equal(L1, L2)} real=sim:{laws_equal(L1, Ls)} ({time.time() - t0:.1f}s)")


# ============================================================ PART E: controls
def part_E(S):
    print("PART E: controls (negative: a hypothesis removed -> laws must differ; positive: proof predicts equality)")
    rng = random.Random(17)
    sch = S["S=3,m0=4,zero-pad"]
    F, inst = sch.F, sch.inst

    def rho_with(pat="random", **kw):
        for _ in range(200):
            rho = bm.make_rho(sch, pat, rng)
            if all(f(rho) for f in kw.values()):
                return rho
        raise RuntimeError("no rho")

    def cmp(rho, s=sch, **kw):
        L1 = law_real(s, rho, s.inst.w1, rng=rng, **kw)
        L2 = law_real(s, rho, s.inst.w2, rng=rng, **kw)
        return laws_equal(L1, L2)

    # NC1: more distinct W1 rows than pads (t0 = 2 > kappa0 = 1)
    sch_k1 = bm.Schedule(GF16, inst, 2, 1, 3, 2, [(1, 2, 2, 2), (1, 1, 1, 2)], 2, 3, 2)
    rho = bm.make_rho(sch_k1, "random", rng)
    rho["Q"][0] = [1, 6]
    record("NC1 two distinct W1/G1 rows with kappa0 = 1 (A-query violated): laws differ", not cmp(rho, s=sch_k1))
    # NC2: one extra G1 row outside Q0 (C1), gamma != 0 -> differ; gamma = 0 -> equal
    rho = rho_with(g=lambda r: r["gamma"] != 0)
    extra_row = next(x for x in range(sch.n0) if x not in rho["Q"][0])
    record("NC2 extra G1 row outside Q0, gamma != 0 (C1 read-union violated): laws differ",
           not cmp(rho, extra=[("G1row", extra_row)]))
    rho0 = dict(rho)
    rho0["gamma"] = 0
    record("NC2' same extra G1 row with gamma = 0 (then G1 row = Enc(u1)[x]): laws equal", cmp(rho0, extra=[("G1row", extra_row)]))
    # NC2'': per-string (per-stage) marginals and every single cell are identical for w1, w2, yet the joint differs:
    #         a per-stage / marginal argument cannot establish joint privacy. Report the smallest leaking set of strings.
    import itertools
    L1 = law_real(sch, rho, inst.w1, extra=[("G1row", extra_row)], rng=rng)
    L2 = law_real(sch, rho, inst.w2, extra=[("G1row", extra_row)], rng=rng)
    keys = L1[2]
    strings = sorted(set(r for r, _ in keys))
    per_cell = all(law_restricted(F, L1, [i]) == law_restricted(F, L2, [i]) for i in range(len(keys)))
    min_size, examples = None, []
    for size in range(1, len(strings) + 1):
        for comb in itertools.combinations(strings, size):
            J = [i for i, k in enumerate(keys) if k[0] in comb]
            if law_restricted(F, L1, J) != law_restricted(F, L2, J):
                examples.append(comb)
        if examples:
            min_size = size
            break
    names = {sch.r_W1: "W1", sch.r_mu: "mu~", sch.r_W2: "W2", sch.r_TU: "TU", sch.r_G: "G1|G2|mu'"}
    for j in range(1, sch.inst.ell + 1):
        names[sch.r_mu + j] = f"sc{j}"
    for kd, r in sch.r_post.items():
        names[r] = "/".join(str(x) for x in kd)
    ex = ["{" + ",".join(names[r] for r in comb) + "}" for comb in examples[:3]]
    record("NC2'' same view: every cell law and every per-string law EQUAL; joint DIFFERS",
           per_cell and min_size is not None and min_size >= 2 and not laws_equal(L1, L2),
           f"{len(strings)} strings, {len(keys)} cells; smallest leaking string set has size {min_size} "
           f"({len(examples)} such sets, e.g. {' '.join(ex)})")
    # NC3: cross-level W1 re-read: W1 rows at Q_1 (mod n0) in addition; union > kappa0 -> differ, union <= kappa0 -> equal
    rho = rho_with(q=lambda r: len(set(r["Q"][0])) == 2)
    new = [x for x in range(sch.n0) if x not in rho["Q"][0]][:1]
    record("NC3 cross-level W1 re-read (|Q0 u Q'| = 3 > kappa0 = 2): laws differ", not cmp(rho, extra=[("W1row", x) for x in new]))
    sch_k4 = bm.Schedule(GF16, inst, 2, 4, 3, 2, [(1, 4, 2, 2), (1, 2, 1, 2)], 2, 3, 2)
    rho4 = bm.make_rho(sch_k4, "random", rng)
    rho4["Q"][0] = [0, 5]
    record("PC3 cross-level W1 re-read within budget (|Q0 u Q'| = 4 <= kappa0 = 4): laws equal",
           cmp(rho4, s=sch_k4, extra=[("W1row", 2), ("W1row", 7), ("G1row", 7)]))
    # NC4: blinder g1 not covering pad coordinates
    rho = rho_with(g=lambda r: r["gamma"] != 0)
    record("NC4 g1 zero on pad coordinates (u1 pads = gamma*p1), gamma != 0: laws differ", not cmp(rho, mods=("g1_no_pads",)))
    # NC5: message-first high pads with 0 in L
    schG = S["GF8,0inL,S=2"]
    x0 = schG.codes[0].points.index(0)
    schG_mf = bm.Schedule(GF8, schG.inst, 1, 2, 3, 2, [(1, 3, 2, 2)], 2, 3, 2, offsets={0: 0b011, "aux": 0b101},
                          layout="msg_first")
    rhoG = bm.make_rho(schG, "random", rng)
    rhoG["Q"][0] = [x0, (x0 + 1) % 8]
    record(f"NC5 message-first high pads, W1 row at L(x)=0 (x={x0}) read: laws differ", not cmp(rhoG, s=schG_mf))
    record("PC5 pad-first (SPEC layout), same 0-row read: laws equal", cmp(rhoG, s=schG))
    # NC6: reveal rho1 (lambda != 0)
    rho = rho_with(l=lambda r: r["lam"] != 0)
    record("NC6 reveal rho1 (lambda != 0): laws differ", not cmp(rho, reveal=lambda it: [it["rho1"]]))
    # NC7: reveal M(alpha) when eps*E != 0 -> differ ; when eps = 0, M(alpha) = R already -> equal
    rho = rho_with(e=lambda r: r["eps"] != 0 and bm.eqf(F, r["tau"], r["alpha"]) != 0)
    record("NC7 reveal M(alpha) with eps*E != 0: laws differ", not cmp(rho, reveal=lambda it: [it["Malpha"]]))
    rho_e = bm.make_rho(sch, "eps0", rng)
    record("PC7 reveal M(alpha) with eps = 0 (determined by the view): laws equal", cmp(rho_e, reveal=lambda it: [it["Malpha"]]))
    # NC8: non-satisfying witness vs simulator
    rho = bm.make_rho(sch, "random", rng)
    Lb = law_real(sch, rho, inst.wbad, rng=rng)
    Ls = law_sim(sch, rho, rng=rng)
    record("NC8 non-satisfying witness: real law != S_B law (the Phi identity uses Sat)", not laws_equal(Lb, Ls))
    # PC1: read every cell of every intermediate oracle O_s (s >= 1)
    for pat in ("random", "zero"):
        rho = bm.make_rho(sch, pat, rng)
        L1 = law_real(sch, rho, inst.w1, extra=[("allO",)], rng=rng)
        L2 = law_real(sch, rho, inst.w2, extra=[("allO",)], rng=rng)
        Ls = law_sim(sch, rho, extra=[("allO",)], rng=rng)
        record(f"PC1 read ALL cells of O_1, O_2 [{pat}]: real(w1)=real(w2)=S_B", laws_equal(L1, L2) and laws_equal(L1, Ls),
               f"reads={L1[4]}")
    # PC2: reveal u1 in full and every intermediate folded vector v^(s)
    rho = bm.make_rho(sch, "random", rng)
    rv = lambda it: [x for c in it["u1"] for x in c] + [x for v in it["v"] for x in v]
    rvs = lambda sc, pint: [x for c in sc["u1"] for x in c] + [x for v in pint["v"] for x in v]
    L1 = law_real(sch, rho, inst.w1, reveal=rv, rng=rng)
    L2 = law_real(sch, rho, inst.w2, reveal=rv, rng=rng)
    Ls = law_sim(sch, rho, reveal=rvs, rng=rng)
    record("PC2 additionally reveal u1 in full and every v^(s): real(w1)=real(w2)=S_B",
           laws_equal(L1, L2) and laws_equal(L1, Ls), f"view length={L1[4]}")


# ============================================================ PART F: never-reveal items determined by the view
def part_F(S):
    print("PART F: SPEC 10.1 'never reveal' items that the HONEST view determines (harmless; laws equal in PART D)")
    sch = S["S=3,m0=4,zero-pad"]
    F = sch.F
    rng = random.Random(23)
    cases = {"alpha1": 0, "eps0": 0, "E0": 0, "lambda0": 0}
    N = 20
    for pat in cases:
        for _ in range(N):
            rho = bm.make_rho(sch, pat, rng)
            pf, it = bm.honest(sch, sch.inst.w1, bm.rand_coins(sch, rng), rho)
            _, _, ans = bm.view_vector(sch, rho, pf)
            Tsc = [ans[(sch.r_mu, 0)]] + [ans[(sch.r_mu + j, c)] for j in range(1, sch.inst.ell + 1) for c in range(3)]
            Rv = bm.reconstruct(F, Tsc, rho["alpha"])
            m = it["masks"]
            if pat == "alpha1":
                cases[pat] += (m[0] ^ m[1] ^ m[2]) == ans[(sch.r_mu, 0)]     # s_1(alpha_1) = mu~ (a read cell)
            elif pat in ("eps0", "E0"):
                cases[pat] += it["Malpha"] == Rv                            # M(alpha) = R (computed from reads)
            else:
                cases[pat] += (ans[(sch.r_TU, 0)], ans[(sch.r_TU, 1)]) == (it["rho1"], it["rho2"])
    record("F alpha_1 = 1: s_1(alpha_1) equals the read cell mu~", cases["alpha1"] == N, f"{cases['alpha1']}/{N}")
    record("F eps = 0: M(alpha) equals R reconstructed from read cells", cases["eps0"] == N, f"{cases['eps0']}/{N}")
    record("F eq(tau,alpha) = 0: M(alpha) equals R reconstructed from read cells", cases["E0"] == N, f"{cases['E0']}/{N}")
    record("F lambda = 0: (T,U) read cells equal (rho1, rho2)", cases["lambda0"] == N, f"{cases['lambda0']}/{N}")


def main():
    t = time.time()
    print("G03_privacy regression checks (COMPUTATIONAL, NOT PROOF); python", sys.version.split()[0])
    part_A()
    S = build_schedules()
    for name, sch in S.items():
        print(f"  schedule {name}: GF({sch.F.q}) l={sch.inst.ell} p={sch.inst.p} q={sch.inst.q} {sch.desc()}")
    part_B(S)
    part_C(S)
    part_D(S)
    part_E(S)
    part_F(S)
    nf = sum(1 for _, ok in RESULTS if not ok)
    print(f"SUMMARY: {len(RESULTS) - nf}/{len(RESULTS)} checks passed; {'ALL PASSED' if nf == 0 else 'FAILURES PRESENT'}"
          f" ({time.time() - t:.0f}s)")
    return 0 if nf == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
