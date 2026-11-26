#!/usr/bin/env python3
"""Independent privacy checks for the small-mask design (evidence/G03_smallmask/DESIGN.md sect. 2-3).

Run from the repo root:  python3 -I evidence/G03_smallmask_review/scripts/sm_privacy_check.py
Stdlib only, deterministic (seeded).  EXACT LINEAR ALGEBRA ON TOY FIELDS: REGRESSION EVIDENCE, NOT A PROOF.

Parts
  A  fold-mask algebra by brute force: SM1 (sum zero, symbolic in the coins => every coin value), SM2 closed form,
     SM3 observation matrix (challenge-independent, bijective, equals DESIGN's table), hidden constant only in c1;
     contrast: unconstrained s_1 does not sum to zero; Zook sum-of-univariates fold mask is rank-deficient in char 2
  B  completeness: every verifier identity holds as an identity of affine forms (full protocol incl. front end)
  C  exact joint law: real(w1) = real(w2) = simulator, complete view (front end + every level + terminal),
     2 layouts x 7 schedules x 10 challenge patterns, GF(16) and GF(64)
  D  proof structure: core vector Y block-triangular in DESIGN's coin order with full-rank diagonal blocks;
     SM3 diagonal blocks challenge-independent; view = Psi(Y_real) as identities (Step 2)
  E  controls: 12 negative (each removed protection leaks), 4 positive (harmless additions), non-Sat witness
  F  marginal-versus-joint: a one-extra-row deviation with every per-string marginal witness-independent but a
     witness-dependent joint law (per-stage reasoning cannot certify the design); smallest leaking string set
"""
import itertools
import os
import random
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from smr_lib import GF, NovelBasis, Reg, independent_betas, rank  # noqa: E402
from sm_model import (Instance, Schedule, build_codes, draw_challenges, distinct_Q, real_run, sim_run,  # noqa: E402
                      law_of, laws_equal, REAL_NL, SIM_NL, fold_mask_eval, mask_coin_names, plan,
                      vandermonde_inverse, interpolate)

RESULTS = []


def report(tag, ok, text):
    RESULTS.append(ok)
    print("  [%s] %s %s" % ("PASS" if ok else "FAIL", tag, text))
    sys.stdout.flush()


# ============================================================================================ Part A
def part_A():
    print("PART A: fold-mask algebra (brute-force hypercube sums; symbolic in the coins)")
    rng = random.Random(101)
    for e in (4, 8):
        F = GF(e)
        ok_sm1, ok_sm2, ok_sm3, ok_c, ok_tab = True, True, True, True, True
        for mu in range(1, 7):
            reg = Reg(F)
            idx = {nm: reg.coin(nm) for nm in mask_coin_names(mu)}
            cprime = reg.coin("c")
            reg.close()
            mc = {nm: reg.var(i) for nm, i in idx.items()}
            # SM1: sum over the cube is the zero FORM (=> zero for every coin value, honest or malicious)
            tot = reg.zero()
            for r in range(1 << mu):
                tot = reg.add(tot, fold_mask_eval(reg, F, mc, [(r >> i) & 1 for i in range(mu)]))
            ok_sm1 &= not any(tot)
            # SM2/SM3 at many challenge vectors including 0/1
            mats = set()
            pts = [0, 1, 2]
            inv3 = vandermonde_inverse(F, pts)
            chal_list = [[0] * mu, [1] * mu] + [[rng.randrange(F.q) for _ in range(mu)] for _ in range(10)] + \
                        [[rng.randrange(2) for _ in range(mu)] for _ in range(4)]
            for theta in chal_list:
                obs = []
                for j in range(1, mu + 1):
                    vals = []
                    for Y in pts:
                        acc = reg.zero()
                        for r in range(1 << (mu - j)):
                            X = list(theta[: j - 1]) + [Y] + [(r >> i) & 1 for i in range(mu - j)]
                            f = fold_mask_eval(reg, F, mc, X)
                            pr = 1
                            for xx in X:
                                pr = F.mul(pr, xx)
                            f = reg.axpy(f, pr, reg.var(cprime))      # hidden constant c * X_1...X_mu
                            acc = reg.add(acc, f)
                        vals.append(acc)
                    c0, c1, c2 = interpolate(reg, F, inv3, vals)
                    # hidden constant appears only in c1 (coefficient prod_{i<j} theta_i)
                    pr = 1
                    for th in theta[: j - 1]:
                        pr = F.mul(pr, th)
                    ok_c &= c0[cprime] == 0 and c2[cprime] == 0 and c1[cprime] == pr
                    # SM2 closed form: s_j(Y) + Y R_{j-1} + [j<mu] s_{j+1}(1) + [j=mu] tail
                    R = reg.zero()
                    for i in range(1, j):
                        si = reg.zero()
                        th = theta[i - 1]
                        if i == 1:
                            si = reg.scale(F.mul(th, th) ^ th, mc["m1"])
                        else:
                            si = reg.add(reg.scale(th, mc["m%d1" % i]), reg.scale(F.mul(th, th), mc["m%d2" % i]))
                        suf = 1
                        for l_ in range(i + 1, j):
                            suf = F.mul(suf, theta[l_ - 1])
                        R = reg.axpy(R, suf, si)
                    if j == 1:
                        sj0, sj1, sj2 = reg.zero(), mc["m1"], mc["m1"]
                    else:
                        sj0, sj1, sj2 = reg.zero(), mc["m%d1" % j], mc["m%d2" % j]
                    nxt = reg.add(mc["m%d1" % (j + 1)], mc["m%d2" % (j + 1)]) if j < mu else mc["tail"]
                    exp_c0 = reg.add(sj0, nxt)
                    exp_c1 = reg.add(sj1, R)
                    exp_c1 = reg.axpy(exp_c1, pr, reg.var(cprime))
                    exp_c2 = sj2
                    ok_sm2 &= c0 == exp_c0 and c1 == exp_c1 and c2 == exp_c2
                    obs += [c0, c2]
                coin_ids = [idx[nm] for nm in mask_coin_names(mu)]
                M = tuple(tuple(f[i] for i in coin_ids) for f in obs)
                mats.add(M)
                ok_sm3 &= rank(F, [list(r) for r in M]) == 2 * mu
                # DESIGN's table: c0_j = m_{j+1,1}+m_{j+1,2} (j<mu), tail (j=mu); c2_1 = m1, c2_j = m_{j,2}
                for j in range(1, mu + 1):
                    c0, c2 = obs[2 * (j - 1)], obs[2 * (j - 1) + 1]
                    want0 = reg.add(mc["m%d1" % (j + 1)], mc["m%d2" % (j + 1)]) if j < mu else mc["tail"]
                    want2 = mc["m1"] if j == 1 else mc["m%d2" % j]
                    ok_tab &= [c0[i] for i in coin_ids] == [want0[i] for i in coin_ids] and \
                        [c2[i] for i in coin_ids] == [want2[i] for i in coin_ids]
            ok_sm3 &= len(mats) == 1
        report("A1", ok_sm1, "GF(2^%d): SM1 sum_b M(b) is the zero form for mu = 1..6 (every coin value)" % e)
        report("A2", ok_sm2, "GF(2^%d): SM2 brute-force partial sums = closed form, mu = 1..6, 16 challenge vectors "
               "incl. all-0, all-1, binary" % e)
        report("A3", ok_sm3, "GF(2^%d): SM3 coins -> (c0,c2) matrix identical for all 16 challenge vectors and of "
               "rank 2mu" % e)
        report("A4", ok_tab, "GF(2^%d): SM3 matrix equals DESIGN sect. 2 table" % e)
        report("A5", ok_c, "GF(2^%d): hidden constant c*X1...Xmu enters only c1 (coefficient prod_{i<j} theta_i)" % e)
    # contrast 1: unconstrained s_1 (two coins) does not sum to zero -> the constraint s_1(1)=0 is what SM1 needs
    F = GF(8)
    reg = Reg(F)
    a1, a2, tl = reg.coin("a1"), reg.coin("a2"), reg.coin("tail")
    reg.close()
    tot = reg.zero()
    for r in range(4):
        X = [(r >> i) & 1 for i in range(2)]
        f = reg.var(tl)
        suf = X[1]
        f = reg.axpy(f, F.mul(X[0], suf), reg.var(a1))
        f = reg.axpy(f, F.mul(F.mul(X[0], X[0]), suf), reg.var(a2))
        tot = reg.add(tot, f)
    report("A6", tot[a1] == 1 and tot[a2] == 1 and tot[tl] == 0,
           "contrast: unconstrained s_1 = a1 Y + a2 Y^2 gives sum = a1 + a2 = s_1(1) != 0 (needs mu~ and eps)")
    # contrast 2: Zook-style sum-of-univariates degree-2 mask in char 2 is rank-deficient on (c0,c2)
    mu = 4
    reg = Reg(F)
    cid = {(j, k): reg.coin("z%d%d" % (j, k)) for j in range(1, mu + 1) for k in range(3)}
    reg.close()
    theta = [rng.randrange(F.q) for _ in range(mu)]
    inv3 = vandermonde_inverse(F, [0, 1, 2])
    obs = []
    for j in range(1, mu + 1):
        vals = []
        for Y in (0, 1, 2):
            acc = reg.zero()
            for r in range(1 << (mu - j)):
                X = list(theta[: j - 1]) + [Y] + [(r >> i) & 1 for i in range(mu - j)]
                f = reg.zero()
                for jj in range(1, mu + 1):
                    x = X[jj - 1]
                    for k in range(3):
                        f = reg.axpy(f, F.pw(x, k), reg.var(cid[(jj, k)]))
                acc = reg.add(acc, f)
            vals.append(acc)
        c0, c1, c2 = interpolate(reg, F, inv3, vals)
        obs += [c0[:-1], c2[:-1]]
    rk = rank(F, obs)
    report("A7", rk < 2 * mu, "contrast: Zook sum-of-univariates mask (char 2, mu=4): rank of (c0,c2) observation = "
           "%d < %d (G02 obstruction reproduced for the fold sumcheck)" % (rk, 2 * mu))


# ============================================================================================ schedules
def schedules(e):
    """(name, p, q, Schedule-builder(layout)) ; d <= e-1 for affine codes; W2 uses the linear domain (0 in L)."""
    L = []

    def mk(levels, kap2, t2, d2):
        return lambda layout: Schedule([dict(x) for x in levels], kap2=kap2, t2=t2, d2=d2, affine2=False, layout=layout)
    L.append(("S=2 mu=(1,1)", 1, 3, mk([dict(mu=1, kap=2, t=2, d=3, B0=4), dict(mu=1, kap=2, t=2, d=3)], 2, 2, e)))
    L.append(("S=2 mu=(2,1)", 1, 3, mk([dict(mu=2, kap=2, t=2, d=3, B0=2), dict(mu=1, kap=1, t=1, d=3)], 2, 2, e)))
    L.append(("S=3 mu=(1,1,1)", 1, 3, mk([dict(mu=1, kap=2, t=2, d=3, B0=4), dict(mu=1, kap=2, t=2, d=3),
                                          dict(mu=1, kap=1, t=1, d=3)], 2, 2, e)))
    L.append(("S=2 mu=(2,1) kap>t", 1, 3, mk([dict(mu=2, kap=2, t=1, d=3, B0=2), dict(mu=1, kap=1, t=1, d=2)], 3, 2, e)))
    L.append(("S=2 mu=(3,1) 8 columns", 1, 3, mk([dict(mu=3, kap=2, t=2, d=3, B0=1), dict(mu=1, kap=1, t=1, d=2)], 2, 2, e)))
    L.append(("S=2 mu=(2,1) l=3 (q=7)", 1, 7, mk([dict(mu=2, kap=2, t=2, d=3, B0=4), dict(mu=1, kap=2, t=2, d=3)], 2, 2, e)))
    big = dict(d=4, affine=(e >= 5))          # mu_s = 0 levels hold a whole column; GF(16) only has a linear d=4
    L.append(("S=2 mu=(1,0) last no fold", 1, 3, mk([dict(mu=1, kap=2, t=2, d=3, B0=4), dict(mu=0, kap=2, t=2, **big)], 2, 2, e)))
    L.append(("S=2 mu=(0,1) W1 one column", 1, 3, mk([dict(mu=0, kap=2, t=2, B0=8, **big),
                                                      dict(mu=1, kap=2, t=2, d=3)], 2, 2, e)))
    L.append(("S=3 mu=(1,0,1) middle no fold", 1, 3, mk([dict(mu=1, kap=2, t=2, d=3, B0=4), dict(mu=0, kap=2, t=2, **big),
                                                         dict(mu=1, kap=2, t=2, d=3)], 2, 2, e)))
    return L


def compatible(inst, sch):
    try:
        P = plan(inst, sch)
    except AssertionError:
        return False
    for s, lv in enumerate(sch.levels):
        if P["levels"][s]["K"] > (1 << lv["d"]) or lv["t"] > (1 << lv["d"]):
            return False
        if sch.layout == "bodyfirst" and not lv.get("affine", True):
            return False      # aligned high pads need the affine domain (Ŵ_a nonvanishing), DESIGN/SPEC sect. 3
    return P["Kaux"] <= (1 << sch.d2)


PATTERNS = ("random", "random", "zero", "repeat", "ones", "thetabin", "gamma0", "eps0", "lam0", "random")


# ============================================================================================ Part B, C, D
def string_of(key):
    k = key[0]
    if k == "row":
        return "W1" if key[1] == 0 else "O_%d" % key[1]
    if k in ("sc",):
        return "sc_%d" % key[1]
    if k in ("T", "U"):
        return "(T,U)"
    if k == "fold":
        return "fold_%d_%d" % (key[1], key[2])
    if k in ("Ga", "G2", "mu'"):
        return "blinders"
    if k in ("ua", "u2"):
        return "terminal"
    if k == "W2":
        return "W2"
    if k == "mu~":
        return "mu~"
    return "extra"


def core_blocks(reg, view, sch):
    """Y blocks and coin blocks in DESIGN's triangular order."""
    names = reg.names
    def coins(prefix):
        return [i for i, nm in enumerate(names) if nm.startswith(prefix)]
    Yb, Cb = [], []
    Yb.append([k for k in view if k[0] in ("mu~", "sc")])
    Cb.append(coins("front."))
    Yb.append([("T",), ("U",)])
    Cb.append([reg.index["rho1"], reg.index["rho2"], reg.index["PI"]])
    for s in range(sch.S):
        Yb.append([k for k in view if k[0] == "row" and k[1] == s])
        Cb.append(coins("pad%d." % s))
        if sch.levels[s]["mu"] >= 1:
            Yb.append([k for k in view if k[0] == "fold" and k[1] == s])
            Cb.append(coins("M%d." % s))
    Yb.append([k for k in view if k[0] == "W2"])
    Cb.append(coins("paux."))
    Yb.append([k for k in view if k[0] == "ua"])
    Cb.append(coins("ga."))
    Yb.append([k for k in view if k[0] == "u2"])
    Cb.append(coins("g2."))
    return Yb, Cb


def compose(F, sim_reg, sim_form, real_reg, binding):
    """substitute every simulator coin Y_i by the real form binding[name]."""
    out = real_reg.const(sim_form[-1])
    for i, c in enumerate(sim_form[:-1]):
        if c:
            real_reg.axpy(out, c, binding[sim_reg.names[i]])
    return out


def psi_identity(F, inst, sch, codes, code2, ch, reg, view):
    sreg, sview = sim_run(F, inst, sch, codes, code2, ch)
    bind = {}
    for nm in sreg.names:
        p = nm.split(".")
        if nm.startswith("Y.tsc."):
            i = int(p[2])
            bind[nm] = view[("mu~",)] if i == 0 else view[("sc", 1 + (i - 1) // 3, (0, 2, 3)[(i - 1) % 3])]
        elif nm == "Y.T":
            bind[nm] = view[("T",)]
        elif nm == "Y.U":
            bind[nm] = view[("U",)]
        elif nm == "Y.TU":
            bind[nm] = reg.extra["TU"]
        elif nm.startswith("Y.row."):
            bind[nm] = view[("row", int(p[2]), int(p[3]), int(p[4]))]
        elif nm.startswith("Y.fold."):
            bind[nm] = view[("fold", int(p[2]), int(p[3]), int(p[4]))]
        elif nm.startswith("Y.W2."):
            bind[nm] = view[("W2", int(p[2]))]
        elif nm.startswith("Y.ua."):
            bind[nm] = view[("ua", int(p[2]))]
        elif nm.startswith("Y.u2."):
            bind[nm] = view[("u2", int(p[2]))]
        else:
            raise KeyError(nm)
    ok = set(sview) == set(view)
    for k, f in sview.items():
        ok &= compose(F, sreg, f, reg, bind) == view[k]
    return ok


def parts_BCD():
    print("PART B/C/D: completeness, exact joint laws, proof structure")
    tot_checks = tot_cases = 0
    okB = okC = okD1 = okD2 = okD3 = True
    t0 = time.time()
    diag_mats = {}
    for e in (4, 6):
        F = GF(e)
        rng = random.Random(1000 + e)
        NB = NovelBasis(F, independent_betas(F, e, rng))
        for (name, p, q, mk) in schedules(e):
            inst = Instance(F, rng, p=p, q=q)
            for layout in ("padfirst", "bodyfirst"):
                sch = mk(layout)
                if not compatible(inst, sch):
                    print("      (skip %s/%s on GF(2^%d): sizes exceed toy domain)" % (name, layout, e))
                    continue
                codes, code2 = build_codes(F, NB, inst, sch)
                for pat in PATTERNS:
                    ch = draw_challenges(F, rng, inst, sch, pat)
                    r1, v1, c1 = real_run(F, inst, sch, codes, code2, ch, inst.w1)
                    r2, v2, c2 = real_run(F, inst, sch, codes, code2, ch, inst.w2)
                    okB &= all(not any(f) for _, f in c1 + c2)
                    tot_checks += len(c1) + len(c2)
                    rs, vs = sim_run(F, inst, sch, codes, code2, ch)
                    keys = sorted(v1, key=repr)
                    same_keys = keys == sorted(v2, key=repr) == sorted(vs, key=repr)
                    L1, L2, Ls = (law_of(F, r1, v1, keys, REAL_NL), law_of(F, r2, v2, keys, REAL_NL),
                                  law_of(F, rs, vs, keys, SIM_NL))
                    c_ok = same_keys and laws_equal(F, L1, L2) and laws_equal(F, L1, Ls)
                    if not c_ok:
                        print("      LAW MISMATCH", e, name, layout, pat)
                    okC &= c_ok
                    tot_cases += 1
                    # D1: block-triangular, full-rank diagonal
                    Yb, Cb = core_blocks(r1, v1, sch)
                    for i, (yk, cb) in enumerate(zip(Yb, Cb)):
                        later = [c for cbl in Cb[i + 1:] for c in cbl]
                        for k in yk:
                            if any(v1[k][c] for c in later):
                                okD1 = False
                                print("      D1: block %d cell %s depends on a later coin block" % (i, k))
                        if yk:
                            diag = [[v1[k][c] for c in cb] for k in yk]
                            if i == 1:
                                diag = [[v1[k][c] for c in cb[:2]] for k in yk]   # (T,U) vs (rho1,rho2)
                            if rank(F, diag) != len(yk):
                                okD1 = False
                                print("      D1: block %d diagonal not full row rank (%s, %s, %s)" % (i, name, layout, pat))
                    # D2: SM3 diagonal blocks challenge-independent (collect per schedule/stage)
                    for s in range(sch.S):
                        if sch.levels[s]["mu"] >= 1:
                            fk = sorted((k for k in v1 if k[0] == "fold" and k[1] == s))
                            mc = [i for i, nm in enumerate(r1.names) if nm.startswith("M%d." % s)]
                            diag_mats.setdefault((e, name, layout, s), set()).add(
                                tuple(tuple(v1[k][c] for c in mc) for k in fk))
                    # D3: view = Psi(Y_real) identically
                    okD3 &= psi_identity(F, inst, sch, codes, code2, ch, r1, v1)
    okD2 = all(len(v) == 1 for v in diag_mats.values())
    report("B1", okB, "completeness: %d verifier/prover identities hold as affine forms (both witnesses)" % tot_checks)
    report("C1", okC, "exact law real(w1) = real(w2) = S^sm on the COMPLETE view: %d cases (GF(16), GF(64); "
           "2 layouts; schedules incl. S=3, mu_s=0 stages, kap>t, W2 domain containing 0; patterns random/zero/"
           "repeat/theta=1/theta in {0,1}/gamma=0/eps=0/lam=0)" % tot_cases)
    report("D1", okD1, "core vector Y: block-triangular in the order front masks, (rho1,rho2), p_0, M_0, p_1, M_1, "
           "..., p2, g_a, g2, with full-row-rank diagonal blocks (all %d cases)" % tot_cases)
    report("D2", okD2, "SM3 diagonal block (fold cells vs M_s) identical across all challenge patterns "
           "(%d schedule/stage groups)" % len(diag_mats))
    report("D3", okD3, "every read cell = Psi(x, rho, Y_real) as an identity of affine forms (Step 2; all cases)")
    print("      (B/C/D time %.1f s)" % (time.time() - t0))


# ============================================================================================ Part E
def part_E():
    print("PART E: controls (laws of real(w1) vs real(w2); 'leak' = laws differ)")
    F = GF(4)
    rng = random.Random(4242)
    NB = NovelBasis(F, independent_betas(F, 4, rng))
    inst = Instance(F, rng, p=1, q=3)
    for layout in ("padfirst", "bodyfirst"):
        sch = Schedule([dict(mu=1, kap=2, t=2, d=3, B0=4), dict(mu=1, kap=2, t=2, d=3)],
                       kap2=2, t2=2, d2=4, affine2=False, layout=layout)
        codes, code2 = build_codes(F, NB, inst, sch)

        def trial(opt, pat="random"):
            ch = draw_challenges(F, rng, inst, sch, pat)
            distinct_Q(F, rng, sch, ch)
            opt = dict(opt)
            if "extra_rows" in opt:
                s = opt["extra_rows"][0][0]
                qq = next(x for x in range(1 << sch.levels[s]["d"]) if x not in ch["Q"][s])
                opt["extra_rows"] = [(s, qq)]
            if "extra_Ga" in opt:
                qq = next(x for x in range(1 << sch.levels[-1]["d"]) if x not in ch["Q"][-1])
                opt["extra_Ga"] = [qq]
            if "extra_W2" in opt:
                qq = next(x for x in range(1 << sch.d2) if x not in ch["S2"])
                opt["extra_W2"] = [qq]
            if opt.pop("nonsat", False):
                wb = [x ^ 1 for x in inst.w1]
                r1, v1, _ = real_run(F, inst, sch, codes, code2, ch, wb, opt)
                rs, vs = sim_run(F, inst, sch, codes, code2, ch)
                keys = sorted(v1, key=repr)
                return laws_equal(F, law_of(F, r1, v1, keys, REAL_NL), law_of(F, rs, vs, keys, SIM_NL))
            r1, v1, _ = real_run(F, inst, sch, codes, code2, ch, inst.w1, opt)
            r2, v2, _ = real_run(F, inst, sch, codes, code2, ch, inst.w2, opt)
            keys = sorted(v1, key=repr)
            return laws_equal(F, law_of(F, r1, v1, keys, REAL_NL), law_of(F, r2, v2, keys, REAL_NL))

        neg = [("N1", "no fold masks at stage 0", {"no_mask": (0,)}),
               ("N2", "no fold masks at stage 1 (last)", {"no_mask": (1,)}),
               ("N3", "level-0 pads kap_0 = t_0 - 1", {"kap_override": {0: 1}}),
               ("N4", "last-level pads kap_1 = t_1 - 1", {"kap_override": {1: 1}}),
               ("N5", "one extra W1 row beyond Q_0", {"extra_rows": [(0, None)]}),
               ("N6", "one extra O_1 row beyond Q_1", {"extra_rows": [(1, None)]}),
               ("N7", "one extra G_a cell outside Q_{S-1}, gamma != 0", {"extra_Ga": [None]}),
               ("N8", "terminal vector unblinded (u_a = v^(S))", {"no_blind": True}),
               ("N9", "one extra W2 cell beyond kap_2", {"extra_W2": [None]}),
               ("N10", "hidden constant c = <f2,sigma2> revealed (stage 0)", {"reveals": (("reveal_c", 0),)}),
               ("N11", "hidden constant revealed at stage 1", {"reveals": (("reveal_c", 1),)}),
               ("N12", "mask value M_0(theta_0) revealed", {"reveals": (("reveal_Mtheta", 0),)}),
               ("N13", "non-satisfying witness vs simulator", {"nonsat": True})]
        for tag, text, opt in neg:
            res = [trial(opt) for _ in range(8)]
            report(tag + "/" + layout, sum(res) < len(res), "%s: laws differ in %d/8 trials" % (text, len(res) - sum(res)))
        pos = [("P1", "every fold c1 revealed (determined by run + c2)",
                {"reveals": (("reveal_c1", 0, 1), ("reveal_c1", 1, 1))}, "random"),
               ("P2", "extra G_a cell outside Q_{S-1} at gamma = 0", {"extra_Ga": [None]}, "gamma0")]
        for tag, text, opt, pat in pos:
            res = [trial(opt, pat) for _ in range(8)]
            report(tag + "/" + layout, all(res), "%s: laws equal in %d/8 trials" % (text, sum(res)))
    # P3: extra row within budget (kap_1 = t_1 + 1) is harmless; P4: kap = t + 1 everywhere with one extra row each
    sch = Schedule([dict(mu=1, kap=3, t=2, d=3, B0=4), dict(mu=1, kap=3, t=2, d=3)],
                   kap2=3, t2=2, d2=4, affine2=False)
    codes, code2 = build_codes(F, NB, inst, sch)
    res = []
    for _ in range(8):
        ch = draw_challenges(F, rng, inst, sch)
        distinct_Q(F, rng, sch, ch)
        q0 = next(x for x in range(8) if x not in ch["Q"][0])
        q1 = next(x for x in range(8) if x not in ch["Q"][1])
        qq = next(x for x in range(16) if x not in ch["S2"])
        opt = {"extra_rows": [(0, q0), (1, q1)], "extra_W2": [qq]}
        r1, v1, _ = real_run(F, inst, sch, codes, code2, ch, inst.w1, opt)
        r2, v2, _ = real_run(F, inst, sch, codes, code2, ch, inst.w2, opt)
        keys = sorted(v1, key=repr)
        res.append(laws_equal(F, law_of(F, r1, v1, keys, REAL_NL), law_of(F, r2, v2, keys, REAL_NL)))
    report("P3", all(res), "kap_s = t_s + 1 at every level: one extra distinct row of W1, of O_1 and one extra W2 "
           "cell stay within budget: laws equal in %d/8 (budget is per level, not cumulative)" % sum(res))


# ============================================================================================ Part F
def part_F():
    print("PART F: marginal-versus-joint (one extra O_1 row; kap_1 = t_1)")
    F = GF(4)
    rng = random.Random(777)
    NB = NovelBasis(F, independent_betas(F, 4, rng))
    found = False
    for attempt in range(40):
        inst = Instance(F, rng, p=1, q=3)
        sch = Schedule([dict(mu=1, kap=2, t=2, d=3), dict(mu=1, kap=2, t=2, d=3)], kap2=2, t2=2, d2=4, affine2=False)
        codes, code2 = build_codes(F, NB, inst, sch)
        ch = draw_challenges(F, rng, inst, sch)
        distinct_Q(F, rng, sch, ch)
        qq = next(x for x in range(8) if x not in ch["Q"][1])
        opt = {"extra_rows": [(1, qq)]}
        r1, v1, _ = real_run(F, inst, sch, codes, code2, ch, inst.w1, opt)
        r2, v2, _ = real_run(F, inst, sch, codes, code2, ch, inst.w2, opt)
        keys = sorted(v1, key=repr)
        if laws_equal(F, law_of(F, r1, v1, keys, REAL_NL), law_of(F, r2, v2, keys, REAL_NL)):
            continue
        strings = sorted(set(string_of(k) for k in keys))
        by = {s_: [k for k in keys if string_of(k) == s_] for s_ in strings}

        def leaks(sset):
            ks = [k for s_ in sset for k in by[s_]]
            return not laws_equal(F, law_of(F, r1, v1, ks, REAL_NL), law_of(F, r2, v2, ks, REAL_NL))
        if any(leaks([s_]) for s_ in strings):
            continue
        smallest = None
        for size in range(2, len(strings) + 1):
            for sset in itertools.combinations(strings, size):
                if leaks(sset):
                    smallest = sset
                    break
            if smallest:
                break
        found = True
        report("F1", True, "attempt %d: every one of the %d per-string marginals is witness-independent, the joint "
               "law is not; a smallest leaking set has %d strings: {%s}" % (attempt, len(strings), len(smallest),
                                                                          ", ".join(smallest)))
        break
    if not found:
        report("F1", False, "no instance found where all marginals are equal but the joint law differs")


def main():
    t0 = time.time()
    part_A()
    parts_BCD()
    part_E()
    part_F()
    print("SUMMARY: %d/%d checks pass%s  (%.1f s)" % (sum(RESULTS), len(RESULTS),
                                                    "" if all(RESULTS) else "  -- SOME FAILED", time.time() - t0))
    return 0 if all(RESULTS) else 1


if __name__ == "__main__":
    sys.exit(main())
