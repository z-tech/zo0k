#!/usr/bin/env python3
"""Export test vectors from the PROTOCOL_Q reference (../protocol/ref_q.py, read-only) for the Rust front end (qfe_front.rs, mode `toy`).

For each case: parameters, skip domain, pins, circuit, witness cells, coins, the front-end challenges in transcript order, the
front-end messages, the data of the hidden linear claim, the W2 aux cells, and the lane-bank statistics computed from their
definition (INTERFACES 3.2) on the level-0 message.   Run:  python3 -I -B export_ref_vectors.py ref_vectors.txt
"""
import os, random, sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "protocol"))
import ref_q as R

out = open(sys.argv[1], "w")


def put(name, vals):
    out.write("%s %d\n%s\n" % (name, len(vals), " ".join("%x" % v for v in vals)))


def case(name, P, circ, zbits, seed):
    cap = {"mats": []}
    orig_hlc, orig_oracle = R.hlc, R.Oracle

    def hlc(P_, circ_, pub):
        res = orig_hlc(P_, circ_, pub)
        cap["pub"], cap["res"] = dict(pub), res
        return res

    class Oracle(orig_oracle):
        def __init__(self, mat, *a, **kw):
            cap["mats"].append([list(r) for r in mat])
            super().__init__(mat, *a, **kw)

    R.hlc, R.Oracle = hlc, Oracle
    log = []
    coins = R.Coins(random.Random(seed))
    try:
        proof = R.prove(P, circ, zbits, R.FS(log=log), coins=coins, salt_rng=random.Random(seed + 1))
    finally:
        R.hlc, R.Oracle = orig_hlc, orig_oracle
    assert R.verify(P, circ, proof, R.FS())[0]
    L, L2, KS, CB, NB, LB, VH = P.L, P.L2, P.KS, P.CB, P.NB, P.LB, P.VH
    nfront = (L - P.NPIN) + 1 + L + 1 + 2 + L2 + 3
    pub = cap["pub"]
    k0, sigma2, mu, aux = cap["res"]
    M0, f2 = cap["mats"][0], [r[0] for r in cap["mats"][1]]
    assert pub["etap"] == log[nfront - 1]
    by = {}
    for (nm, _), v in zip(coins.names, coins.vals):
        by.setdefault(nm, []).append(v)
    front = by["g"] + by["zc_mask"] + by["rho12"][:2] + [R.gmul(by["rho12"][0], by["rho12"][1])] + by["lc_mask"]
    assert len(front) == P.ncoins
    out.write("CASE %s\n" % name)
    for k, v in (("KS", KS), ("CB", CB), ("NB", NB), ("LB", LB), ("honest", 1), ("pin", circ.pin)):
        put(k, [v])
    put("pins", list(P.pins))
    put("s_nodes", list(P.S_nodes))
    put("l_nodes", list(P.L_nodes))
    x, y = 0x0123456789abcdef0fedcba987654321, (1 << 127) | 0x87
    put("mulcheck", [x, y, R.gmul(x, y), R.ginv(x)])
    put("A_len", [len(r) for r in circ.A])
    put("A_idx", [c for r in circ.A for c in r])
    put("B_len", [len(r) for r in circ.B])
    put("B_idx", [c for r in circ.B for c in r])
    zi, _, _ = R.block_ints(P, circ, zbits)
    put("zcells", [(zi[k][i] >> (128 * c)) & R.M128 for k in range(3) for i in range(P.nblk) for c in range(1 << CB)])
    put("coins", front)
    put("rho_sq", by["rho_sq"])
    put("challenges", log[:nfront])
    put("skip", proof["skip"])
    put("zc", [c for m in proof["zc"] for c in m])
    put("TU", list(proof["TU"]))
    put("lc", [c for m in proof["lc"] for c in m])
    put("zsq", [proof["zsq"]])
    put("aux", f2[P.o_link:P.o_link + 129])
    coefs = []
    for t in range(P.ncoins):
        row, lane = R.coin_pos(P, t)
        coefs.append(k0[row][lane])
        assert M0[row][lane] == front[t]
    put("sig1_coins", coefs)
    put("sig2_aux", sigma2[P.o_link:P.o_link + 129])
    put("mu", [mu])
    put("xC", aux["xC"])
    put("xAB", aux["xAB"])
    put("wC", list(aux["wC"]))
    put("wAB", list(aux["wAB"]))
    chis = [R.chi(k, pub["mu"], pub["etap"]) for k in range(128)]
    fb = R.finvb()
    for nm, c, w in (("C", aux["cC"], aux["wC"]), ("AB", aux["cAB"], aux["wAB"])):
        lam = [R.gmul(R.gmul(chis[k], R.finv(c, k)), R.link_omega(tuple(w))[k]) for k in range(128)]
        put("lam" + nm, lam)
        put("img" + nm, [R.dot(lam, [fb[k][b] for k in range(128)]) for b in range(128)])
    # lane-bank statistics by definition: S[lane][v] = sum over body rows R of eq(x_row, R) bit_v(M0[R][lane])
    for nm, xp in (("S_ab", aux["xAB"]), ("S_c", aux["xC"])):
        e = R.eqtab(list(xp[LB:]))
        S = [[0] * 128 for _ in range(P.lanes)]
        for row in range(P.levels[0].B):
            for lane in range(P.lanes):
                cell, v = M0[row][lane], 0
                while cell:
                    if cell & 1:
                        S[lane][v] ^= e[row]
                    cell >>= 1
                    v += 1
        put(nm, [S[lane][v] for lane in range(P.lanes) for v in range(128)])
    out.write("END\n")
    print("exported", name, P.describe().splitlines()[0])


PA = R.Params(KS=2, CB=2, LB=1, NB=2, mus=(1, 2), tq=3, t2=3)
PB = R.Params(KS=3, CB=3, LB=2, NB=1, mus=(2,), tq=4, t2=4)
PC = R.Params(KS=2, CB=3, LB=2, NB=2, mus=(2, 1), tq=4, t2=4)
for name, P, cs, ws, seed in (("A", PA, 1, 11, 100), ("B", PB, 2, 12, 200), ("C", PC, 3, 13, 300)):
    circ = R.Circuit(P, seed=cs)
    z = circ.gen_witness(ws)
    assert circ.satisfied(z)
    case(name, P, circ, z, seed)
out.close()
