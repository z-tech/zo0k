#!/usr/bin/env python3
"""T9/T7 follow-up: exact level shapes of the query-grinding trade profile (PoW 17/18/18/18) and of the zx6-comb reference
(PoW 19 x 4), from src/affine/affine_ledger.py (MODEL ARITHMETIC, not a proof).  Run: python3 -I -B grind_profile.py"""
import sys, pathlib
HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "affine"))
import affine_ledger as a

def show(pv):
    cfg = a.Cfg("g", 786432, 9, a.COMB)
    for lam in range(80, 101):
        r = a.build(cfg, lam)
        if r is None:
            continue
        lv, w2 = r
        bits, terms, _ = a.ledger(cfg, lv, w2, list(pv))
        if bits > a.TARGET:
            exp, mx = a.proof_bytes(cfg, lv, w2)
            print(f"pow {pv}: lam_q {lam} bits {bits:.4f} expected {exp} max28 {mx}")
            for i, x in enumerate(lv):
                print(f"  L{i}: mu {x.mu} b {x.b} c {x.c} kappa {x.kap} t {x.t} n {x.n} K {x.k} e {x.e}")
            print(f"  W2: k {w2.k} n {w2.n} t {w2.t} (kappa = t, n_aux 129)")
            for k, v in terms.items():
                print(f"    term {k:14s} 2^{a.log2(v):.3f}" if v > 0 else f"    term {k:14s} 0")
            return
print("reference = zx6-comb shape (expected: queries 320/156/114/111, W2 102, 100.789 bits)")
show((19, 19, 19, 19))
print()
show((17, 18, 18, 18))
