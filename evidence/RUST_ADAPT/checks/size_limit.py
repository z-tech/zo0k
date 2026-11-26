# size_limit.py: read-only sweep of the SPEC v3.4 rule (g03_params.sm_budgeted_both, rule dpmu, both G-4 ledgers) beyond 2^24.
# usage: python3 -I -B evidence/RUST_ADAPT/checks/size_limit.py evidence/G03/checks
# Read-only use of the SPEC v3.4 generator (evidence/G03/checks/g03_params.py): sweep N = 2^k, p = 64, beyond 2^24.
import sys, math
sys.dont_write_bytecode = True
sys.path.insert(0, sys.argv[1])
import g03_params as G
from fractions import Fraction as Q
print("FIELD =", G.FIELD, "= 2^%d" % (G.FIELD.bit_length()-1))
def lg(x): return math.log2(x.numerator) - math.log2(x.denominator)
for k in range(16, 37):
    p, q = 64, 2**k - 64
    Pf, Pc, lam = G.sm_budgeted_both(p, q)
    if Pc is not None:
        S = Pc["S"]; mus = [st["mu"] for st in Pc["stages"]]
        n0 = Pc["stages"][0]["n"]
        # ledger split (column union): front, folds, switches/terminal
        kap = Pc["kap"]; lm = Pc["lm"]
        front = sum(kap[:lm+4]); rest = kap[lm+4:]
        fold = Q(0); sw = Q(0)
        idx = 0
        for s_, st in enumerate(Pc["stages"]):
            for j in range(st["mu"]): fold += rest[idx]; idx += 1
            if s_ < S-1: sw += rest[idx]; idx += 1
        gam = rest[idx]; term = rest[idx+1]
        print(f"k={k}: lam_q={lam} S={S} mu={mus} reads={Pc['reads']} oracle={Pc['oracle']} N_S={Pc['NS']} "
              f"margin_cu={-lg(Pc['total'])-100:.3f} margin_f1={-lg(Pf['total'])-100:.3f} "
              f"fold_cu=2^{lg(fold):.2f} switch=2^{lg(sw):.2f} term=2^{lg(term):.2f} front=2^{lg(front):.2f} gamma=2^{lg(gam):.2f}")
    else:
        # diagnose: does any lambda give a shape? best total under column union / factor 1
        best = None; why = []
        for lam in range(101, 130):
            Pc2 = G.sm_profile(p, q, 4, 512, lam, rule="dpmu", colfactor=True)
            Pf2 = G.sm_profile(p, q, 4, 512, lam, rule="dpmu", colfactor=False)
            if Pc2 is None:
                why.append(lam); continue
            cand = (lg(Pc2["total"]), lg(Pf2["total"]), lam, Pc2["S"])
            best = cand if best is None or cand[0] < best[0] else best
        if best is None:
            print(f"k={k}: NO SHAPE for any lambda_q in [101,129]")
        else:
            print(f"k={k}: shape exists but budget fails: best column-union total 2^{best[0]:.3f} (factor-1 2^{best[1]:.3f}) at lam_q={best[2]}, S={best[3]}; no-shape lambdas: {len(why)}")
