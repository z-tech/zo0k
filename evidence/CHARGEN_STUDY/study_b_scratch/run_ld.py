import sys, time, itertools
import ld_study_copy as S
from fractions import Fraction as Q
from math import log2
def run(N, cfg, pol):
    out=[]
    betas=[None] if S.is_ud(cfg) else S.BETAS
    seen=set()
    for b in betas:
        P,lam,tot=S.search(N,cfg,b,pol)
        if P is None: continue
        sig=tuple((x["n"],x["K"],x["e"],x["t"]) for x in P["stages"])+(P["n2"],P["e2"],P["t2"])
        if sig in seen: continue
        seen.add(sig)
        out.append(S.point_record(P,lam,tot,pol))
    return out
if __name__=="__main__":
    S.NOOODW1 = (sys.argv[1]=="noood")
    N=2**int(sys.argv[2]); pol=sys.argv[3]
    kind=sys.argv[4]
    U=S.Cfg("Urate",128,128,"UD","UD","UD",4,4,4,0)
    Pu=run(N,U,pol)
    print("U", [S.fmt(r) for r in Pu])
    cfgs=[]
    R=(2,4,8)
    for r0,r1,ra in itertools.product(R,R,R):
        if kind=="L0":   # LD at level 0 and all later levels, W2 UD, GF(2^128)
            cfgs.append(S.Cfg("L1x",128,128,"LD","LD","UD",r0,r1,ra,1))
        if kind=="L0s":  # LD at level 0, later LD only when short (<=2^9), W2 UD
            cfgs.append(S.Cfg("L1y",128,128,"LD",9,"UD",r0,r1,ra,1))
        if kind=="L0u":  # LD at level 0 only; later UD
            cfgs.append(S.Cfg("L1z",128,128,"LD","UD","UD",r0,r1,ra,1))
        if kind=="L3":
            cfgs.append(S.Cfg("L3",128,128,"UD",9,"UD",r0,r1,ra,1))
        if kind=="E256":
            cfgs.append(S.Cfg("L2x",256,128,"LD","LD","UD",r0,r1,ra,1))
        if kind=="E256w":   # W2 also LD
            cfgs.append(S.Cfg("L2w",256,128,"LD","LD","LD",r0,r1,ra,1))
        if kind=="E256u":
            cfgs.append(S.Cfg("U2x",256,128,"UD","UD","UD",r0,r1,ra,0))
        if kind=="E192":
            cfgs.append(S.Cfg("L2y",192,64,"LD","LD","UD",r0,r1,ra,1))
        if kind=="E192u":
            cfgs.append(S.Cfg("U2y",192,64,"UD","UD","UD",r0,r1,ra,0))
        if kind=="Ur":
            cfgs.append(S.Cfg("Urate",128,128,"UD","UD","UD",r0,r1,ra,0))
    allp=[]
    for c in cfgs:
        for r in run(N,c,pol): allp.append(r)
    print(kind,"feasible points",len(allp))
    if not allp: sys.exit()
    ub=Pu[0] if Pu else None
    def row(r):
        s=S.fmt(r,None,ub) if ub else S.fmt(r)
        return s
    allp.sort(key=lambda r:r["proof"])
    print("BEST PROOF:",row(allp[0]))
    allp.sort(key=lambda r:r["reads"])
    print("BEST READS:",row(allp[0]))
    if ub:
        allp.sort(key=lambda r:S.cost_of(r))
        print("BEST COST :",row(allp[0]))
