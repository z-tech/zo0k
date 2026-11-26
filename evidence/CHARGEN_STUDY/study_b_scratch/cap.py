import sys, itertools
import ld_study_copy as S
import run_ld as R
S.NOOODW1=True
N=2**int(sys.argv[1]); pol="cu"
R_=(2,4,8)
base=S.Cfg("U2x",256,128,"UD","UD","UD",4,4,4,0)
bp=R.run(N,base,pol)
b=bp[0] if bp else None
print("N=2^%s matched U2x(4,4,4):"%sys.argv[1], (b["reads"],b["proof"],b["lam"]) if b else None)
pts=[]
for r0,r1,ra in itertools.product(R_,R_,R_):
    c=S.Cfg("L2x",256,128,"LD","LD","UD",r0,r1,ra,1)
    pts+=R.run(N,c,pol)
for cap in (None,2**20,2**12,2**8,2**5):
    q=[p for p in pts if cap is None or max(p["L"])<=cap]
    if not q: print(" cap",cap,"none"); continue
    q.sort(key=lambda p:p["proof"]); p=q[0]
    s=" cap %s best-bytes: reads=%d bytes=%d lam=%d err=2^%.2f t=%s L=%s rates/cfg=%s"%(cap,p["reads"],p["proof"],p["lam"],p["total_log2"],p["t"],p["L"],p["cfg"])
    if b: s+=" | vs matched: proof x%.3f cost x%.3f"%(p["proof"]/b["proof"],S.cost_of(p)/S.cost_of(b))
    print(s)
