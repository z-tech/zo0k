import ld_study_copy as S, run_ld as R
S.NOOODW1=True
for k in (16,20,24,25,26):
    N=2**k
    lds=R.run(N,S.Cfg("L2x",256,128,"LD","LD","UD",8,8,8,1),"cu")
    ud=R.run(N,S.Cfg("U2x",256,128,"UD","UD","UD",8,8,8,0),"cu")
    ud4=R.run(N,S.Cfg("U2x",256,128,"UD","UD","UD",4,4,4,0),"cu")
    b=min(lds,key=lambda p:p["proof"]); u=ud[0]
    print("N=2^%d LD(8,8,8) bytes=%d reads=%d | UD(8,8,8) bytes=%d reads=%d | proof x%.3f cost x%.3f | vs UD(4,4,4) bytes=%d proof x%.3f cost x%.3f | maxL0=%d"%(k,b["proof"],b["reads"],u["proof"],u["reads"],b["proof"]/u["proof"],S.cost_of(b)/S.cost_of(u),ud4[0]["proof"],b["proof"]/ud4[0]["proof"],S.cost_of(b)/S.cost_of(ud4[0]),max(b["L"])))
