import ld_study_copy as S, run_ld as R
from fractions import Fraction as Q
from math import log2
S.NOOODW1=True
def show(N,cfg,beta,pol="cu"):
    P,lam,tot=S.search(N,cfg,beta,pol)
    print("N=2^%d %s beta=%s lam=%d total=2^%.3f"%(N.bit_length()-1,cfg.short(),beta,lam,S.lg(tot)))
    T=S.ledger(P,pol)
    top=sorted(T,key=lambda x:-x[1])[:8]
    for k,v in top: print("   %-14s 2^%.2f"%(k,S.lg(v)))
    st=P["stages"]
    for x in st: print("   level n=2^%d K=%d e=%d delta=%.4f t=%d L=%d reg=%s"%(x["d"],x["K"],x["e"],float(x["delta"]),x["t"],x["L"],x["reg"]))
show(2**16,S.Cfg("L1x",128,128,"LD","LD","UD",4,8,8,1),105)
show(2**20,S.Cfg("L2x",256,128,"LD","LD","UD",8,8,8,1),101)
show(2**20,S.Cfg("U2x",256,128,"UD","UD","UD",8,8,8,0),None)
