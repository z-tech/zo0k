import itertools, random
from ff import *
from t2 import det_rank
random.seed(5)
def rank(F,Mx):
    A=[r[:] for r in Mx]; rk=0; rows=len(A); cols=len(A[0]) if A else 0
    for c in range(cols):
        piv=next((r for r in range(rk,rows) if A[r][c]!=0),None)
        if piv is None: continue
        A[rk],A[piv]=A[piv],A[rk]; inv=F.inv[A[rk][c]]
        for r in range(rows):
            if r!=rk and A[r][c]!=0:
                f=F.M(A[r][c],inv); A[r]=[F.S(x,F.M(f,y)) for x,y in zip(A[r],A[rk])]
        rk+=1
    return rk
def padmat(F,pts,B,kappa,high=True):
    off=B if high else 0
    return [[F.pw(x,off+j) for j in range(kappa)] for x in pts]
tests=0; viol=[]
for F in allfields():
    q=F.q
    for r in (0,1,2):
        B=2**r
        for kappa in range(1,B+1):
            for qq in range(1,min(kappa,q)+1):
                for pts in itertools.combinations(range(q),qq):
                    tests+=1
                    hi=rank(F,padmat(F,pts,B,kappa,True))==qq
                    lo=rank(F,padmat(F,pts,B,kappa,False))==qq
                    nz = all(x!=0 for x in pts)
                    if hi!=nz: viol.append(("high",F.p,F.k,B,kappa,pts))
                    if not lo: viol.append(("low",F.p,F.k,B,kappa,pts))
print("pad tests",tests,"violations of [high-pad surjective <=> 0 not queried] or low-pad surjectivity:",len(viol))
# v2(q-1) and 2-power domains
def v2(n):
    k=0
    while n%2==0: n//=2; k+=1
    return k
for F in allfields():
    print("GF(%d^%d) |F|=%d  v2(|F|-1)=%d  max pow2 mult. subgroup=2^%d"%(F.p,F.k,F.q,v2(F.q-1),v2(F.q-1)))
# big-field facts
p=2**64-2**32+1
print("Goldilocks p^2 < 2^128:",p*p<2**128, " 2^128/p^2 =",2**128/(p*p)," v2(p^2-1)=",v2(p*p-1)," v2(p-1)=",v2(p-1))
bb=2**31-2**27+1
print("BabyBear^4 log2:", 4*__import__('math').log2(bb), " v2(bb^4-1)=",v2(bb**4-1)," v2(bb-1)=",v2(bb-1))
print("GF(2^128): v2(2^128-1)=",v2(2**128-1))
