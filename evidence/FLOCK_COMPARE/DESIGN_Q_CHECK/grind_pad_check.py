"""Numeric check of the coset-union PAD claim over GF(2^16), small ambient dimension d. Pure computation, no timing.
Run: python3 -I -B grind_pad_check.py"""
import random, sys
M=16; POLY=0x1002D  # x^16+x^5+x^3+x^2+1 (primitive)
EXP=[0]*(2*65535); LOG=[0]*65536
x=1
for i in range(65535):
    EXP[i]=x; LOG[x]=i; x<<=1
    if x&0x10000: x^=POLY
for i in range(65535,2*65535): EXP[i]=EXP[i-65535]
def mul(a,b): return 0 if a==0 or b==0 else EXP[LOG[a]+LOG[b]]
def inv(a): return EXP[65535-LOG[a]]
def rank(rows):
    rows=[r[:] for r in rows]; rk=0; ncol=len(rows[0])
    for c in range(ncol):
        p=next((i for i in range(rk,len(rows)) if rows[i][c]),None)
        if p is None: continue
        rows[rk],rows[p]=rows[p],rows[rk]; iv=inv(rows[rk][c]); rows[rk]=[mul(iv,v) for v in rows[rk]]
        for i in range(len(rows)):
            if i!=rk and rows[i][c]:
                f=rows[i][c]; rows[i]=[a^mul(f,b) for a,b in zip(rows[i],rows[rk])]
        rk+=1
    return rk
def run(d,seed):
    rnd=random.Random(seed)
    while True:  # random F2-independent betas
        beta=[rnd.randrange(1,65536) for _ in range(d)]
        pts=[0]
        for b in beta: pts=pts+[p^b for p in pts]
        if len(set(pts))==2**d: break
    N=2**d
    pt=lambda x: pts[x]   # point of index x = sum bit_j beta_j  (pts built little-endian: index bit j <-> beta j)
    # W_j(x) over all points, W_0=x, W_{j+1}=W_j(x)(W_j(x)+W_j(beta_j)); What_j = W_j / W_j(beta_j)
    W=[pt(x) for x in range(N)]; Wh=[]
    wb=[]
    cur=[W]
    Wl=W
    Wlist=[]
    for j in range(d):
        bj=beta[j]
        # W_j(beta_j): evaluate by the same recursion on the single point
        v=bj
        for t in range(j): v=mul(v,v^Wlist_b[t]) if False else v
        Wlist.append(Wl)
        # compute W_j(beta_j) explicitly
        s=beta[j]; ws=s; 
        # recursion on scalar: need W_t(beta_t) for t<j
        wb.append(None)
        Wl=None
        break
    # simpler: direct product definition
    def Wfun(j,xv):
        r=1
        for u in range(2**j): r=mul(r,xv^pts[u])
        return r
    Wj=[[Wfun(j,pt(x)) for x in range(N)] for j in range(d)]
    nrm=[inv(Wfun(j,beta[j])) for j in range(d)]
    def b(i,x):
        r=1
        for j in range(d):
            if i>>j&1: r=mul(r,mul(Wj[j][x],nrm[j]))
        return r
    q=d-3; kappa=2**q; base=3*2**(d-3)
    mult=[mul(b(2**(d-2),x),b(2**(d-3),x)) for x in range(N)]
    zero=[x for x in range(N) if mult[x]==0]
    sixteenth=lambda x: x>>(d-4)
    ok_exact = zero==[x for x in range(N) if sixteenth(x)<4]
    # pad basis = multiplier * b_j  (product property of novel basis)
    prod_ok=all(b(base+j,x)==mul(mult[x],b(j,x)) for j in (0,1,kappa-1) for x in range(N))
    res={"d":d,"mult_zero_set==sixteenths0..3":ok_exact,"b_pad==mult*b_j":prod_ok}
    domains={"8..15":range(8,16),"7..15":range(7,16),"6..15":range(6,16),"4..15":range(4,16)}
    sz=2**(d-4)
    for nm,sx in domains.items():
        D=[x for s in sx for x in range(s*sz,(s+1)*sz)]
        worst=True
        for trial in range(6):
            Q=rnd.sample(D,kappa)
            rows=[[b(base+j,x) for j in range(kappa)] for x in Q]
            worst &= (rank(rows)==kappa)
        res["pad-map full rank, "+nm]=worst
    # negative control: domain including sixteenth 0..3 (point 0 and zeros of multiplier)
    D=list(range(N)); Q=rnd.sample(D,kappa)
    Q[0]=0
    res["neg control: x=0 in query set -> rank<kappa"]= rank([[b(base+j,x) for j in range(kappa)] for x in Q])<kappa
    return res
for d,s in ((7,1),(8,2),(8,3),(9,4)):
    print(run(d,s)); sys.stdout.flush()
