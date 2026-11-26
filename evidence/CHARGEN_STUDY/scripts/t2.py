import itertools, random
from ff import *
from t1 import *
random.seed(2)

def coin_vector(F,mu,coins):
    a,b,tail=coins
    return [b[1]]+[x for j in range(2,mu+1) for x in (a[j],b[j])]+[tail]   # 2mu coins, existing order (m1, m_j1, m_j2, tail)
def coins_from_vector(F,mu,vec):
    b={1:vec[0]};a={}
    for j in range(2,mu+1): a[j]=vec[2*j-3]; b[j]=vec[2*j-2]
    tail=vec[2*mu-1]
    kappa=F.M(two(F,mu),tail)
    for j in range(2,mu+1): kappa=F.A(kappa,F.M(two(F,j-1),F.A(a[j],b[j])))
    a[1]=F.N(F.A(b[1],kappa))
    return a,b,tail
def suffix(F,th,j):  # prod_{l>j} theta_l  (1-indexed)
    pr=1
    for l in range(j+1,len(th)+1): pr=F.M(pr,th[l-1])
    return pr
def coeff_vector(F,mu,th):
    """generalized sigma2-update coefficients of the 2mu coin cells (order m1, a_j,b_j j>=2, tail)"""
    P=lambda j:suffix(F,th,j)
    t1P1=F.M(th[0],P(1))
    c=[F.M(F.S(F.M(th[0],th[0]),th[0]),P(1))]
    for j in range(2,mu+1):
        c.append(F.S(F.M(th[j-1],P(j)),F.M(two(F,j-1),t1P1)))
        c.append(F.S(F.M(F.M(th[j-1],th[j-1]),P(j)),F.M(two(F,j-1),t1P1)))
    c.append(F.S(1,F.M(two(F,mu),t1P1)))
    return c
def char2_coeff_vector(F,mu,th):   # existing InterfacesRev2.maskCoeff
    P=lambda j:suffix(F,th,j)
    c=[F.M(F.A(F.M(th[0],th[0]),th[0]),P(1))]
    for j in range(2,mu+1):
        c.append(F.M(th[j-1],P(j))); c.append(F.M(F.M(th[j-1],th[j-1]),P(j)))
    c.append(1); return c
def dot(F,x,y):
    r=0
    for u,v in zip(x,y): r=F.A(r,F.M(u,v))
    return r

def observe(F,mu,coins):
    a,b,tail=coins
    return [Cj(F,coins,mu,j) for j in range(1,mu+1)]+[b[j] for j in range(1,mu+1)]
def det_rank(F,Mx):
    n=len(Mx); A=[r[:] for r in Mx]; det=1; 
    for c in range(n):
        piv=next((r for r in range(c,n) if A[r][c]!=0),None)
        if piv is None: return 0
        if piv!=c: A[c],A[piv]=A[piv],A[c]; det=F.N(det)
        det=F.M(det,A[c][c]); inv=F.inv[A[c][c]]
        for r in range(c+1,n):
            f=F.M(A[r][c],inv)
            if f: A[r]=[F.S(x,F.M(f,y)) for x,y in zip(A[r],A[c])]
    return det

def run():
    bad=0
    for F in allfields():
        for mu in range(1,5):
            # (i) coefficient formula
            for _ in range(10):
                vec=[F.rnd() for _ in range(2*mu)]; coins=coins_from_vector(F,mu,vec); th=[F.rnd() for _ in range(mu)]
                if M_at(F,coins,mu,th)!=dot(F,coeff_vector(F,mu,th),vec): bad+=1; print("COEFF FAIL",F.p,F.k,mu)
                if F.p==2 and coeff_vector(F,mu,th)!=char2_coeff_vector(F,mu,th): bad+=1; print("CHAR2 COEFF != existing",F.p,F.k,mu)
            # (ii) observation map linear in vec; matrix on basis
            cols=[]
            for i in range(2*mu):
                e=[0]*(2*mu); e[i]=1
                cols.append(observe(F,mu,coins_from_vector(F,mu,e)))
            Mx=[[cols[i][r] for i in range(2*mu)] for r in range(2*mu)]
            d=det_rank(F,Mx)
            if d==0: bad+=1; print("OBS NOT BIJ",F.p,F.k,mu)
            else: print("obs matrix det",F.p,F.k,"mu",mu,"=",d, "(1 iff det==1)", d==1, "-1:", d==F.N(1)) if (F.q in (3,9) and mu in (2,3)) else None
        # (iii) char-2 mask form in odd char fails sum-zero; unconstrained s1 fails in char 2
    # negative controls
    for F in allfields():
        mu=3; cnt=0
        for _ in range(50):
            a={j:F.rnd() for j in range(2,mu+1)}; b={j:F.rnd() for j in range(1,mu+1)}; tail=F.rnd()
            a[1]=b[1]   # char-2 form s1 = m1(Y^2+Y)  (in odd char should be m1(Y^2-Y)... use literal +)
            coins=(a,b,tail)
            tot=0
            for bits in itertools.product([0,1],repeat=mu): tot=F.A(tot,M_at(F,coins,mu,list(bits)))
            if tot!=0: cnt+=1
        print("char-2 literal mask m1(Y^2+Y) mask sum nonzero in",cnt,"/50  over GF(%d^%d)"%(F.p,F.k))
    print("t2 bad:",bad)
if __name__=="__main__": run()
