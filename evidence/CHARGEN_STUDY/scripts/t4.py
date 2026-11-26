import itertools, random
from ff import *
from t1 import padd,pmul,pscal,ptrim,peq,two
random.seed(4)
def psub(F,a,b): return padd(F,a,[F.N(x) for x in b])
def pev(F,p,y):
    r=0
    for c in reversed(p): r=F.A(F.M(r,y),c)
    return r
def fold_poly(F,t,cols):
    m=len(cols)//2
    return [padd(F,cols[i],pmul(F,t,psub(F,cols[i+m],cols[i]))) for i in range(m)]
def mle_poly(F,table,pt):  # pt: list of polys (top bit first)
    cur=[[x] for x in table]
    for t in pt: cur=fold_poly(F,t,cur)
    return cur[0]
def eq_poly(F,tau,pt):
    r=[1]
    for t,x in zip(tau,pt):
        f=padd(F,pmul(F,[t],x),pmul(F,[F.S(1,t)],psub(F,[1],x)))
        r=pmul(F,r,f)
    return r

def front_coins(F,l):
    a={j:F.rnd() for j in range(1,l+1)}; b={j:F.rnd() for j in range(1,l+1)}; d={j:F.rnd() for j in range(1,l+1)}
    return a,b,d,F.rnd()
def Mfront_poly(F,coins,l,pt):
    a,b,d,tail=coins
    tot=[tail]
    for j in range(1,l+1):
        x=pt[j-1]; x2=pmul(F,x,x); x3=pmul(F,x2,x)
        sj=padd(F,padd(F,pscal(F,a[j],x),pscal(F,b[j],x2)),pscal(F,d[j],x3))
        pr=[1]
        for i in range(j+1,l+1): pr=pmul(F,pr,pt[i-1])
        tot=padd(F,tot,pmul(F,sj,pr))
    return tot
def mu_tilde(F,coins,l):
    a,b,d,tail=coins
    r=F.M(two(F,l),tail)
    for j in range(1,l+1): r=F.A(r,F.M(two(F,j-1),F.A(F.A(a[j],b[j]),d[j])))
    return r
def Cj(F,coins,l,j):
    a,b,d,tail=coins
    r=F.M(two(F,l-j),tail)
    for i in range(j+1,l+1): r=F.A(r,F.M(two(F,i-j-1),F.A(F.A(a[i],b[i]),d[i])))
    return r

def sim(F,l):
    n=2**l
    az=[F.rnd() for _ in range(n)]; bz=[F.rnd() for _ in range(n)]; cz=[F.M(x,y) for x,y in zip(az,bz)]  # satisfied
    tau=[F.rnd() for _ in range(l)]; eps=F.rnd()
    coins=front_coins(F,l)
    # claim = mu~ (sum of mask) since satisfied; verify by brute force sum of Q
    def Qpoly(pt):
        A=mle_poly(F,az,pt);B=mle_poly(F,bz,pt);C=mle_poly(F,cz,pt)
        P=pmul(F,eq_poly(F,tau,pt),psub(F,pmul(F,A,B),C))
        return padd(F,pscal(F,eps,P),Mfront_poly(F,coins,l,pt))
    tot=0
    for bits in itertools.product([0,1],repeat=l): tot=F.A(tot,Qpoly([[x] for x in bits])[0] if Qpoly([[x] for x in bits]) else 0)
    assert tot==mu_tilde(F,coins,l),("mu~",F.p,F.k,l)
    run=mu_tilde(F,coins,l); alpha=[]
    for j in range(1,l+1):
        h=[0]
        for bits in itertools.product([0,1],repeat=l-j):
            pt=[[a] for a in alpha]+[[0,1]]+[[x] for x in bits]
            h=padd(F,h,Qpoly(pt))
        h=ptrim(h); h=h+[0]*(4-len(h)); assert len(h)==4
        c0,c2,c3=h[0],h[2],h[3]
        # mask-only observed c0 / c2 /c3 : check that the mask's contribution to c0 etc matches Cj in the *mask-only* case separately
        c1=F.S(F.S(F.S(run,F.M(two(F,1),c0)),c2),c3)
        assert c1==h[1]
        al=F.rnd(); alpha.append(al)
        run=pev(F,h,al)
    # terminal
    R=run
    E=pev(F,eq_poly(F,tau,[[x] for x in alpha]),0)
    pt=[[x] for x in alpha]
    A=mle_poly(F,az,pt)[0];B=mle_poly(F,bz,pt)[0];C=mle_poly(F,cz,pt)[0]
    assert R==F.A(F.M(eps,F.M(E,F.S(F.M(A,B),C))),Mfront_poly(F,coins,l,pt)[0])
    # gadget identity (generalized signs)
    lam=F.rnd(); r1,r2=F.rnd(),F.rnd(); eta=F.rnd()
    a,b,c=A,B,C
    cpub=F.rnd(); cw=F.S(c,cpub)       # c = c_pub + c_w
    T=F.A(r1,F.M(lam,a)); U=F.A(r2,F.M(lam,b)); pi=F.M(r1,r2); sg=F.A(F.M(r1,b),F.M(r2,a))
    M_al=Mfront_poly(F,coins,l,pt)[0]; eE=F.M(eps,E); lam2=F.M(lam,lam)
    # L3 : lam^2 M(alpha) - eE*pi - eE*lam*sigma - eE*lam^2*c_w  ==  lam^2 R - eE*T*U + eE*lam^2*c_pub
    lhs=F.S(F.S(F.S(F.M(lam2,M_al),F.M(eE,pi)),F.M(F.M(eE,lam),sg)),F.M(F.M(eE,lam2),cw))
    rhs=F.A(F.S(F.M(lam2,R),F.M(F.M(eE,T),U)),F.M(F.M(eE,lam2),cpub))
    assert lhs==rhs,("L3",F.p,F.k)
    return True

def obs_bij(F,l):
    # coins (a_j,b_j,d_j j=1..l, tail) -> (mu~, C_1..C_l, b_j, d_j): matrix invertible?
    from t2 import det_rank
    cols=[]
    for i in range(3*l+1):
        v=[0]*(3*l+1); v[i]=1
        a={j:v[3*(j-1)] for j in range(1,l+1)}; b={j:v[3*(j-1)+1] for j in range(1,l+1)}; d={j:v[3*(j-1)+2] for j in range(1,l+1)}; tail=v[3*l]
        co=(a,b,d,tail)
        cols.append([mu_tilde(F,co,l)]+[Cj(F,co,l,j) for j in range(1,l+1)]+[b[j] for j in range(1,l+1)]+[d[j] for j in range(1,l+1)])
    Mx=[[cols[i][r] for i in range(3*l+1)] for r in range(3*l+1)]
    return det_rank(F,Mx)
def main():
    n=0
    for F in allfields():
        for l in range(1,5):
            for _ in range(4): sim(F,l); n+=1
            assert obs_bij(F,l)!=0,("front obs",F.p,F.k,l)
    print("front-end masked zero-check sims passed:",n,"; front observation map invertible in all fields tested")
main()
