import itertools, random
from ff import *
random.seed(1)

# polynomials in Y over F: list of coeffs
def padd(F,a,b):
    n=max(len(a),len(b)); a=a+[0]*(n-len(a)); b=b+[0]*(n-len(b))
    return [F.A(x,y) for x,y in zip(a,b)]
def pmul(F,a,b):
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): r[i+j]=F.A(r[i+j],F.M(x,y))
    return r
def pscal(F,c,a): return [F.M(c,x) for x in a]
def ptrim(a):
    a=a[:]
    while len(a)>1 and a[-1]==0: a.pop()
    return a
def peq(a,b): return ptrim(a)==ptrim(b)

def two(F,e): return F.nat(2**e)   # 2^e in F

def gen_coins(F,mu,deg=2):
    """generalized fold-mask coins: dict with a[j],b[j] (j=1..mu), tail; a[1] derived (sum-zero)"""
    a={};b={}
    for j in range(2,mu+1): a[j]=F.rnd(); b[j]=F.rnd()
    b[1]=F.rnd(); tail=F.rnd()
    # kappa = sum_{j>=2} 2^{j-1}(a_j+b_j) + 2^mu tail
    kappa=F.M(two(F,mu),tail)
    for j in range(2,mu+1): kappa=F.A(kappa,F.M(two(F,j-1),F.A(a[j],b[j])))
    a[1]=F.N(F.A(b[1],kappa))
    return a,b,tail

def s_poly(F,a,b,j): return [0,a[j],b[j]]   # s_j(Y)=a_j Y+b_j Y^2

def M_at(F,coins,mu,X):  # X list of field elems length mu (index 0..mu-1 -> X_1..X_mu)
    a,b,tail=coins
    tot=tail
    for j in range(1,mu+1):
        sj=F.A(F.M(a[j],X[j-1]),F.M(b[j],F.M(X[j-1],X[j-1])))
        pr=1
        for l in range(j+1,mu+1): pr=F.M(pr,X[l-1])
        tot=F.A(tot,F.M(sj,pr))
    return tot

def partial_sum_poly(F,coins,mu,theta,j):
    """h_j(Y)=sum_{b in {0,1}^{mu-j}} M(theta_<j,Y,b) as poly in Y (formal)"""
    a,b,tail=coins
    res=[0]
    for bits in itertools.product([0,1],repeat=mu-j):
        # variables: X_1..X_{j-1}=theta, X_j=Y (poly), X_{j+1..mu}=bits
        Xs=[[theta[i]] for i in range(j-1)]+[[0,1]]+[[bt] for bt in bits]
        tot=[tail]
        for i in range(1,mu+1):
            Xi=Xs[i-1]
            si=padd(F,pscal(F,a[i],Xi),pscal(F,b[i],pmul(F,Xi,Xi)))
            pr=[1]
            for l in range(i+1,mu+1): pr=pmul(F,pr,Xs[l-1])
            tot=padd(F,tot,pmul(F,si,pr))
        res=padd(F,res,tot)
    return ptrim(res)

def formula_h(F,coins,mu,theta,j):
    a,b,tail=coins
    s=lambda i:[0,a[i],b[i]]
    s1=lambda i:F.A(a[i],b[i])
    # R_{j-1} = sum_{i<j} s_i(theta_i) prod_{i<l<j} theta_l
    R=0
    for i in range(1,j):
        si=F.A(F.M(a[i],theta[i-1]),F.M(b[i],F.M(theta[i-1],theta[i-1])))
        pr=1
        for l in range(i+1,j): pr=F.M(pr,theta[l-1])
        R=F.A(R,F.M(si,pr))
    c0=F.M(two(F,mu-j),tail)
    for i in range(j+1,mu+1): c0=F.A(c0,F.M(two(F,i-j-1),s1(i)))
    h=padd(F,[c0],padd(F,s(j),[0,R]))
    return ptrim(h)

def Cj(F,coins,mu,j):  # observed c0 coefficient of round j
    a,b,tail=coins
    c0=F.M(two(F,mu-j),tail)
    for i in range(j+1,mu+1): c0=F.A(c0,F.M(two(F,i-j-1),F.A(a[i],b[i])))
    return c0

def run():
    bad=0; n=0
    for F in allfields():
        for mu in range(1,5):
            for _ in range(8):
                coins=gen_coins(F,mu); theta=[F.rnd() for _ in range(mu)]
                # sum-zero
                tot=0
                for bits in itertools.product([0,1],repeat=mu): tot=F.A(tot,M_at(F,coins,mu,list(bits)))
                if tot!=0: bad+=1; print("SUMZERO FAIL",F.p,F.k,mu)
                for j in range(1,mu+1):
                    n+=1
                    if not peq(partial_sum_poly(F,coins,mu,theta,j),formula_h(F,coins,mu,theta,j)):
                        bad+=1; print("PARTIAL FAIL",F.p,F.k,mu,j)
    print("partial-sum/sum-zero checks:",n,"bad:",bad)
if __name__=="__main__": run()
