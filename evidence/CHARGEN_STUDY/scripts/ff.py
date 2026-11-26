import itertools, random
class GF:
    """GF(p^k) with table arithmetic. elements are ints 0..q-1 (base-p digits = poly coeffs)."""
    def __init__(self,p,k):
        self.p,self.k=p,k; self.q=p**k
        q=self.q
        if k==1:
            self.irr=None
            self.add=[[ (a+b)%p for b in range(q)] for a in range(q)]
            self.mul=[[ (a*b)%p for b in range(q)] for a in range(q)]
        else:
            irr=self._find_irr()
            self.irr=irr
            dig=lambda a:[(a//p**i)%p for i in range(k)]
            und=lambda d:sum(c*p**i for i,c in enumerate(d))
            self.add=[[und([(x+y)%p for x,y in zip(dig(a),dig(b))]) for b in range(q)] for a in range(q)]
            def mulpoly(a,b):
                da,db=dig(a),dig(b); r=[0]*(2*k-1)
                for i,x in enumerate(da):
                    for j,y in enumerate(db): r[i+j]=(r[i+j]+x*y)%p
                for d in range(2*k-2,k-1,-1):
                    c=r[d]
                    if c:
                        for i in range(k+1): r[d-k+i]=(r[d-k+i]-c*irr[i])%p
                return und(r[:k])
            self.mul=[[mulpoly(a,b) for b in range(q)] for a in range(q)]
        self.neg=[next(b for b in range(q) if self.add[a][b]==0) for a in range(q)]
        self.inv=[None]+[next(b for b in range(1,q) if self.mul[a][b]==1) for a in range(1,q)]
        self.zero=0; self.one=1
    def _find_irr(self):
        p,k=self.p,self.k
        for coeffs in itertools.product(range(p),repeat=k):
            irr=list(coeffs)+[1]  # monic degree k
            # irreducible iff no roots / factors: brute check by testing x^(p^k)=x and gcd conditions -> use simple: no monic factor of deg<=k//2
            if self._irreducible(irr): return irr
    def _irreducible(self,irr):
        p,k=self.p,self.k
        def polymod(a,b):
            a=a[:]
            while len(a)>=len(b):
                c=a[-1]*pow(b[-1],-1,p)%p
                for i in range(len(b)): a[len(a)-len(b)+i]=(a[len(a)-len(b)+i]-c*b[i])%p
                a.pop()
                while a and a[-1]==0: a.pop()
                if not a: break
            return a
        for d in range(1,k//2+1):
            for coeffs in itertools.product(range(p),repeat=d):
                f=list(coeffs)+[1]
                if not polymod(irr,f): return False
        return True
    def A(self,a,b): return self.add[a][b]
    def M(self,a,b): return self.mul[a][b]
    def S(self,a,b): return self.add[a][self.neg[b]]
    def N(self,a): return self.neg[a]
    def nat(self,n):  # integer n as field element
        r=0
        for _ in range(n%self.p): r=self.add[r][1]
        return r
    def pw(self,a,e):
        r=1
        for _ in range(e): r=self.mul[r][a]
        return r
    def rnd(self): return random.randrange(self.q)
    def char(self): return self.p
FIELDS=[(2,1),(2,2),(2,3),(2,4),(3,1),(3,2),(3,3),(5,1),(5,2),(7,1),(7,2),(11,1),(13,1)]
def allfields(): return [GF(p,k) for p,k in FIELDS]
if __name__=="__main__":
    for F in allfields():
        q=F.q
        # field axioms spot check
        assert all(F.M(a,F.inv[a])==1 for a in range(1,q))
        for _ in range(200):
            a,b,c=F.rnd(),F.rnd(),F.rnd()
            assert F.M(a,F.A(b,c))==F.A(F.M(a,b),F.M(a,c))
        print("ok",F.p,F.k,F.q)
