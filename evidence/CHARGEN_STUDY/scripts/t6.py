import itertools
from ff import *
# function-level injectivity of compressed message -> function, for fixed run (R05 frontBij / foldBij analogue)
def inj(F,deg,run):
    seen={}
    two=F.nat(2)
    for msg in itertools.product(range(F.q),repeat=deg):   # deg=3: (c0,c2,c3); deg=2: (c0,c2)
        c0=msg[0]; rest=msg[1:]
        c1=F.S(run,F.M(two,c0))
        for r in rest: c1=F.S(c1,r)
        coeffs=[c0,c1]+list(rest)
        fn=tuple(sum_ for sum_ in [ (lambda y: __import__('functools').reduce(lambda acc,c:F.A(F.M(acc,y),c),reversed(coeffs),0))(y) for y in range(F.q)])
        if fn in seen and seen[fn]!=msg: return False
        seen[fn]=msg
    return True
for F in allfields():
    if F.q>16: continue
    print("GF(%d^%d) |F|=%d  front(deg3) injective-as-function: %s   fold(deg2): %s"%(F.p,F.k,F.q,inj(F,3,1) if F.q<=11 else "skip",inj(F,2,1)))
