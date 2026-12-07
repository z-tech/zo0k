import random
P=(1<<128)|0x87
def mul(a,b):
    r=0
    while b:
        if b&1: r^=a
        b>>=1; a<<=1
        if a>>128: a^=P
    return r
def sq(a): return mul(a,a)
def pw(a,e):
    r=1
    while e:
        if e&1: r=mul(r,a)
        a=sq(a); e>>=1
    return r
def inv(a): return pw(a,(1<<128)-2)
def tr(a):
    t=a; s=a
    for _ in range(127): t=sq(t); s^=t
    return s
# half-trace style solver for a^2+a=al (odd degree 128? no: 128 even) -> brute via linear algebra
def solve_as(al):
    # build matrix of f(a)=a^2+a, solve
    cols=[sq(1<<i)^(1<<i) for i in range(128)]
    # gaussian: find a with sum a_i cols_i = al
    rows=[(cols[i],1<<i) for i in range(128)]
    basis={}
    for v,c in rows:
        while v:
            h=v.bit_length()-1
            if h in basis: bv,bc=basis[h]; v^=bv; c^=bc
            else: basis[h]=(v,c); break
    v=al;c=0
    while v:
        h=v.bit_length()-1
        if h not in basis: return None
        bv,bc=basis[h]; v^=bv; c^=bc
    return [c,c^1]
random.seed(1)
for trial in range(20):
    x=random.getrandbits(128)
    c=pw(x,7)^pw(x,3)
    xx1=mul(x,x^1)
    roots=[]
    A=solve_as(mul(c,inv(sq(xx1))))
    if A:
        for a in A:
            w=mul(xx1,a)
            B=solve_as(mul(w,inv(sq(x^1))))
            if B:
                for b in B: roots.append(mul(x^1,b))
    for y in roots:
        val=pw(y,4)^mul(x^1,sq(y))^mul(pw(x,3)^x,y)^c
        assert val==0
    print(len(roots),end=' ')
print()
