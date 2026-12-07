import json,sys,re
P=(1<<128)|0x87
def mul(a,b):
    r=0
    while b:
        if b&1: r^=a
        b>>=1; a<<=1
        if a>>128: a^=P
    return r
def pw(a,e):
    r=1
    while e:
        if e&1: r=mul(r,a)
        a=mul(a,a); e>>=1
    return r
def inv(a): return pw(a,(1<<128)-2)
X=2
pins=[mul(pw(X,1<<i),inv(1^pw(X,1<<i))) for i in range(7)]
# F2 rank
def rank(vs):
    vs=list(vs); r=0
    for bit in range(128):
        piv=None
        for i in range(r,len(vs)):
            if vs[i]>>bit&1: piv=i;break
        if piv is None: continue
        vs[r],vs[piv]=vs[piv],vs[r]
        for i in range(len(vs)):
            if i!=r and vs[i]>>bit&1: vs[i]^=vs[r]
        r+=1
    return r
print("rank of 7 new pins:",rank(pins))
D7=1
for i in range(7): D7=mul(D7,1^pw(X,1<<i))
print("D7=%032x"%D7)
# eq check: eq(pins,b)=X^b/D7
D7i=inv(D7)
ok=True
for b in range(128):
    e=1
    for i in range(7):
        e=mul(e, pins[i] if b>>i&1 else 1^pins[i])
    if e!=mul(pw(X,b),D7i): ok=False
print("eq(pins,b)==X^b/D7 for all b:",ok)
inst=json.load(open(sys.argv[1]))
print(list(inst.keys()))
