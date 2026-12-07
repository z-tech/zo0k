import sys,statistics as st
from collections import defaultdict
runs=defaultdict(list)
for l in open(sys.argv[1]):
    if l.startswith('UTIL '):
        p=l.split(None,4); runs[int(p[1])].append((int(p[2]),int(p[3]),p[4].strip()))
lo=sys.argv[2] if len(sys.argv)>2 else 'zc: return'
rs=[r for r in sorted(runs) if r>=0]
rows=[]
for r in rs:
    ev=runs[r]; d=[]
    for i in range(1,len(ev)):
        d.append((ev[i][2],(ev[i][0]-ev[i-1][0])/1e6,(ev[i][1]-ev[i-1][1])/1e6))
    rows.append(d)
n=min(len(x) for x in rows)
on=False
tot=0
for i in range(n):
    lab=rows[0][i][0]
    if lo in lab: on=True
    if not on: continue
    w=st.median(x[i][1] for x in rows); c=st.median(x[i][2] for x in rows)
    tot+=w
    print(f"{w:7.3f} ms  x{c/w if w>0 else 0:5.1f}  {lab}")
print('sum',tot)
