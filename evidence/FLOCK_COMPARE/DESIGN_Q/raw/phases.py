import sys,re,statistics
runs=[];cur=None
for l in open(sys.argv[1]):
    if l.startswith('##RUN'): cur={}; runs.append(cur)
    elif l.startswith('##END'): cur=None
    m=re.match(r'\[tmark\] (\d+) (.*)',l.strip())
    if m and cur is not None: cur[m.group(2)]=int(m.group(1))
def d(r,a,b): return (r[b]-r[a])/1e9 if a in r and b in r else float('nan')
rows=[]
for r in runs[1:] if len(runs)>1 else runs:
    rows.append((d(r,'commit arm start','commit arm end'),d(r,'ab arm start','ab arm end'),d(r,'zc start','zc end'),d(r,'lc call','lc returned'),d(r,'open start','open returned'),d(r,'commit join start','open returned')))
names=['commit','ab','zc','lc','open','marks-total']
for i,n in enumerate(names):
    v=[x[i] for x in rows]
    print("%-12s median %.3f  min %.3f"%(n,statistics.median(v),min(v)))
