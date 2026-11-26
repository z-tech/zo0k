"""STEP 1c: parse [tmark] marks of the Apple-silicon tree (FLOCK_TMARK) into per-phase medians. Usage: step1c_parse.py file..."""
import re, sys, statistics as st
def runs(f):
    cur=None; out=[]
    for l in open(f, errors='ignore'):
        if l.startswith('##RUN'): cur=[]; out.append(cur); continue
        m=re.match(r'\[tmark\] (\d+) (.*)',l)
        if m and cur is not None: cur.append((m.group(2).strip(), int(m.group(1))))
        m=re.match(r'prove_fast run \d+: wall ([\d.]+) s',l)
        if m and cur is not None: cur.append(('WALL', float(m.group(1))))
    return [r for r in out if any(k=='commit join start' for k,_ in r)]
def seg(r,a,b):
    d=dict(r); 
    return (d[b]-d[a])/1e9 if a in d and b in d else None
for f in sys.argv[1:]:
    R=runs(f)[1:] if len(runs(f))>7 else runs(f)
    cols={'commit join (NTT+Merkle arm | AB arm in parallel)':('commit join start','commit join end'),
          '  commit arm (encode+Merkle)':('commit arm start','commit arm end'),
          '  ab arm (round-1 AB projection)':('ab arm start','ab arm end'),
          'zero-check':('zc start','zc end'),'lincheck':('lc call','lc returned'),'open':('open start','open returned')}
    print(f, len(R),'runs')
    tot=[]
    for k,(a,b) in cols.items():
        v=[seg(r,a,b) for r in R]; v=[x for x in v if x is not None]
        if v: print('  %-52s median %.3f  min %.3f'%(k,st.median(v),min(v)))
    w=[dict(r).get('WALL') for r in R]; w=[x for x in w if x]
    sp=[ (dict(r)['commit join start']-0) for r in R]
    print('  wall median %.3f min %.3f'%(st.median(w),min(w)))
    # time before 'commit join start' = witness generation etc. = wall - (open returned - commit join start)
    pre=[]
    for r in R:
        d=dict(r)
        if 'WALL' in d and 'open returned' in d: pre.append(d['WALL']-(d['open returned']-d['commit join start'])/1e9)
    if pre: print('  before commit join (witness generation + setup): median %.3f min %.3f'%(st.median(pre),min(pre)))
