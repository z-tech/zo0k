import re,sys,glob,statistics as st
LD=sys.argv[1]
pool={'A':[],'B':[],'ZA':[],'ZB':[]}; zc={'A':[],'B':[],'ZA':[],'ZB':[]}
zsplit={'ZA':{'n26':[],'n23':[],'t':[]},'ZB':{'n26':[],'n23':[],'t':[]}}
for d in sorted(glob.glob(LD+'/ab-[0-9]*')):
    row=[]
    for arm in ['A1','B1','B2','A2','ZA1','ZB1','ZB2','ZA2']:
        txt=open(f'{d}/{arm}.log').read()
        tot=[float(x) for x in re.findall(r'^run \d+: total ([\d.]+)',txt,re.M)]
        z=[float(x) for x in re.findall(r'^run \d+: .*?zc ([\d.]+)',txt,re.M)]
        med=float(re.search(r'MEDIAN TOTAL seed -> proof file\s+([\d.]+)',txt)[1])
        zm=float(re.search(r'MEDIAN   zero-check lockstep \+ adapter\s+([\d.]+)',txt)[1])
        k=arm.rstrip('12'); pool[k]+=tot; zc[k]+=z
        if k.startswith('Z'):
            k2=len(tot)
            n26=[float(x) for x in re.findall(r'n26:([\d.]+)',txt)][-k2:]
            n23=[float(x) for x in re.findall(r'n23:([\d.]+)',txt)][-k2:]
            t=[float(x) for x in re.findall(r'rounds 3\+ tail: ([\d.]+)',txt)][-k2:]
            zsplit[k]['n26']+=n26; zsplit[k]['n23']+=n23; zsplit[k]['t']+=t
            row.append(f"{arm} tot {med:.4f} zc {zm*1e3:.1f} n26 {st.median(n26):.2f} n23 {st.median(n23):.2f} r3+ {st.median(t):.2f}")
        else:
            row.append(f"{arm} tot {med:.4f} zc {zm*1e3:.1f}")
    print(d.split('/')[-1]); print('  '+'\n  '.join(row))
for k in pool: print(f"pooled {k}: n={len(pool[k])} median total {st.median(pool[k]):.4f}  median zc {st.median(zc[k])*1e3:.1f} ms  min total {min(pool[k]):.4f}")
for k in zsplit: print(k, {s: round(st.median(v),2) for s,v in zsplit[k].items()}, 'n=',len(zsplit[k]['t']))
# fast-mode: runs with zc<0.05
for k in ['A','B']:
    f=[t for t,z in zip(pool[k],zc[k]) if z<0.055]; print(f"{k}: fast-mode runs (zc<55ms) {len(f)}/{len(pool[k])}, median total {st.median(f):.4f}")
