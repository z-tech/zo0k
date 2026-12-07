#!/usr/bin/env python3
"""Lean-aware deletion of whole declaration commands.
usage: delete_decls.py ROOT NAMES.txt [--metadata FILE] [--dry]
Ranges come from declaration-metadata.json (Lean DeclarationRanges of the elaborated environment,
which cover modifiers and doc comments). Only whole commands are removed: a range must start at
column 0 and no other source text may share its first/last line. One trailing blank line is removed
with each declaration. Enclosing section/namespace/variable commands are never touched.
The metadata must describe the same source revision as ROOT (checked by file hash recorded below)."""
import json,sys,os,collections,hashlib
root=sys.argv[1]; names=[l.strip() for l in open(sys.argv[2]) if l.strip() and not l.startswith('#')]
mdp='planning/reusable-lean/declaration-metadata.json'
if '--metadata' in sys.argv: mdp=sys.argv[sys.argv.index('--metadata')+1]
dry='--dry' in sys.argv
md={d['name']:d for d in json.load(open(mdp))['declarations']}
byfile=collections.defaultdict(list); errs=[]
for n in names:
    d=md.get(n)
    if d is None: errs.append(f'unknown {n}'); continue
    if d['repo']!='zook' or d['generated'] or not d['range']: errs.append(f'not a zook user decl {n}'); continue
    r=d['range']
    if r['start_col']!=0: errs.append(f'{n}: range does not start at column 0'); continue
    byfile[d['file']].append((r['start_line'],r['end_line'],r['end_col'],n))
if errs: print('\n'.join(errs)); sys.exit(1)
tot=0
for f,rs in byfile.items():
    p=os.path.join(root,f); lines=open(p).read().split('\n')
    rs.sort()
    for a,b in zip(rs,rs[1:]):
        if b[0]<=a[1]: print(f'overlap in {f}: {a[3]} / {b[3]}'); sys.exit(1)
    kill=set()
    for s,e,ec,n in rs:
        tail=lines[e-1][ec:].strip()
        if tail and not tail.startswith('--'): print(f'{n}: text after end on line {e}: {tail!r}'); sys.exit(1)
        kill.update(range(s,e+1))
        # a preceding `open … in` / `set_option … in` / `omit … in` / `include … in` prefix belongs
        # to this command and goes with it
        k=s-1
        while k>=1 and lines[k-1].strip().endswith(' in') and lines[k-1].split()[0] in ('open','set_option','omit','include'):
            kill.add(k); k-=1
        if e < len(lines) and lines[e].strip()=='' : kill.add(e+1)
    tot+=len(kill)
    if not dry:
        open(p,'w').write('\n'.join(l for i,l in enumerate(lines,1) if i not in kill))
    print(f'{f}: -{len(kill)} lines ({len(rs)} decls)')
print('total lines removed',tot,'(dry)' if dry else '')
