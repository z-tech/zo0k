import json,collections,sys
D='planning/reusable-lean/inventory/'
sh=json.load(open(D+'shards.json'))
ids=[k for k in sh if __import__('os').path.exists(D+k+'.json')]
decl=[];fam=[]
for k in ids:
    s=json.load(open(D+k+'.json'))
    for d in s['declarations']: d['shard']=k; decl.append(d)
    for f in s['families']: f['shard']=k; fam.append(f)
role=collections.defaultdict(lambda:[0,0,0])
for d in decl:
    r=role[d['role']]; r[0]+=1; r[1]+=d.get('physical',0) or 0; r[2]+=d.get('code',0) or 0
print('shards',ids,'decls',len(decl))
for k,v in sorted(role.items()): print(f'  {k:22s} n={v[0]:5d} phys={v[1]:6d} code={v[2]:6d}')
prov=collections.Counter(); 
for d in decl:
    if d['role'] in('mathematics','instantiation'): prov[d.get('math_provenance')]+=d.get('code',0) or 0
print('math/inst code by provenance',dict(prov))
gl=collections.Counter()
for d in decl:
    if d['role']=='glue': gl[d.get('glue_subtype')]+=d.get('code',0) or 0
print('glue code by subtype',dict(gl))
act=collections.defaultdict(lambda:[0,0])
for d in decl:
    a=(d.get('proposed') or 'keep').split(':')[0]; act[a][0]+=1; act[a][1]+=d.get('code',0) or 0
print('proposed actions (n, code):',{k:tuple(v) for k,v in act.items()})
unreach=[d for d in decl if not d.get('reachable_from_roots')]
print('unreachable decls',len(unreach),'code',sum(d.get('code',0) or 0 for d in unreach))
tk=collections.defaultdict(lambda:[0,0,0])
for f in fam:
    t=(f.get('ticket') or 'none'); t=t if not t.startswith('NEW') else 'NEW'
    tk[t][0]+=1; tk[t][1]+=f.get('removable_estimate_code',0) or 0; tk[t][2]+=f.get('relocation_estimate_code',0) or 0
print('families by ticket (n, removable, relocation):')
for t,v in sorted(tk.items(),key=lambda x:-x[1][1]): print('  ',t,tuple(v))
print('total removable est',sum(f.get('removable_estimate_code',0) or 0 for f in fam),'relocation est',sum(f.get('relocation_estimate_code',0) or 0 for f in fam))
if '--families' in sys.argv:
    for f in sorted(fam,key=lambda f:-(f.get('removable_estimate_code') or 0)): print(f"{f['shard']} {f['key']:40s} rem={f.get('removable_estimate_code')} rel={f.get('relocation_estimate_code')} {f.get('ticket')} [{f.get('confidence')}] :: {f['description'][:150]}")
