import sys,csv,re,json
mods=sys.argv[1].split(','); out=sys.argv[2]
tac=sys.argv[3] if len(sys.argv)>3 else 'auto'
rows=[r for r in csv.reader(open('/Users/zitek/Documents/GitHub/bizook/planning/reusable-lean/brainstorm/proto/liveness.tsv'),delimiter='\t')]
names=[]
for mod,name,kind,lv,uses,simp in rows:
    if kind!='thm' or mod.split('.')[-1] not in mods: continue
    if re.search(r'_private|match_|\.eq_\d+$|proof_\d|eq_def|\._|\.mk\.|injEq|sizeOf|\.inj$|noConfusion|\.ext_iff$|\.ext$',name): continue
    names.append((name,lv,mod))
imports=sorted({m for _,_,m in names})
L=[f'import {m}' for m in imports]
L+=['open IOPContract Zook.Char2.Bsm2 G06R2 Zook.Char2.Capstone','open scoped BigOperators',
'macro "auto" : tactic => `(tactic| first | rfl | omega | decide | (simp_all; done) | grind)','set_option maxHeartbeats 40000','']
m={}
for n,lv,mod in names:
    L.append(f'open Classical in example : type_of% @{n} := by intros; {tac}')
    m[len(L)]=(n,lv)
open(out,'w').write('\n'.join(L)+'\n'); json.dump(m,open(out+'.map','w'))
print(len(names))
