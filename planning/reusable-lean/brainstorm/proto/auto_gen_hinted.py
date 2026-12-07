import sys,csv,re,json
rows=[r for r in csv.reader(open('/Users/zitek/Documents/GitHub/bizook/planning/reusable-lean/brainstorm/proto/liveness.tsv'),delimiter='\t')]
H=dict(l.split('\t',1) if '\t' in l else (l,'') for l in open('hints.tsv').read().split('\n') if l)
names=[]
for mod,name,kind,lv,uses,simp in rows:
    if kind!='thm' or mod.split('.')[-1] in ('FoldProtocol','FrontProtocol','MaskLayout'): continue
    if re.search(r'_private|match_|\.eq_\d+$|proof_\d|eq_def|\._|\.mk\.|injEq|sizeOf|\.inj$|noConfusion|\.ext_iff$|\.ext$',name): continue
    names.append((name,lv,mod))
imports=sorted({m for _,_,m in names})
L=[f'import {m}' for m in imports]+['open IOPContract Zook.Char2.Bsm2 G06R2 Zook.Char2.Capstone','open scoped BigOperators','set_option maxHeartbeats 40000','']
m={}
for n,lv,mod in names:
    h=H.get(n,'').strip()
    hl=', '.join(x for x in h.split(',') if x)
    tac=f'first | rfl | omega | decide | (simp_all [{hl}]; done) | grind [{hl}]' if hl else 'first | rfl | omega | decide | (simp_all; done) | grind'
    L.append(f'open Classical in example : type_of% @{n} := by intros; {tac}')
    m[len(L)]=(n,lv)
open('HINT.lean','w').write('\n'.join(L)+'\n'); json.dump(m,open('HINT.lean.map','w')); print(len(names))
