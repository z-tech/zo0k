#!/usr/bin/env python3
"""Regenerate planning/reusable-lean/results.json from git history, loc.py and the ledger."""
import json,subprocess,os,datetime
R='/Users/zitek/Documents/GitHub/bizook'; Z='/Users/zitek/Documents/GitHub/z-lean'; P=R+'/planning/reusable-lean/'
sh=lambda c,cwd=R: subprocess.run(c,shell=True,capture_output=True,text=True,cwd=cwd).stdout.strip()
def numstat(repo,base,paths=''):
    add=dele=0
    for l in sh(f'git diff --numstat {base} HEAD -- {paths}',repo).splitlines():
        a,d,_=l.split('\t'); add+=int(a) if a!='-' else 0; dele+=int(d) if d!='-' else 0
    return add,dele
s=json.load(open(P+'execution-state.json'))
loc=sh('python3 planning/reusable-lean/tools/loc.py diff --base-zook 7f03234 --base-zlean 3fe5c10')
res={'generated':datetime.datetime.now().isoformat(timespec='seconds'),
 'revisions':{'zook':sh('git rev-parse HEAD'),'z_lean':sh('git rev-parse HEAD',Z),
   'dependency':'Zook resolves z-lean through the PATH override ../z-lean (lakefile.toml); this is NOT a remote Git pin. z-lean branch z-tech/iop-knowledge is local and unpushed (base tree = origin/main d6202f1).'},
 'loc_vs_baseline':loc,
 'zlean_library_by_module':{},
 'tasks':{k:v['state'] for k,v in s['tasks'].items() if v['state']!='out_of_scope'},
 'accepted':sorted(k for k,v in s['tasks'].items() if v['state']=='accepted'),
 'remaining_in_R02':sorted(k for k,v in s['tasks'].items() if v['state'] not in ('accepted','out_of_scope','not_applicable')),
 'dependency_revisions':s.get('dependency_revisions',[])}
for m in sorted(os.listdir(Z+'/IOPKnowledge')):
    f=Z+'/IOPKnowledge/'+m
    base=sh(f'git cat-file -e 3fe5c10:IOPKnowledge/{m} && git show 3fe5c10:IOPKnowledge/{m} | wc -l',Z) or '0'
    res['zlean_library_by_module']['IOPKnowledge/'+m]={'physical_now':sum(1 for _ in open(f)),'physical_at_3fe5c10':int(base.split()[-1]) if base.strip() else 0}
for m in ['LinearCodes/NovelBasis.lean','LinearCodes/NovelBasisDegree.lean','LinearCodes/NovelBasisFFT.lean','LinearCodes/Uniform.lean','LinearCodes/SuffixMask.lean','SumcheckProtocol/Properties/Lemmas/AgreementBridge.lean']:
    if os.path.exists(Z+'/'+m): res['zlean_library_by_module'][m]={'physical_now':sum(1 for _ in open(Z+'/'+m)),'physical_at_3fe5c10':0}
json.dump(res,open(P+'results.json','w'),indent=1)
print(loc); print('accepted',len(res['accepted']),'remaining',len(res['remaining_in_R02']))
