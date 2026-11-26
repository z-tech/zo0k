import os,re,sys,collections
R='/Users/zitek/Documents/GitHub/bizook'
mods={}
for root in ['Bizook','Zook','Review','Upstreaming']:
    for d,_,fs in os.walk(os.path.join(R,root)):
        for f in fs:
            if f.endswith('.lean'):
                p=os.path.join(d,f); m=os.path.relpath(p,R)[:-5].replace('/','.'); mods[m]=p
for r in ['Bizook','Zook','Review','Upstreaming']:
    if os.path.exists(f'{R}/{r}.lean'): mods[r]=f'{R}/{r}.lean'
imp={}
for m,p in mods.items():
    s=open(p).read()
    # strip block comments crude: only header imports
    imps=[]
    for l in s.split('\n'):
        mm=re.match(r'\s*(?:public\s+)?import\s+(\S+)',l)
        if mm: imps.append(mm.group(1))
        elif l.strip().startswith(('/-','namespace','theorem','def ')) : break
    imp[m]=imps
def clos(start):
    seen=set();st=[start]
    while st:
        x=st.pop()
        if x in seen: continue
        seen.add(x)
        for i in imp.get(x,[]): st.append(i)
    return seen
top='Bizook.Capstone.Work.H04All'
c=clos(top)
local=sorted(x for x in c if x in mods)
ext=sorted(x for x in c if x not in mods)
open('/private/tmp/rp/local.txt','w').write('\n'.join(local))
print(len(mods),len(local),len(ext))
print('ext roots',collections.Counter(x.split('.')[0] for x in ext))
print([x for x in ext if x.split('.')[0] in('credential_policy','CredentialPolicy')])
for r in ['Bizook','Zook','Review','Upstreaming']:
    a=[x for x in mods if x.split('.')[0]==r]; b=[x for x in local if x.split('.')[0]==r]
    print(r,len(a),len(b))
import json
json.dump({'mods':mods,'imp':imp,'local':local,'ext':ext},open('/private/tmp/rp/g.json','w'))
# unreached
print('UNREACHED')
for m in sorted(mods):
    if m not in c: print(m)
