from pathlib import Path
import subprocess,csv,json
ROOT=Path('/Users/zitek/Documents/GitHub/bizook')
files=subprocess.check_output(['git','ls-files','*.lean'],cwd=ROOT,text=True).splitlines()
def strip_comments(s):
 out=[];i=0;depth=0;string=False
 while i<len(s):
  if depth:
   if s.startswith('/-',i): depth+=1;out.extend('  ');i+=2
   elif s.startswith('-/',i): depth-=1;out.extend('  ');i+=2
   else: out.append('\n' if s[i]=='\n' else ' ');i+=1
  elif string:
   out.append(s[i])
   if s[i]=='\\' and i+1<len(s):out.append(s[i+1]);i+=2;continue
   if s[i]=='"':string=False
   i+=1
  elif s.startswith('/-',i):depth=1;out.extend('  ');i+=2
  elif s.startswith('--',i):
   j=s.find('\n',i);j=len(s) if j<0 else j;out.extend(' '*(j-i));i=j
  else:
   if s[i]=='"':string=True
   out.append(s[i]);i+=1
 assert depth==0
 return ''.join(out)
W='Zook/Char2/Capstone/Work/';C='Zook/Char2/Capstone/';U='Upstreaming/'
groups={}
def add(n,paths):
 for p in paths:
  assert p not in groups,p
  groups[p]=n
def work(n,names):add(n,[W+x+'.lean' for x in names.split()])
work('01 R1CS arithmetization and relation bridges','F02 F03 F05 F07 R01 R02 R09');add('01 R1CS arithmetization and relation bridges',['Review/R1CS.lean'])
work('02 Codes, FFT, distance and decoding','C00 C01 C02 C03 C07 F04');add('02 Codes, FFT, distance and decoding',[U+x+'.lean' for x in 'NovelBasis NovelBasisDegree NovelBasisFFT NovelBasisPad NovelBasisRank InterleavedDistance CodeSampling'.split()])
work('03 Sumcheck and characteristic-two mask algebra','R03 R04 R05 R06 M01');add('03 Sumcheck and characteristic-two mask algebra',[U+x+'.lean' for x in 'Folding SuffixMask SumcheckAgreement'.split()])
work('04 Code testing, folding/switching and claim linking','C04 C05 C06 C09 R07 R08')
work('05 Prover/verifier construction and schedule layout','P00 P01 P05 I02 I03')
work('06 Claim state, observations and execution conformance','R00 M02 P04')
work('07 Honest-execution completeness','P02 P03 S01')
work('08 Knowledge soundness stage composition','I04 I05 I06 I07 S02 S03 S04 S05 S06')
work('09 Masked-query privacy, simulator and HVZK','C08 M00 M03 M04 M05 M07 M08');add('09 Masked-query privacy, simulator and HVZK',[U+'UniformMask.lean'])
work('10 Generic probability and query semantics','I00 I01 V00');add('10 Generic probability and query semantics',[U+'Lift.lean'])
work('11 Error/query budgets and concrete profiles','V01 V02 V02a V03 V04 V04All');add('11 Error/query budgets and concrete profiles',[C+'TargetsProfiles.lean',C+'Field.lean'])
add('12 Protocol interfaces and target specifications',[C+x+'.lean' for x in 'InterfacesRev2 TargetsRev2 GenericTargets Targets'.split()]+['Review/'+x+'.lean' for x in 'Encoding Conformance ProofTargets IOPContract'.split()])
work('13 Final capstone assembly','H00 H04 H04All')
add('14 Barrels, checks and descriptive schedule',[f for f in files if f not in groups])
rows=[]
for f in files:
 s=(ROOT/f).read_text();clean=strip_comments(s);lines=s.splitlines();cl=clean.splitlines();assert len(lines)==len(cl)
 rows.append(dict(component=groups[f],file=f,physical=len(lines),code=sum(bool(l.strip()) for l in cl),blank=sum(not l.strip() for l in lines),comment_only=sum(bool(a.strip()) and not b.strip() for a,b in zip(lines,cl))))
with open('/tmp/zook-component-map/files.csv','w') as o:
 w=csv.DictWriter(o,fieldnames=rows[0].keys());w.writeheader();w.writerows(rows)
agg=[]
for g in sorted(set(groups.values())):
 r=[r for r in rows if r['component']==g];a={'component':g,'files':len(r),**{k:sum(x[k] for x in r) for k in ['physical','code','blank','comment_only']}};agg.append(a);print(a)
print('TOTAL', {k:sum(r[k] for r in rows) for k in ['physical','code','blank','comment_only']})
Path('/tmp/zook-component-map/summary.json').write_text(json.dumps(agg,indent=2))
Path('/tmp/zook-component-map/clean.json').write_text(json.dumps({f:strip_comments((ROOT/f).read_text()) for f in files}))
