import sys,json,re,collections
f=sys.argv[1]; m={int(k):v for k,v in json.load(open(f+'.map')).items()}
txt=open(f.replace('.lean','.out')).read()
errl=set(int(x) for x in re.findall(re.escape(f.split('/')[-1])+r':(\d+):\d+: error',txt))
# also check file-level errors
other=[l for l in errl if l not in m]
D=json.load(open('/private/tmp/claude-502/s/145348163798/scratchpad/bs/decls.json'))
size={}
for d in D: size.setdefault(d['name'].split('.')[-1],[]).append(d['code'])
ok=[(n,lv) for l,(n,lv) in m.items() if l not in errl]
bad=[(n,lv) for l,(n,lv) in m.items() if l in errl]
def sz(n): s=size.get(n.split('.')[-1]); return min(s) if s else 0
print('total',len(m),'auto-proved',len(ok),'failed',len(bad),'non-example errors',other[:5])
print('auto-proved live',sum(1 for n,lv in ok if lv=='1'),'lines(live)',sum(sz(n) for n,lv in ok if lv=='1'),'lines(all)',sum(sz(n) for n,lv in ok))
for n,lv in ok: print('  OK',lv,sz(n),n)
