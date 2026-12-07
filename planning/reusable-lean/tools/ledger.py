#!/usr/bin/env python3
"""Controller-only ledger for planning/reusable-lean/execution-state.json.
usage: ledger.py init | ready | show [ID..] | set ID state [key=value ...]"""
import json,sys,datetime,os
D=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
S=os.path.join(D,'execution-state.json'); B=os.path.join(D,'backlog.json')
STATES={'pending','ready','in_progress','awaiting_review','accepted','blocked','out_of_scope','not_applicable'}
def load(): return json.load(open(S))
def save(s): s['updated']=datetime.datetime.now().isoformat(timespec='seconds'); json.dump(s,open(S,'w'),indent=1)
def closure(T,root):
    need=set();st=[root]
    while st:
        x=st.pop()
        if x in need: continue
        need.add(x); st+=T[x]['depends_on']
    return need
def refresh(s):
    for i,t in s['tasks'].items():
        if t['state']=='pending' and all(s['tasks'][d]['state'] in ('accepted','not_applicable') for d in t['deps']):
            t['state']='ready'
cmd=sys.argv[1]
if cmd=='init':
    b=json.load(open(B)); T={t['id']:t for t in b['tasks']}; need=closure(T,'R02')
    s={'program':'reusable-lean','milestone':'R02','configuration':{},'locks':{},'tasks':{}}
    for i,t in T.items():
        s['tasks'][i]={'title':t['title'],'role':t['worker_role'],'deps':t['depends_on'],
          'state':'pending' if i in need else 'out_of_scope','owner':None,'worktree':None,
          'evidence':[],'blocker':None,'checkpoint':None}
    refresh(s); save(s); print('init',len(s['tasks']))
elif cmd=='ready':
    s=load(); print(sorted(i for i,t in s['tasks'].items() if t['state']=='ready'))
elif cmd=='show':
    s=load(); ids=sys.argv[2:] or list(s['tasks'])
    from collections import Counter
    if not sys.argv[2:]: print(Counter(t['state'] for t in s['tasks'].values()))
    for i in ids:
        t=s['tasks'][i]
        if sys.argv[2:] or t['state'] not in ('pending','out_of_scope'): print(i,t['state'],t['owner'],t['blocker'] or '', (t['evidence'][-1] if t['evidence'] else ''))
elif cmd=='set':
    s=load(); i=sys.argv[2]; st=sys.argv[3]; assert st in STATES, st
    t=s['tasks'][i]; t['state']=st
    for kv in sys.argv[4:]:
        k,v=kv.split('=',1)
        if k=='evidence': t['evidence'].append(v)
        else: t[k]=v
    t['checkpoint']=datetime.datetime.now().isoformat(timespec='seconds')
    refresh(s); save(s); print(i,st)
elif cmd=='conf':
    s=load(); k,v=sys.argv[2].split('=',1); s['configuration'][k]=v; save(s)
