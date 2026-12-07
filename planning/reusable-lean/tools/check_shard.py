import json,sys,collections
sh=json.load(open('planning/reusable-lean/inventory/shards.json'))
md=json.load(open('planning/reusable-lean/declaration-metadata.json'))['declarations']
for k in sys.argv[1:]:
    s=json.load(open(f'planning/reusable-lean/inventory/{k}.json'))
    files=set(sh[k]['files'])
    users={x['name'] for x in md if x['repo']=='zook' and not x['generated'] and x['file'] in files}
    recs=[d['name'] for d in s['declarations']]
    dup=[n for n,c in collections.Counter(recs).items() if c>1]
    roles=collections.Counter(d['role'] for d in s['declarations'])
    print(k,'files_ok',set(s['files'])==files,'records',len(recs),'users',len(users),'missing',len(users-set(recs)),'extra',len(set(recs)-users),'dups',len(dup),dict(roles),'families',len(s['families']))
