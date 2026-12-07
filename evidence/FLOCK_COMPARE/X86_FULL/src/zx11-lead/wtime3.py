# Round 8 worker B: copy of ~/gap/wtime.py with 3 trials and its own directory. Usage: wtime3.py <worker> <tag>
import os, subprocess, sys, time
worker, tag = sys.argv[1], sys.argv[2]
d = '/work/wBlead-host'
res = []
for trial in range(3):
    for f in ('ready', 'proof'):
        try: os.remove(f'{d}/{f}')
        except FileNotFoundError: pass
    p = subprocess.Popen([worker, '18', f'{d}/ready', f'{d}/proof'], stdin=subprocess.PIPE, stdout=subprocess.DEVNULL, stderr=open(f'{d}/{tag}.t{trial}.err', 'w'), env=dict(os.environ))
    while not os.path.exists(f'{d}/ready'): time.sleep(0.001)
    time.sleep(0.3)
    t0 = time.perf_counter()
    p.stdin.write(b'%d\n' % (987654321 + trial)); p.stdin.flush()
    while not os.path.exists(f"{d}/proof"): time.sleep(0.0003)
    t1 = time.perf_counter()
    p.stdin.close(); p.wait()
    res.append(t1 - t0)
print(tag, ' '.join(f'{x*1000:.1f}ms' for x in res))
