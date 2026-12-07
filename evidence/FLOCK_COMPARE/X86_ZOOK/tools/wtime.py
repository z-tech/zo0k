import os, subprocess, sys, time
worker, gap = sys.argv[1], sys.argv[2] == '1'
delay = float(sys.argv[3]) if len(sys.argv) > 3 else 0.3
bw = len(sys.argv) > 4
d = '/work/gap'
res = []
for trial in range(4):
    for f in ('ready', 'proof'):
        try: os.remove(f'{d}/{f}')
        except FileNotFoundError: pass
    env = dict(os.environ)
    if gap: env['FLOCK_GAP_TIMING'] = '1'
    cmd = [worker, '18', f'{d}/ready', f'{d}/proof']
    if bw: cmd = ['/usr/bin/bwrap','--ro-bind','/','/','--dev','/dev','--proc','/proc','--bind',d,d,'--unshare-net','--unshare-pid','--die-with-parent'] + cmd
    p = subprocess.Popen(cmd, stdin=subprocess.PIPE, stdout=subprocess.DEVNULL, stderr=open(f'{d}/w{int(gap)}.err', 'w'), env=env)
    while not os.path.exists(f'{d}/ready'): time.sleep(0.001)
    time.sleep(delay)
    t0 = time.perf_counter()
    p.stdin.write(b'%d\n' % (987654321 + trial)); p.stdin.flush()
    while not os.path.exists(f"{d}/proof"): time.sleep(0.0003)
    t1 = time.perf_counter()
    p.stdin.close(); p.wait()
    res.append(t1 - t0)
print('gap' if gap else 'plain', 'delay', delay, 'bwrap' if bw else 'bare', ' '.join(f'{x*1000:.1f}ms' for x in res))
