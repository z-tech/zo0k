"""Summarise the A/B/B/A logs (A = zx6-ag, B = zx6-ld). Per-log medians are the harness's own MEDIAN lines (0.1 ms resolution)."""
import re, sys, statistics as st, glob, os
E = sys.argv[1]
det = {'A': {}, 'B': {}}
agg = {'A': {}, 'B': {}}
print("per log (harness MEDIAN lines over 21 measured proofs, 5 warm-ups):")
for sess in ('abba-s0-preopt', 'abba-s1', 'abba-s2', 'abba-s3'):
    for f in sorted(glob.glob(f'{E}/{sess}/time-*.log')):
        txt = open(f).read()
        arm = 'A' if 'zx6-ag' in f else 'B'
        g = lambda pat: float(re.search(pat, txt, re.M).group(1))
        tot = g(r'MEDIAN TOTAL seed -> proof file\s+([\d.]+) s')
        op = g(r'MEDIAN opening\s+([\d.]+) s')
        ver = g(r'MEDIAN verifier .*?\s([\d.]+) s \(min')
        bmin, bmax = map(int, re.search(r'proof bytes: min (\d+) max (\d+)', txt).group(1, 2))
        dist = int(re.search(r'disturbed .*?\) (\d+)', txt).group(1))
        ok = 'RESULT time: PASS' in txt
        print(f"  {sess:15} {os.path.basename(f):20} {arm}  total {tot*1e3:6.1f} ms  opening {op*1e3:5.1f} ms  verifier {ver*1e3:4.1f} ms  bytes {bmin}-{bmax}  disturbed {dist}  {('PASS' if ok else 'FAIL')}")
        if sess != 'abba-s0-preopt':
            for k, v in (('total', tot), ('opening', op), ('verifier', ver)): agg[arm].setdefault(k, []).append(v)
            agg[arm].setdefault('bmax', []).append(bmax); agg[arm].setdefault('bmin', []).append(bmin)
        for nm, val in re.findall(r'^\s{5}(\S.*?)\s+([\d.]+)  \([\d.]+, [\d.]+\)$', txt, re.M):
            if sess != 'abba-s0-preopt': det[arm].setdefault(nm.strip(), []).append(float(val))
print()
print("sessions s1-s3 (final build), mean of the six per-log medians per arm:")
for k in ('total', 'opening', 'verifier'):
    a, b = st.mean(agg['A'][k]), st.mean(agg['B'][k])
    print(f"  {k:9} A {a*1e3:7.2f} ms   B {b*1e3:7.2f} ms   B - A {1e3*(b-a):+6.2f} ms ({100*(b-a)/a:+.2f}%)")
print(f"  proof bytes: A {min(agg['A']['bmin'])}-{max(agg['A']['bmax'])}, B {min(agg['B']['bmin'])}-{max(agg['B']['bmax'])}")
print()
print("opening detail, sessions s1-s3: mean of the six per-log medians (ms)")
keys = list(dict.fromkeys(list(det['A']) + list(det['B'])))
for k in keys:
    a = det['A'].get(k); bb = det['B'].get(k)
    fa = f"{st.mean(a)*1e3:6.2f}" if a else "     -"
    fb = f"{st.mean(bb)*1e3:6.2f}" if bb else "     -"
    print(f"  {k:<76} A {fa}  B {fb}")
