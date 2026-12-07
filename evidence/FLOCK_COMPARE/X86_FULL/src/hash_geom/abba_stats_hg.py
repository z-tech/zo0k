"""Summarise logs/hash_geom/abba-s1..s4 (A = zx6-ag, H = zx6-hg, L = zx6-ld). Per-log medians are the harness's MEDIAN lines."""
import re, sys, glob, os, statistics as st
E = sys.argv[1]
arms = {'zx6-ag': 'A', 'zx6-hg': 'H', 'zx6-ld': 'L'}
agg = {a: {} for a in 'AHL'}; det = {a: {} for a in 'AHL'}
for sess in sorted(glob.glob(f'{E}/abba-s*')):
    row = []
    for f in sorted(glob.glob(f'{sess}/time-*.log')):
        t = open(f).read(); arm = arms[re.search(r'time-\d-(zx6-\w+)\.log', f).group(1)]
        g = lambda p: float(re.search(p, t, re.M).group(1))
        tot, op, ver = g(r'MEDIAN TOTAL seed -> proof file\s+([\d.]+) s'), g(r'MEDIAN opening\s+([\d.]+) s'), g(r'MEDIAN verifier .*?\s([\d.]+) s \(min')
        com = g(r'MEDIAN level-0 commitment\s+([\d.]+) s')
        bmin, bmax = map(int, re.search(r'proof bytes: min (\d+) max (\d+)', t).group(1, 2))
        ok = 'all proofs verified, all self-checks true: true' in t and 'RESULT time: PASS' in t
        dist = int(re.search(r'disturbed .*?\) (\d+)', t).group(1))
        for k, v in (('total', tot), ('opening', op), ('verifier', ver), ('commit', com), ('bmin', bmin), ('bmax', bmax)): agg[arm].setdefault(k, []).append(v)
        for nm, val in re.findall(r'^\s{5}(\S.*?)\s+([\d.]+)  \([\d.]+, [\d.]+\)$', t, re.M): det[arm].setdefault(nm.strip(), []).append(float(val))
        row.append(f"{arm} {tot*1e3:6.1f}{'' if ok else ' FAIL'}{'' if dist == 0 else f' dist{dist}'}")
    print(os.path.basename(sess), ' | '.join(row))
print("\nmean of the per-log medians (8 logs per arm), ms:")
for k in ('total', 'commit', 'opening', 'verifier'):
    a, h, l = (st.mean(agg[x][k]) * 1e3 for x in 'AHL')
    print(f"  {k:9} A {a:7.2f}  H {h:7.2f}  L {l:7.2f}   H-A {h-a:+6.2f}  L-A {l-a:+6.2f}  H-L {h-l:+6.2f}")
for x in 'AHL':
    d = [b - a for a, b in zip(agg['A']['total'], agg[x]['total'])]
print("  per-session paired H-A (mean of the session's 2 H minus 2 A):", [round(1e3*(st.mean(agg['H']['total'][2*i:2*i+2]) - st.mean(agg['A']['total'][2*i:2*i+2])), 2) for i in range(len(agg['A']['total'])//2)])
print("  per-session paired L-A:", [round(1e3*(st.mean(agg['L']['total'][2*i:2*i+2]) - st.mean(agg['A']['total'][2*i:2*i+2])), 2) for i in range(len(agg['A']['total'])//2)])
for x in 'AHL': print(f"  proof bytes {x}: {min(agg[x]['bmin'])}-{max(agg[x]['bmax'])}")
print("\nopening detail (mean of per-log medians, ms):")
for k in dict.fromkeys(list(det['A']) + list(det['H']) + list(det['L'])):
    f = lambda x: f"{st.mean(det[x][k])*1e3:6.2f}" if k in det[x] else "     -"
    print(f"  {k:<76} A {f('A')}  H {f('H')}  L {f('L')}")
