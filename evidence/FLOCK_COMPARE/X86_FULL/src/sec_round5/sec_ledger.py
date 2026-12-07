#!/usr/bin/env python3
"""T4-T6 combined ledger for zx6-comb (SEC_MERKLE28.md section 6). MODEL ARITHMETIC, not a proof.

IOP part: model.py's ledger_bits terms, run unchanged on the zx6-comb profile (domains [1179648, 131072, 16384, 2048],
32 lanes, all UD, 19-bit query grinding, K0 = 786,761, W2 2048 points) with the AG front numerator of
proposed_hash_budget.py (247 + 2^12 + 19). Printed term by term, then the exact AG certificate term 2248/n for comparison.
Compiled part (SEC_MERKLE28.md Lemmas H2-H5): functions of the adversary's query budget q.
Run: python3 -I -B sec_ledger.py
"""
from fractions import Fraction as Q
from pathlib import Path
import math

model = Path(__file__).resolve().parents[3] / 'X86_REASSESS/parameter-model/model.py'
m = {'__name__': 'sec_ledger_model'}
exec(compile(model.read_text().split('\nbaseline = [')[0], str(model), 'exec'), m)
m['FRONT'] = 247 + 2**12 + 19
m['FRONT_CELLS'] = 257
FIELD, POW = m['FIELD'], m['POW_BITS']
DOMAINS = [1179648, 131072, 16384, 2048]

for lam in range(80, 100):
    levels = []
    for i, n in enumerate(DOMAINS):
        b = 786432 // 16**i
        c = 9 if i == 0 else math.ceil((levels[-1].k - levels[-1].b) / 16)
        levels.append(m['level'](b, c, n, 5 if i == 0 else 4, lam, i == 3))
    w2 = m['w2_for'](levels, lam, 2048)
    if m['ledger_bits'](levels, w2) > 100.5:
        break
m['check_shape'](levels, w2)
terms = [('front end (model numerator 247 + 4096 + 19)', Q(m['FRONT'], FIELD))]
for i, x in enumerate(levels):
    for j in range(1, x.mu + 1):
        terms.append((f'L{i} fold round {j}', Q(((1 << x.mu) // (1 << j)) * x.n + 2, FIELD)))
    d = Q((x.n - x.k) // 2, x.n)
    if i + 1 < len(levels):
        terms.append((f'L{i} query round (t={x.t}, /2^{POW})', (1 - d)**x.t / 2**POW))
        terms.append((f'L{i} zeta batching', Q(1, FIELD)))
last = levels[-1]
d, d2 = Q((last.n - last.k) // 2, last.n), Q((w2.n - w2.k) // 2, w2.n)
terms.append(('terminal (gamma, base)', Q(last.n + w2.n + 1, FIELD)))
terms.append((f'terminal query round (max(L3 t={last.t}, W2 t={w2.t}), /2^{POW})', max((1 - d)**last.t, (1 - d2)**w2.t) / 2**POW))
tot = sum(t for _, t in terms)
print('profile:', [(x.n, x.k, x.kap, x.t) for x in levels], 'W2', (w2.n, w2.k, w2.t))
for name, t in terms:
    print(f'  {name:<62} 2^{math.log2(float(t)):8.3f}')
print(f'  {"SUM (per-query error of the IOP, model convention)":<62} 2^{math.log2(float(tot)):8.3f}  -> {-math.log2(float(tot)):.4f} bits')
assert abs(-math.log2(float(tot)) - m['ledger_bits'](levels, w2)) < 1e-9

n_ag = 2**128 - 2**92
print(f'AG round exact certificate term 2248/n (n >= 2^128 - 2^92): 2^{math.log2(2248 / n_ag):.3f} (model uses 2^12/2^128 = 2^-116)')
# modulo bias of index = lo mod n at L0 (n not a power of two): per-query factor (1 + n/2^64) on the survival probability
x0 = levels[0]
fac = (1 + x0.n / 2**64)**x0.t
print(f'L0 query-index modulo bias: multiplicative factor on the L0 query term <= {fac:.3e} - 1 = 2^{math.log2(fac - 1):.2f}')
# sampler: completeness failure only (exhaustion -> verifier rejects)
print(f'AG sampler exhaustion (completeness only): (31/32)^4096 = 2^{4096 * math.log2(31 / 32):.1f}')

# compiled-layer terms (SEC_MERKLE28.md): leaves and honest compression counts
lanes = [32, 16, 16, 17]
leaves = DOMAINS + [2048]
row_bytes = [16 * l for l in lanes] + [32]
comp = 0
for nl, rb in zip(leaves, row_bytes):
    blocks = math.ceil((rb + 16) / 64)
    comp += nl * blocks + (nl - (2 if nl == 1179648 else 1))
N = sum(leaves)
print(f'leaves in all trees N = {N} = 2^{math.log2(N):.3f}; honest prover node/leaf compressions about {comp:,} = 2^{math.log2(comp):.2f}')
for lq in (64, 80, 100, 112):
    q = 2.0**lq
    iop = q * float(tot)
    bind = 4 * q * q / 2**224
    hide = q * N / 2**128
    print(f'  q = 2^{lq:<3}: IOP q*eps = 2^{math.log2(iop):8.2f}   Merkle binding 4q^2/2^224 = 2^{math.log2(bind):8.2f}   '
          f'ZK salt-guess qN/2^128 = 2^{math.log2(hide):7.2f}   ratio binding/IOP = 2^{math.log2(bind / iop):7.2f}')
