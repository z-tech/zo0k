#!/usr/bin/env python3
"""Proposed AG/UD profiles: serializer arithmetic only, not security or timings.

The existing error model is unchanged except for the documented AG front term.
Changing Merkle digest length needs a NEW commitment/compilation argument; the
reported model bits do not include it. No prover or verifier is modified here.
"""
import json
import math
from pathlib import Path

model = Path(__file__).resolve().parents[2] / 'X86_REASSESS/parameter-model/model.py'
m = {'__name__': 'proposed_model'}
exec(compile(model.read_text().split('\nbaseline = [')[0], str(model), 'exec'), m)
m['FRONT'] = 247 + 2**12 + 19
m['FRONT_CELLS'] = 257


def count(name, domains):
    for lam in range(80, 100):
        levels = []
        for i, n in enumerate(domains):
            b = 786432 // 16**i
            c = 9 if i == 0 else math.ceil((levels[-1].k - levels[-1].b) / 16)
            levels.append(m['level'](b, c, n, 5 if i == 0 else 4, lam, i == 3))
        w2 = m['w2_for'](levels, lam, 2048)
        bits = m['ledger_bits'](levels, w2)
        if bits > 100.5:
            break
    else:
        raise ValueError('no profile')
    m['check_shape'](levels, w2)
    roots = len(m['forest_parts'](levels[0].n)) + len(levels)
    hashes = roots + m['forest_max_siblings']([w2.n], w2.t)
    for i, level in enumerate(levels):
        parts = m['forest_parts'](level.n) if i == 0 else [level.n]
        hashes += m['forest_max_siblings'](parts, level.t)
    _, size32 = m['proof_bytes'](levels, w2)
    return dict(name=name, domains=domains, queries=[x.t for x in levels],
                modeled_bits_excluding_hash_change=bits,
                max32_bytes=size32, max28_bytes=size32-4*hashes,
                max_roots_and_siblings=hashes,
                l0_cells=levels[0].n*(1 << levels[0].mu),
                later_cells=sum(x.n*(1 << x.mu) for x in levels[1:]))


if __name__ == '__main__':
    rows = [
        count('AG current domains', [1179648, 262144, 16384, 2048]),
        count('AG half L1, all UD', [1179648, 131072, 16384, 2048]),
        count('AG L0 35/64, all UD', [35*32768, 262144, 16384, 2048]),
        count('AG L0 17/32, all UD', [17*65536, 262144, 16384, 2048]),
    ]
    print(json.dumps(rows, indent=2))
