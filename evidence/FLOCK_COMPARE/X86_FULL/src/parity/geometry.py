"""Screen revealed AG profiles with the existing unique-decoding query and binary Merkle models."""
from functools import cache
from itertools import product
from math import ceil, log2
from pathlib import Path

base = Path(__file__).resolve().parents[3] / 'X86_REASSESS/parameter-model/model.py'
# The reference model also runs a parameter sweep at module scope.
namespace = {}
exec(base.read_text().split('baseline = [')[0], namespace)
siblings = cache(namespace['forest_max_siblings'])

def screen(mus, domains, pow_bits):
    rows = 786432
    byte_count = (158 + 78 + 3 + 18 + 1 + 128) * 16
    queries = []
    for i, (mu, n) in enumerate(zip(mus, domains)):
        if i:
            if rows % (1 << mu):
                return
            rows //= 1 << mu
        if n - rows < 2:
            return
        # Each query term <= 2^-104. Retain the incumbent field-size/folding terms.
        t = ceil((104-pow_bits) / -log2(1 - ((n-rows)//2)/n))
        if t > n:
            return
        parts = tuple(namespace['forest_parts'](n)) if i == 0 else (n,)
        byte_count += 28*(len(parts)+siblings(parts,t)) + (16<<mu)*t + 32*mu + 8
        queries.append(t)
        if byte_count > 500000:
            return
    byte_count += 16*rows
    if byte_count <= 500000:
        return byte_count, tuple(queries)

if __name__ == '__main__':
    for n0 in (8<<17,17<<16,9<<17):
        for count in (2,3,4):
            survivors=[]
            for other in product((3,4,5,6),repeat=count-1):
                mus=(5,)+other
                rows=786432
                minima=[]
                for mu in other:
                    rows//=1<<mu
                    minima.append(rows.bit_length())
                for ds in product(*(range(k,k+4) for k in minima)):
                    domains=(n0,)+tuple(1<<d for d in ds)
                    for pw in (16,18,19):
                        v=screen(mus,domains,pw)
                        if v:
                            work=sum((1<<m)*n for m,n in zip(mus[1:],domains[1:]))
                            survivors.append((work,pw,v[0],other,ds,v[1]))
            print(n0,count, sorted(survivors)[:3],flush=True)
