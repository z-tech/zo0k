# H02 (r2) independent exact-rational recomputation of V03.closedForm (Σκ) at the exhibited profiles
# and at the H02 tiny shape. Shapes copied from Bizook/Capstone/TargetsProfiles.lean; formula =
# G06R2.V03.closedForm (TargetsRev2.lean l.2033); ca = caOf mode (factor1: n, columnUnion: w*n);
# ca2 = n2; |F| = 2^128. Run: python3 -I evidence/H02/r2/ledger_recompute.py
from fractions import Fraction as Fr
import math

F = 2 ** 128


def lv(mu, B, k, C, n, rad, t):
    return dict(mu=mu, B=B, k=k, C=C, n=n, rad=rad, t=t)


prof = {
    'smr16': ([lv(4, 4096, 152, 0, 16384, 6068, 152), lv(4, 256, 137, 10, 2048, 822, 137)],
              dict(k2=131, n2=1024, rad2=436, t2=127)),
    'smr19': ([lv(4, 32768, 151, 0, 131072, 49076, 151), lv(4, 2048, 125, 10, 16384, 7100, 125),
               lv(4, 128, 125, 9, 2048, 893, 124)], dict(k2=147, n2=1024, rad2=424, t2=133)),
    'smr20': ([lv(4, 65536, 151, 0, 262144, 98228, 151), lv(4, 4096, 124, 10, 32768, 14269, 124),
               lv(4, 256, 138, 9, 2048, 822, 138)], dict(k2=147, n2=1024, rad2=424, t2=133)),
    'smr23': ([lv(4, 524288, 151, 1, 2097152, 786356, 151), lv(4, 32768, 123, 10, 262144, 114621, 123),
               lv(4, 2048, 125, 9, 16384, 7101, 125), lv(4, 128, 125, 9, 2048, 893, 124)],
              dict(k2=131, n2=1024, rad2=428, t2=131)),
    'smr24': ([lv(4, 1048576, 151, 1, 4194304, 1572788, 151), lv(4, 65536, 123, 10, 524288, 229309, 123),
               lv(4, 4096, 124, 9, 32768, 14269, 124), lv(4, 256, 138, 9, 2048, 822, 138)],
              dict(k2=131, n2=1024, rad2=428, t2=131)),
    'smr24fb': ([lv(4, 1048576, 152, 1, 4194304, 1572787, 152), lv(4, 65536, 125, 10, 524288, 229308, 125),
                 lv(4, 4096, 125, 9, 32768, 14269, 125), lv(4, 256, 140, 9, 2048, 821, 140)],
                dict(k2=132, n2=1024, rad2=428, t2=132)),
    # H02 tiny shape (p = q = 1, ell = 1): one level, mu = 0
    'tiny': ([lv(0, 256, 140, 0, 2048, 826, 140)], dict(k2=130, n2=1024, rad2=445, t2=130)),
}


def ca(mode, l, w):
    return l['n'] if mode == 'factor1' else w * l['n']


def closed(mode, levels, aux, ell):
    tot = Fr(4 * ell + 5, F)
    for l in levels:
        for j in range(l['mu']):
            tot += Fr(ca(mode, l, 2 ** (l['mu'] - (j + 1))) + 2, F)
    for l in levels[:-1]:
        tot += Fr(l['n'] - l['rad'], l['n']) ** l['t'] + Fr(1, F)
    last = levels[-1]
    tot += Fr(ca(mode, last, 1) + aux['n2'] + 1, F)
    tot += max(Fr(last['n'] - last['rad'], last['n']) ** last['t'],
               Fr(aux['n2'] - aux['rad2'], aux['n2']) ** aux['t2'])
    return tot


def lg(x):
    return math.log2(x.numerator) - math.log2(x.denominator)


for name, ell in [('smr16', 16), ('smr19', 19), ('smr20', 20), ('smr23', 23), ('smr24', 24),
                  ('smr24fb', 24), ('tiny', 1)]:
    levels, aux = prof[name]
    for m in ['factor1', 'columnUnion']:
        c = closed(m, levels, aux, ell)
        print(f"{name:8s} ell={ell:2d} {m:12s} sum*2^100={float(c * 2 ** 100):.6f} "
              f"log2={lg(c):.4f} <=2^-100: {c <= Fr(1, 2 ** 100)}")
