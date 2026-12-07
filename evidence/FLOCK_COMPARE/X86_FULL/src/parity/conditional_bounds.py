"""Sizing checks using the reference scalar unique-decoding ledger.

Assumes the revealed-claim reduction and the original grinding model. The extra
128/q allowance for batching opened claims is conditional on the challenge
being sampled after those claims, with residual polynomial degree at most 128.
This calculation does not establish either reduction or Fiat–Shamir security.
"""
from math import log2
from geometry import screen

profiles = [
    ((5, 4, 4, 4), (17 << 16, 1 << 17, 1 << 14, 1 << 11), 18),
    ((5, 4, 5), (17 << 16, 1 << 17, 1 << 14), 19),
]

for mus, domains, grinding in profiles:
    max_bytes, queries = screen(mus, domains, grinding)
    field = 2**128
    error = (247 + 2**12 + 19 + 128) / field
    rows = 786432
    for i, (mu, n, t) in enumerate(zip(mus, domains, queries)):
        if i:
            rows //= 1 << mu
        radius = (n - rows) // 2
        error += ((2**mu - 1) * n + 2 * mu) / field
        error += (1 - radius / n)**t / 2**grinding
        if i + 1 < len(domains):
            error += (t + 1) / field
    error += (domains[-1] + 2) / field
    print(f'{len(domains)} stages, queries {queries}, max {max_bytes} bytes, '
          f'conditional arithmetic {-log2(error):.3f} bits')
