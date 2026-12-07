#!/usr/bin/env python3
"""Reproduce the November 29 parameter-review arithmetic, without repo imports.

These are UNPROVED sizing models, not benchmark measurements or security proofs.
The ledger is the all-unique-decoding branch documented in Design Q/q_shape2.py,
with FRONT=392, GF(2^128), and 19-bit grinding before each query round only.
It does not establish the validity of that ledger for the compiled protocol.

Byte categories follow X86_ZOOK/src/pk/qverify_proof.rs::to_bytes: 32-byte hashes,
16-byte cells/salts, merged blinders, 163 front cells, and 8-byte PoW nonces.
Query draws are independent with replacement. Expected size accounts for duplicate
draws and the actual level-0 forest. The maximum is a deterministic bound within
this serializer model, with all draws distinct and maximum multiproof siblings.
No serializer implementation for the new profiles was executed.

Run: python3 -I -B model.py
The JSON output includes every parameter used, to make retuned pads explicit.
"""

from dataclasses import asdict, dataclass
from fractions import Fraction as Q
import json
import math

FIELD = 2**128
FRONT = 392
POW_BITS = 19
FRONT_CELLS = 163


@dataclass
class Level:
    mu: int
    b: int
    c: int
    kap: int
    t: int
    n: int
    k: int


@dataclass
class W2:
    k: int
    n: int
    t: int


def next_power_two(n):
    return 1 << (n - 1).bit_length()


def min_queries(n, k, lam):
    survival = 1 - Q((n - k) // 2, n)
    if survival >= 1:
        raise ValueError("nonpositive unique-decoding radius")
    t = math.ceil(-lam / math.log2(float(survival)))
    # Float estimate only seeds an exact-rational boundary check.
    target = Q(1, 2**lam)
    while survival**t > target:
        t += 1
    while t > 0 and survival**(t - 1) <= target:
        t -= 1
    return t


def level(b, c, n, mu, lam, force_rule2=False):
    kap = 1
    while True:
        rule2 = force_rule2 or kap > (b & -b)
        pad_at = next_power_two(b + c) if rule2 else b + c
        if rule2 and kap > pad_at:
            return None
        k = pad_at + kap
        if k >= n:
            return None
        t = min_queries(n, k, lam)
        if t <= kap:
            return Level(mu, b, c, kap, t, n, k)
        kap = t


def w2_for(levels, lam, fixed_domain=None):
    kap = 1
    while True:
        k = kap + 129 + 2 * sum(x.mu for x in levels)
        n = fixed_domain or next_power_two(4 * k)
        t = min_queries(n, k, lam)
        if t <= kap:
            return W2(k, n, t)
        kap = t


def ledger_bits(levels, w2):
    total = Q(FRONT, FIELD)
    for i, x in enumerate(levels):
        for j in range(1, x.mu + 1):
            total += Q(((1 << x.mu) // (1 << j)) * x.n + 2, FIELD)
        delta = Q((x.n - x.k) // 2, x.n)
        if i + 1 < len(levels):
            total += (1 - delta)**x.t / 2**POW_BITS + Q(1, FIELD)
    last = levels[-1]
    delta = Q((last.n - last.k) // 2, last.n)
    delta2 = Q((w2.n - w2.k) // 2, w2.n)
    total += Q(last.n + w2.n + 1, FIELD)
    total += max((1 - delta)**last.t, (1 - delta2)**w2.t) / 2**POW_BITS
    return -math.log2(float(total))


def max_siblings(n, t):
    if t == 0:
        return 0
    assert 0 < t <= n and n.bit_count() == 1
    height = n.bit_length() - 1
    split_height = (t - 1).bit_length()
    return t * (height - split_height) + (1 << split_height) - t


def forest_max_siblings(parts, t):
    best = [0] + [-10**12] * t
    for part in parts:
        best = [max(best[count - q] + max_siblings(part, q)
                    for q in range(min(count, part) + 1))
                for count in range(t + 1)]
    return best[t]


def forest_parts(n):
    # A suffix of a 16-slice ambient domain decomposes into these aligned trees.
    parts = []
    while n:
        part = n & -n
        parts.append(part)
        n -= part
    return parts


def oracle_bytes(n, t, lanes, parts):
    expected_siblings = sum(
        (part // (1 << layer))
        * ((1 - (1 << layer) / n)**t - (1 - (2 << layer) / n)**t)
        for part in parts for layer in range(part.bit_length() - 1)
    )
    expected_distinct = n * -math.expm1(t * math.log1p(-1 / n))
    leaf_bytes = 16 * lanes + 16
    expected = expected_distinct * leaf_bytes + 32 * expected_siblings
    maximum = t * leaf_bytes + 32 * forest_max_siblings(parts, t)
    return expected, maximum


def proof_bytes(levels, w2):
    nroots = len(forest_parts(levels[0].n)) + len(levels)  # L0 + W2 + later
    fixed = (32 * nroots + 16 * FRONT_CELLS
             + 32 * sum(x.mu for x in levels) + 16
             + 16 * levels[-1].k + 16 * w2.k + 8 * len(levels))
    expected = maximum = fixed
    for i, x in enumerate(levels):
        lanes = (1 << x.mu) + (i == len(levels) - 1)  # merged G_a
        parts = forest_parts(x.n) if i == 0 else [x.n]
        mean, bound = oracle_bytes(x.n, x.t, lanes, parts)
        expected += mean
        maximum += bound
    mean, bound = oracle_bytes(w2.n, w2.t, 2, [w2.n])  # merged W2/G2
    return expected + mean, maximum + bound


def check_shape(levels, w2):
    for i, x in enumerate(levels):
        assert x.t <= x.kap and x.k < x.n
        assert x.k in (x.b + x.c + x.kap, next_power_two(x.b + x.c) + x.kap)
        if i:
            p = levels[i - 1]
            assert x.b * (1 << x.mu) == p.b
            assert x.c == math.ceil((p.k - p.b) / (1 << x.mu))
    assert w2.k - 129 - 2 * sum(x.mu for x in levels) >= w2.t


def fixed_domains(domains):
    for lam in range(80, 100):
        levels = []
        for i, n in enumerate(domains):
            b = 786432 // 16**i
            c = 6 if i == 0 else math.ceil((levels[-1].k - levels[-1].b) / 16)
            levels.append(level(b, c, n, 5 if i == 0 else 4, lam, i == 3))
        w2 = w2_for(levels, lam, 2048)
        if ledger_bits(levels, w2) > 100.5:
            return levels, w2
    raise ValueError("no profile")


def lane_profile(lanes, six):
    for lam in range(80, 100):
        levels = [level(25165824 // lanes, 6, six * 65536 * 64 // lanes,
                        lanes.bit_length() - 1, lam)]
        while levels[-1].k > 512:
            prev = levels[-1]
            chosen = None
            for mu in range(4, 0, -1):
                m = 1 << mu
                if prev.b % m:
                    continue
                b, c = prev.b // m, math.ceil((prev.k - prev.b) / m)
                # Search fixed power-of-two domains. An alternating K -> n -> K
                # fixed point can oscillate near a power-of-two boundary; retain
                # the first domain that actually accommodates its own pads.
                n = next_power_two(4 * (b + c + 1))
                for _ in range(20):
                    chosen = level(b, c, n, mu, lam)
                    if chosen is None:
                        break
                    if n >= 4 * chosen.k:
                        break
                    n *= 2
                else:
                    raise ValueError("domain search did not converge")
                if chosen:
                    break
            if chosen is None:
                break
            levels.append(chosen)
        else:
            w2 = w2_for(levels, lam)
            if ledger_bits(levels, w2) > 100.5:
                return levels, w2
    raise ValueError("no lane profile")


def record(name, levels, w2):
    check_shape(levels, w2)
    expected, maximum = proof_bytes(levels, w2)
    return dict(name=name, levels=[asdict(x) for x in levels], w2=asdict(w2),
                modeled_ledger_bits=ledger_bits(levels, w2),
                expected_proof_bytes=round(expected, 3),
                maximum_proof_bytes_in_serializer_model=maximum,
                l0_encoded_field_cells=levels[0].n * (1 << levels[0].mu),
                l1_encoded_field_cells=levels[1].n * (1 << levels[1].mu))


baseline = [Level(5, 786432, 6, 271, 262, 1310720, 786709),
            Level(4, 49152, 18, 116, 112, 262144, 49286),
            Level(4, 3072, 9, 118, 114, 16384, 3199),
            Level(4, 192, 8, 115, 111, 2048, 371)]
rows = [record("actual_x86_baseline", baseline, W2(274, 2048, 103))]
for name, ns in [
    ("halve_L1_L2_retuned_pads", [1310720, 131072, 8192, 2048]),
    ("L0_rate_two_thirds_retuned_pads", [1179648, 262144, 16384, 2048]),
    ("both_changes_retuned_pads", [1179648, 131072, 8192, 2048]),
]:
    rows.append(record(name, *fixed_domains(ns)))
for lanes, six in [(32, 10), (64, 10), (64, 11), (64, 12), (16, 8)]:
    rows.append(record(f"lane_sweep_{lanes}_lanes_{six}_sixteenths", *lane_profile(lanes, six)))
print(json.dumps(dict(status="unproved model only; no new prover measured",
                      pow_bits_per_query_round=POW_BITS, rows=rows), indent=2))
