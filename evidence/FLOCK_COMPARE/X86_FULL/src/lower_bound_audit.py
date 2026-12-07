#!/usr/bin/env python3
"""Restricted-model bounds and numerical audit; no prover/server benchmark.

The Hamming obstruction and sampling comparisons below use integer arithmetic.
Sampling figures certify only the stated independent-coordinate miss model,
not complete cryptographic soundness or a universal query lower bound.
"""
import json
import math
from fractions import Fraction


def minimum_queries(epsilon, bits):
    """Smallest t with (1-epsilon)^t <= 2^-bits, exactly."""
    a = epsilon.denominator - epsilon.numerator
    b = epsilon.denominator
    def passes(t):
        return (pow(a, t) << bits) <= pow(b, t)
    lo, hi = 0, 1
    while not passes(hi):
        hi *= 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if passes(mid):
            hi = mid
        else:
            lo = mid
    assert passes(hi) and not passes(hi - 1)
    return hi


def audit():
    # Body-only K is a relaxation: adding actual pads/coins strengthens bound.
    n, k = 1179648, 786432
    radius = (616 * n + 9999) // 10000  # ceil(.0616 n)
    coefficient = math.comb(n, radius)
    # If d >= 2 radius + 1, disjoint Hamming balls require
    # 2^K * sum_{j<=radius} C(N,j) <= 2^N. One term already violates it.
    obstruction = coefficient > (1 << (n - k))
    assert obstruction
    rows = []
    for name, delta in [
        ("RS illustrative distance", Fraction(1, 3)),
        ("binary RAA supplied distance", Fraction(19, 100)),
        ("large-field RAA supplied distance", Fraction(1, 2)),
        ("chosen-block BAA supplied distance", Fraction(3, 10)),
    ]:
        row = {"name": name, "delta": str(delta)}
        for bits in (81, 84):
            row[str(bits)] = {
                "half_distance_queries": minimum_queries(delta / 2, bits),
                "third_distance_queries": minimum_queries(delta / 3, bits),
                # Idealized zero-slack agreement=(1-delta)^(1/3).
                # Finite-field MCA error, agreement loss and composition
                # are NOT included. Raise inequality to cube for arithmetic.
                "cube_root_agreement_queries": minimum_queries(delta, 3 * bits),
            }
        rows.append(row)
    # Internal consistency checks against the supplied Dec 2 table.
    assert rows[1]["81"]["half_distance_queries"] == 563
    assert rows[1]["81"]["third_distance_queries"] == 859
    assert rows[2]["81"]["half_distance_queries"] == 196
    assert rows[2]["81"]["third_distance_queries"] == 308
    assert rows[3]["81"]["half_distance_queries"] == 346
    assert rows[3]["81"]["third_distance_queries"] == 533
    return {
        "scope": "conditional mathematical counts; no wall-time lower bound",
        "binary_bit_plane_Hamming_certificate": {
            "N": n, "K_at_least": k, "radius": radius,
            "binomial_bit_length": coefficient.bit_length(),
            "available_sphere_exponent_N_minus_K": n - k,
            "binomial_exceeds_2_to_N_minus_K": obstruction,
            "therefore_distance_at_most": 2 * radius,
            "relative_distance_at_most": 2 * radius / n,
            "restriction": "binary code, or identical binary matrix on each field bit plane",
        },
        "singleton": {
            "N": n, "K": k, "distance_at_most": n - k + 1,
            "body_expansion": n / k,
        },
        "sampling_arithmetic_not_full_security": rows,
        "cube_root_formula_scope": "zero-slack screen only; finite MCA terms, agreement loss, ZK and Fiat-Shamir not counted",
        "fixed_hash_layout_counts": {
            "leaf_payload_bytes": 512, "leaf_salt_bytes": 16,
            "BLAKE3_compressions_per_leaf": 9,
            "total_compressions_formula": "10*leaves - number_of_tree_roots",
            "current_576MiB_leaves": 576 * 2**20 // 512,
            "RAA_1536MiB_leaves": 1536 * 2**20 // 512,
            "scope": "existing full-leaf binary forest and black-box compression construction",
        },
        "hash_ablation_audit_ms": {
            "real_pass_same_stub_table": 31.3,
            "transform_only": 18.2,
            "hash_only_cold_rows": 20.9,
            "isolated_sum_minus_fused": round(18.2 + 20.9 - 31.3, 1),
            "RAA_scaled_hash_stub_estimate": 20.9 * 1536 / 576,
            "is_hardware_lower_bound": False,
        },
    }


if __name__ == "__main__":
    print(json.dumps(audit(), indent=2))
