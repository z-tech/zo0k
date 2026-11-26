"""Evaluate ArkLib's raw DKT26 exception count E0 = johnsonExceptionCount n D A eta
(ArkLib 51a35e41, HiddenDerivative/Parameters/Johnson/FiniteBounds.lean:66-108), as used by
CodingTheory.rs_mcaError_le_johnsonExceptionCount (ProximityGap/CapacityBounds.lean:192-200):

  mcaError(AffineLine, RS[domain, k], 1 - (sqrt((k-1)/n) + eta)) <= min 1 (E0 / |F|),
  D = k - 1, A = ceil((sqrt(D/n) + eta) * n).

Sanity numbers only (not the study's parameter sweep). High-precision Decimal; ceilings are
taken on 80-digit values, so exact-boundary ties could in principle round wrongly.
Usage: python3 -I johnson_count.py
"""
from decimal import Decimal as Dec, getcontext
import math

getcontext().prec = 80


def ceil(x: Dec) -> int:
    return int(x.to_integral_value(rounding="ROUND_CEILING"))


def E0(n: int, D: int, eta: Dec):
    rho = Dec(D) / Dec(n)
    s = rho.sqrt()
    a = s + eta
    A = ceil(a * n)
    m = max(ceil(s / (2 * eta)), 3)
    t = Dec(m) + Dec(1) / 2
    mu = ceil(t / s) - 1
    h = ceil(t * t / (3 * rho)) - 1
    theta = Dec(n - D) / Dec(A - D)
    e0 = Dec(max(2 * mu - 1, 0)) * h + theta * (h + mu + 4 * D * mu * h) + Dec(max(n - D - 1, 0)) * mu
    closed = Dec(8) / 3 * n * t ** 3 / rho  # johnsonExceptionCount_lt_closed
    return dict(rho_minus=rho, delta=1 - a, A=A, m=m, mu=mu, h=h, E0=e0, closed=closed)


def log2(x: Dec) -> float:
    return math.log2(float(x))


if __name__ == "__main__":
    print("rate  n      delta    UDR(1-r)/2  Johnson 1-sqrt(r-)  m   log2 E0   log2(E0/2^128)  log2(closed)")
    for inv in (2, 4, 8):
        for logn in (12, 16, 20, 24):
            n = 2 ** logn
            K = n // inv
            D = K - 1
            udr = (1 - Dec(K) / n) / 2
            j = 1 - (Dec(D) / n).sqrt()
            # radii: 25%, 50%, 75%, 90% of the way from UDR to Johnson
            for frac in (Dec("0.25"), Dec("0.5"), Dec("0.75"), Dec("0.9")):
                delta = udr + frac * (j - udr)
                eta = 1 - (Dec(D) / n).sqrt() - delta
                r = E0(n, D, eta)
                print(f"1/{inv}  2^{logn}  {float(r['delta']):.4f}   {float(udr):.4f}      {float(j):.4f}            "
                      f"{r['m']:>3} {log2(r['E0']):8.2f}  {log2(r['E0']) - 128:8.2f}        {log2(r['closed']):8.2f}")
