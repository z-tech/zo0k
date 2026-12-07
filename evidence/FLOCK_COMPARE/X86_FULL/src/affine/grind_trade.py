#!/usr/bin/env python3
"""T7 control: what the zx6-comb byte headroom buys as query-grinding relief, with and without ledger changes.
MODEL ARITHMETIC; times are ESTIMATES (0.39 ms per measured 19-bit round, x 2^(p-19)).  Per-round pow vectors."""
import itertools, sys, pathlib
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import affine_ledger as a

COMB = a.COMB
ref = a.solve(a.Cfg("ref", 786432, 9, COMB))["levels"]
print("pow vector (Q0..Q3) | fold convention | queries | W2 | bits | max28 | est grinding+query dt ms")
res = []
for fm, aff in (("model", (False,) * 4), ("jo26", (False,) * 4), ("model", (True,) * 4)):
    for pv in itertools.product((19, 18, 17, 16), repeat=4):
        cfg = a.Cfg("g", 786432, 9, COMB, fold_mode=fm, affine=aff)
        best = None
        for lam in range(80, 95):
            r = a.build(cfg, lam)
            if r is None:
                continue
            lv, w2 = r
            bits, _, _ = a.ledger(cfg, lv, w2, list(pv))
            if bits > a.TARGET:
                _, mx = a.proof_bytes(cfg, lv, w2)
                best = (lam, lv, w2, bits, mx)
                break
        if best is None:
            continue
        lam, lv, w2, bits, mx = best
        if mx >= a.CAP:
            continue
        dt = sum(a.GRIND19 * (2.0 ** (p - 19) - 1) for p in pv)
        dt += (a.KUPD1_320 + a.OANS0_320) * (lv[0].t - ref[0].t) / 320 + a.KUPD2_156 * (lv[1].t - ref[1].t) / 156 \
            + a.KUPD3_114 * (lv[2].t - ref[2].t) / 114
        if aff[1]:
            dt += 2.49
        res.append((round(dt, 2), pv, fm + ("+affine" if aff[0] else ""), [x.t for x in lv], w2.t, round(bits, 3), mx))
for fam in ("model", "jo26", "model+affine"):
    sel = sorted([r for r in res if r[2] == fam])[:4]
    for r in sel:
        print(r[1], r[2], r[3], r[4], r[5], r[6], r[0])
