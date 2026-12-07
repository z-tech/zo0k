#!/usr/bin/env python3
"""AG skip: re-derive the sizing-model ledger for the AG profile (9 carried level-0 rows, 257 front cells).
UNPROVED MODEL ARITHMETIC (same status as model.py). Model functions are executed unchanged; only FRONT (the front-end
error numerator over |F|) is replaced: the skip round's ~(126 + 19) is replaced by the AG certificate bound
2^-116 * 2^128 = 2^12 (plus 19 for the pins), keeping the other front-end terms (392 - 145 = 247)."""
import pathlib, math
HERE = pathlib.Path(__file__).resolve().parent
MODEL = HERE.parents[1] / "X86_REASSESS" / "parameter-model" / "model.py"
M = {"__name__": "m"}
exec(compile(MODEL.read_text().split("\nbaseline = [")[0], str(MODEL), "exec"), M)
def profile(c0, front):
    M["FRONT"] = front
    for lam in range(80, 100):
        levels = []
        for i, n in enumerate([1179648, 262144, 16384, 2048]):
            b = 786432 // 16**i
            c = c0 if i == 0 else math.ceil((levels[-1].k - levels[-1].b) / 16)
            levels.append(M["level"](b, c, n, 5 if i == 0 else 4, lam, i == 3))
        w2 = M["w2_for"](levels, lam, 2048)
        if M["ledger_bits"](levels, w2) > 100.5:
            return levels, w2
for name, c0, front in [("RS today (control)", 6, 392), ("AG: c0 = 9, RS front term", 9, 392), ("AG: c0 = 9, AG round 2^-116", 9, 247 + 2**12 + 19)]:
    lv, w2 = profile(c0, front)
    M["FRONT"] = front
    e, mx = M["proof_bytes"](lv, w2)
    extra = 94 * 16 if c0 == 9 else 0  # 94 more front cells than FRONT_CELLS=163 in the serializer model
    print(f"{name:<30} queries {[x.t for x in lv]} W2 {w2.t}  K0 {lv[0].k}  bits {M['ledger_bits'](lv, w2):.3f}  "
          f"expected {e + extra:.0f} B  max {mx + extra} B  (+{extra} B front cells)")
