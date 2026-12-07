import sys, pathlib
M = {"__name__": "m"}
src = pathlib.Path(sys.argv[1]).read_text().split("\nbaseline = [")[0]
exec(compile(src, "model", "exec"), M)
lv, w2 = M["fixed_domains"]([1179648, 262144, 16384, 2048])
print("levels", lv); print("w2", w2)
e, mx = M["proof_bytes"](lv, w2); print("total exp/max", round(e), mx)
for i, x in enumerate(lv):
    lanes = (1 << x.mu) + (i == len(lv) - 1)
    parts = M["forest_parts"](x.n) if i == 0 else [x.n]
    print("O_%d" % i, [round(v) for v in M["oracle_bytes"](x.n, x.t, lanes, parts)], "lanes", lanes)
print("W2|G2", [round(v) for v in M["oracle_bytes"](w2.n, w2.t, 2, [w2.n])])
print("terminal u_a+u2 B", 16 * (lv[-1].k + w2.k))
print("salts (max distinct) B", 16 * (sum(x.t for x in lv) + w2.t))
