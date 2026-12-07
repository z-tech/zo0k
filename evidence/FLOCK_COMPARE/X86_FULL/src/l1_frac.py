import sys, pathlib
M = {"__name__": "m"}
exec(compile(pathlib.Path(sys.argv[1]).read_text().split("\nbaseline = [")[0], "model", "exec"), M)
# L1 domain as a union of sixteenths of 2^18 (power-of-two trees as at level 0); UD as in the model
orig = M["proof_bytes"]
def pb(levels, w2):
    nroots = len(M["forest_parts"](levels[0].n)) + len(M["forest_parts"](levels[1].n)) - 1 + len(levels)
    fixed = (32 * nroots + 16 * M["FRONT_CELLS"] + 32 * sum(x.mu for x in levels) + 16 + 16 * levels[-1].k + 16 * w2.k + 8 * len(levels))
    e = m = fixed
    for i, x in enumerate(levels):
        lanes = (1 << x.mu) + (i == len(levels) - 1)
        parts = M["forest_parts"](x.n) if i <= 1 else [x.n]
        a, b = M["oracle_bytes"](x.n, x.t, lanes, parts); e += a; m += b
    a, b = M["oracle_bytes"](w2.n, w2.t, 2, [w2.n])
    return e + a, m + b
for six in (16, 14, 12, 10):
    lv, w2 = M["fixed_domains"]([1179648, six * 16384, 16384, 2048])
    e, m = pb(lv, w2)
    print(six, "sixteenths of 2^18: t", [x.t for x in lv], "W2t", w2.t, "exp", round(e), "max", m, "L1 cells %.2fM" % (lv[1].n * 16 / 1e6))
