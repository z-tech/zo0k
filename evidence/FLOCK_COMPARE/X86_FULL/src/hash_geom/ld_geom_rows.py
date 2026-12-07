#!/usr/bin/env python3
"""Reproduce NEXT_IDEAS.txt Track-3 LD-geometry rows (MODEL ARITHMETIC, not a proof, not a measurement).

ld_model.solve(16, 8, None, .035, 2, 'printed', domains=...) after setting the AG front terms
(FRONT = 247 + 2^12 + 19, FRONT_CELLS = 257) and replacing build()'s hard-coded first-level carried-row
count 6 with ceil(257/lanes) (17 at 16 lanes, 9 at 32 lanes). Also reports 28-byte-hash maxima
(max32 - 4 * roots_and_siblings) using the model's own forest functions.
"""
import importlib.util, inspect, json, math, pathlib, sys
HERE = pathlib.Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("ld_model", HERE.parents[1] / "ld_model.py")
ld = importlib.util.module_from_spec(spec); spec.loader.exec_module(ld)
M = ld.M
M["FRONT"] = 247 + 2**12 + 19; M["FRONT_CELLS"] = 257; ld.FRONT = M["FRONT"]
src = inspect.getsource(ld.build).replace("make_level(25165824 // lanes, 6, n0", "make_level(25165824 // lanes, -(-257 // lanes), n0")
assert "-(-257 // lanes)" in src
exec(compile(src, "build_patched", "exec"), ld.__dict__)

def hashes(levels, w2):
    roots = len(M['forest_parts'](levels[0].n)) + len(levels)
    h = roots + M['forest_max_siblings']([w2.n], w2.t)
    for i, x in enumerate(levels):
        parts = M['forest_parts'](x.n) if i == 0 else [x.n]
        h += M['forest_max_siblings'](parts, x.t)
    return h

def row(lanes, six, eta0, eta_r, tood, doms):
    r = ld.solve(lanes, six, eta0, eta_r, tood, 'printed', domains=doms)
    if r is None:
        return dict(lanes=lanes, six=six, domains=doms, result=None)
    lv, w2 = ld.build(lanes, six, eta0, eta_r, tood, r['lam_q'], doms)
    ld.choose_gf(lv, 'printed')
    h = hashes(lv, w2)
    r['roots_and_siblings'] = h
    r['max28'] = r['maximum'] - 4 * h
    r['total_cells'] = r['l0_cells'] + r['later_cells']
    r['dims'] = [x.k for x in lv]; r['c'] = [x.c for x in lv]; r['kap'] = [x.kap for x in lv]
    return r

if __name__ == '__main__':
    rows = [
        row(16, 8, None, .035, 2, [2097152, 262144, 32768, 4096]),
        row(16, 8, None, .035, 2, [2097152, 262144, 16384, 4096]),
        row(32, 9, None, .035, 2, [1179648, 131072, 8192, 2048]),   # cross-check: LD_IMPL-like shape (t_ood 2)
        row(32, 9, None, None, 1, [1179648, 262144, 16384, 2048]),  # cross-check: AG all-UD control
        row(32, 9, None, None, 1, [1179648, 131072, 16384, 2048]),  # cross-check: halved L1 UD
    ]
    for r in rows:
        keep = {k: r.get(k) for k in ('lanes','sixteenths','domains','queries','w2_t','fold_grind','lists','bits',
                'expected','maximum','max28','roots_and_siblings','l0_cells','later_cells','total_cells','grind_ms_est','dims','c','kap')}
        print(json.dumps(keep))
