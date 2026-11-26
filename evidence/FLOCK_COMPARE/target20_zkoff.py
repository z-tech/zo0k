# What-if: packed Bizook with zero knowledge switched off, evaluated with the FLOCK_COMPARE model (read-only import).
import importlib.util, sys, copy, math
sys.dont_write_bytecode = True
D = "/Users/zitek/Documents/GitHub/bizook/evidence/FLOCK_COMPARE/"
sys.path.insert(0, D)
spec = importlib.util.spec_from_file_location("model", D + "model.py"); M = importlib.util.module_from_spec(spec); spec.loader.exec_module(M)
E1 = M.E1
def strip(Pf):
    P = copy.deepcopy(Pf)
    for s in P["stages"]:
        s["K"] = s["B"]          # no pads, no carried pad images
    P["coins"] = 0
    return P
def rows_dict(rows): return {r["name"]: r["sec"] for r in rows}
cfgs = [("A: 16 cols, rate 1/4 (SPEC rule)", 4, 4, 4, {}),
        ("16 cols, rate 1/2", 4, 4, 2, {}),
        ("32 cols, rate 1/2", 5, 4, 2, {}),
        ("64 cols, rate 1/2 (Flock's shape)", 6, 4, 2, {}),
        ("64 cols, rate 1/2, mu=5, pair-leaf", 6, 5, 2, {"pair_leaf": True})]
fs, ff = E1.flock_tot["Secure"]["cool"], E1.flock_tot["Fast"]["cool"]
print("Flock fastest-run: Secure %.3f  Fast %.3f" % (fs, ff))
for label, mu0, ml, rinv, kw in cfgs:
    Pf, Pc, lam = M.prof(mu0, ml, rinv)
    rz, tz = M.bizook_time(Pf, **kw)
    Pn = strip(Pf)
    rn, tn = M.bizook_time(Pn, salted=False, **kw)
    dz, dn = rows_dict(rz), rows_dict(rn)
    # remove ZK-only rows from the non-ZK total: masks, blinders/W2 row
    zk_only = [k for k in dn if k.startswith("front-end masks") or k.startswith("blinders")]
    tn2 = tn - sum(dn[k] for k in zk_only)
    print("\n%s" % label)
    print("  ZK on : %.3f s   (vs Secure %.3f, vs Fast %.3f)" % (tz, tz / fs, tz / ff))
    print("  ZK off: %.3f s   (vs Secure %.3f, vs Fast %.3f)   saving %.3f s = %.1f%%" % (tn2, tn2 / fs, tn2 / ff, tz - tn2, 100 * (tz - tn2) / tz))
    for k in dz:
        a, b = dz[k], (0.0 if k in zk_only else dn.get(k, 0.0))
        if abs(a - b) > 5e-4: print("     %-70s %.3f -> %.3f" % (k[:70], a, b))
