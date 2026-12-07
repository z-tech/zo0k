"""Exact LD profile for the zx6-ld build: ld_model.py functions, AG level 0 (c0 = 9), domains 2^21*9/16, 2^17, 2^13, 2^11."""
import math, runpy, sys
g = runpy.run_path('/Users/zitek/Documents/GitHub/bizook/evidence/FLOCK_COMPARE/X86_FULL/ld_model.py', run_name='notmain')
M = g['M']; FIELD = g['FIELD']; log2 = g['log2']
DOMS = [1179648, 131072, 8192, 2048]
def build_ag(eta_r, tood, lam, c0):
    lv = g['make_level'](786432, c0, DOMS[0], 5, lam, None)
    levels = [lv]
    for i in (1, 2, 3):
        prev = levels[-1]
        b, c = prev.b // 16, math.ceil((prev.k - prev.b + tood) / 16)
        x = g['make_level'](b, c, DOMS[i], 4, lam, eta_r, i == 3)
        if x is None: return None
        x.tood_in = tood
        levels.append(x)
    w2 = M['w2_for']([x.plain() for x in levels], lam, 2048)
    return levels, w2
def ood_mle(prev, nxt):
    # multilinear (eq) zero-evader: Schwartz-Zippel error nvars/|F| per sample, nvars = ceil(log2 K') + mu'
    nv = math.ceil(math.log2(nxt.k)) + nxt.mu
    eps = max((nv / FIELD) ** nxt.tood_in, 1 / (FIELD ** nxt.tood_in - 1))
    return nxt.L ** 2 / 2 * eps
for c0 in (6, 9):
  for tood in (1, 2):
    for variant in ('model (N-1)/|F|', 'eq SZ nvars/|F|'):
        for lam in range(78, 101):
            r = build_ag(0.035, tood, lam, c0)
            if r is None: continue
            levels, w2 = r
            g['choose_gf'](levels, 'printed')
            if variant.startswith('eq'):
                g['ood_term'] = ood_mle  # ledger looks the name up at call time
            else:
                g['ood_term'] = runpy.run_path('/Users/zitek/Documents/GitHub/bizook/evidence/FLOCK_COMPARE/X86_FULL/ld_model.py', run_name='notmain')['ood_term']
            led = g['ledger']
            led.__globals__['ood_term'] = g['ood_term']
            bits, terms = led(levels, w2, 'printed')
            if bits > 100.5:
                e, mx = g['proof_bytes'](levels, w2)
                front = 16 * (257 - 163) if c0 == 9 else 0
                print(f"c0={c0} t_ood={tood} zero-evader={variant}: lam_q={lam} bits={bits:.4f} expected={round(e)+front} max={mx+front} (front cells +{front})")
                for x in levels: print(f"   mu={x.mu} b={x.b} c={x.c} kappa={x.kap} t={x.t} n={x.n} K={x.k} eta={x.eta} e={x.e} delta={x.e/x.n:.5f} L={x.L} tood_in={x.tood_in} gf={x.gf}")
                print(f"   W2 k={w2.k} n={w2.n} t={w2.t}")
                print("   terms log2: " + ", ".join(f"{k} {log2(v):.2f}" for k, v in terms.items()))
                break
