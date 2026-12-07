#!/usr/bin/env python3
"""Round 5 T2: checkpoint-GKR feasibility count for BLAKE3 at 2^18 compressions.

COUNTED from the actual BLAKE3 graph (blake3_graph.py, simulation-checked) and from the existing opening serializer
model (X86_REASSESS/parameter-model/model.py). Time figures are ESTIMATES from measured zx6-comb stage medians
(logs/final2/zook-2-zx6-comb.log); every calibration constant is printed in the output. Nothing here was run on the
server, and nothing here is a security proof.

Protocol family counted (data-parallel GKR over GF(2^128), copies = (compression, round[, half[, column]])):
  * committed: block inputs (checkpoint states, message, CV/counter/flags), no carries;
  * per nonlinear layer l (ASAP AND depth of the real graph): one sumcheck over the v_c copy variables, summand
    sum_p eq(c_p, c) * sum_w alpha * L1_w(c) L2_w(c), degree 3 -> 3 cells per copy variable; copy variables are kept
    in EVERY layer (no averaging of copies);
  * endpoint reduction, cheaper of two options per layer:
      F1: send the values at c' of every base wire in the linear support of the layer's AND inputs (|U_l| cells);
      F2: a two-phase gate sumcheck over the layer's distinct AND inputs (4 ceil(log2 E_l) cells), its two endpoint
          values (2 cells), and one partial sum per producer depth in the support (D_l cells) so that each
          producer layer receives its own claim;
    linear wires (XOR, rotation) forward claims at the same point at no byte cost;
  * claim points: a base wire receives one claim point per distinct consumer layer (+ the block top), i.e. its
    producer sumcheck works on a weight sum of |P_w| eq tables (the multi-point cost is counted as work);
  * pass-through alternative ("PT"): every layer carries all live wires (one claim point per layer, wider table);
  * ZK (template of Zook's zero-check, NOT proved for GKR): every sent cell masked by a committed coin, 3 coins per
    hidden product (gadget t, u, pi); coins live in carried level-0 rows;
  * checkpoint link: the top claim (output state at a random point) and every input claim are linear claims on the
    committed checkpoint vector, discharged by the existing lincheck/HLC/opening (bytes: 9 lincheck rounds x 2 + 1).
Run: python3 -I -B gkr_count.py > gkr_count_output.txt   (writes gkr_count_output.json next to it)
"""
import json
import math
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import blake3_graph as bg  # noqa: E402

# ----------------------------------------------------------------------------------------------- opening model (reuse)
MODEL = HERE.parents[2] / 'X86_REASSESS/parameter-model/model.py'
M = {'__name__': 'gkr_model'}
exec(compile(MODEL.read_text().split('\nbaseline = [')[0], str(MODEL), 'exec'), M)

NCOMP = 1 << 18
FIELD_BITS = 128

# ----------------------------------------------------------------------------------------------- measured calibration
# zx6-comb final2 stage medians (logs/final2/zook-2-zx6-comb.log, 21 runs): MEASURED
MEAS = dict(total=160.0, witness=32.5, commit=32.5, ntt=29.5, merkle=3.0, zc=59.0, zfold=8.0, tail=2.8, opening=24.3,
            l0_witness_fold=6.8)
TODAY_ROWS = 1 << 31            # stacked zero-check constraint rows (incl. dummy quarter and padding): COUNTED
TODAY_LIVE_ROWS = 3 << 29       # three live quarters
TODAY_CELLS = 3 << 23           # committed F128 cells (384 MiB): COUNTED
TODAY_ANDS_PER_COMP = 336 * 31  # carry rows per compression (10,416): COUNTED
# Kernel rates, ESTIMATES derived from measured stages (wall time, 16 threads):
K_ZC_AG = MEAS['zc'] / TODAY_LIVE_ROWS * 1e9        # ps per live constraint row, whole zero-check, AG pinned skip
K_ZC_ZX4 = (46.0 + 32.0) / TODAY_LIVE_ROWS * 1e9     # zx4: zero-check 46 ms + AB projection about 32 ms (RS skip)
K_AG_R1 = 26.0 / TODAY_LIVE_ROWS * 1e9               # AG round-one kernel only (26 ms, AG_DESIGN/T1): cheapest packed pass
K_BIT_LIN = MEAS['zfold'] / (TODAY_CELLS * 128) * 1e9  # ps per eq-weighted Boolean fold bit (z-fold)
TAU_LAYER_US = (20.0, 40.0, 100.0)                   # per-layer fixed latency (v_c rounds, hashing, fork/join): ESTIMATE


# ----------------------------------------------------------------------------------------------- graph statistics
def block_stats(block, adder, mode):
    C, outs, _ = bg.build_block(block, adder, mode)
    reach = bg.reachable_ands(C, outs)
    ands = sorted(i for i in reach if C.kind[i] == 'and')
    inputs = [i for i, k in enumerate(C.kind) if k == 'in']
    L = max(C.depth[i] for i in ands)

    def bits(mask):
        out = []
        while mask:
            low = mask & -mask; out.append(low.bit_length() - 1); mask ^= low
        return out
    layers = []
    consumers = {}   # base id -> set of consumer layers
    lastuse = {}
    for l in range(1, L + 1):
        g = [i for i in ands if C.depth[i] == l]
        lins = set()
        U = 0
        for i in g:
            for lin in C.ins[i]:
                if lin[0]:
                    lins.add(lin)
                    U |= lin[0]
        ub = bits(U)
        for w in ub:
            consumers.setdefault(w, set()).add(l)
            lastuse[w] = max(lastuse.get(w, 0), l)
        D = len({C.depth[w] for w in ub})
        layers.append(dict(l=l, ands=len(g), E=len(lins), U=len(ub), D=D))
    Utop = 0
    for word in outs:
        for lin in word:
            Utop |= lin[0]
    top = bits(Utop)
    for w in top:
        consumers.setdefault(w, set()).add(L + 1)
        lastuse[w] = L + 1
    Dtop = len({C.depth[w] for w in top})
    # live wires entering layer l (pass-through formulation)
    for lay in layers:
        l = lay['l']
        lay['live'] = sum(1 for w in list(ands) + inputs if C.depth[w] < l <= lastuse.get(w, -1))
    pts_and = sum(len(consumers.get(w, ())) for w in ands)
    # distinct claim points per producer layer (the cheapest multi-point schedule shares one eq pass per point)
    layer_pts = sum(len(set().union(*[consumers.get(w, set()) for w in ands if C.depth[w] == l])) for l in range(1, L + 1))
    pts_in = sum(len(consumers.get(w, ())) for w in inputs)
    in_points = len({p for w in inputs for p in consumers.get(w, ())})
    return dict(block=block, adder=adder, mode=mode, ands=len(ands), inputs=len(inputs), depth=L, layers=layers,
                top_U=len(top), top_D=Dtop, pts_and=pts_and, layer_pts=layer_pts, pts_in=pts_in, input_claim_points=in_points,
                max_pts=max(len(consumers.get(w, ())) for w in ands))


# ----------------------------------------------------------------------------------------------- geometry
GEOM = {
    # copies per compression, committed 512-bit slots per compression (padded layout), useful committed bits
    'round': dict(copies=7, slots=9, useful=896 + 7 * 512),   # s1..s7 + message + (CV, counter/len/flags) slot
    'half': dict(copies=14, slots=16, useful=896 + 14 * 512),
    'g': dict(copies=56, slots=16, useful=896 + 14 * 512),    # G outputs of a half-round = the half-round state
}


def vcopy(block):
    return math.ceil(math.log2(NCOMP * GEOM[block]['copies']))


def gkr_bytes(st, form):
    vc = vcopy(st['block'])
    cells, coins = 0, 0
    for lay in st['layers']:
        if form == 'PT':
            vg = max(1, math.ceil(math.log2(max(2, lay['live']))))
            end = 4 * vg + 2
            prods = 1
        else:
            vg = max(1, math.ceil(math.log2(max(2, lay['E']))))
            f1, f2 = lay['U'], 4 * vg + 2 + lay['D']
            end = min(f1, f2)
            prods = lay['ands'] if f1 <= f2 else 1
        cells += 3 * vc + end
        coins += 3 * vc + end + 3 * prods
    cells += st['top_D'] if form != 'PT' else 2
    return cells, coins


_PROF_CACHE = {}


def opening_profiles(b_rows, c_rows):
    """For every level-0 domain n0 (sixteenths of the ambient power of two above b), the minimum maximum proof size in
    the existing serializer model (28-byte nodes, as zx6-comb) WITHOUT front-end cells, for a level-0 witness of
    b_rows x 32 lanes and c_rows carried rows: later domains 2x or 4x, 3 or 4 later levels, ledger > 100.5 bits as
    for the incumbent. The ledger front term is fixed at 2^16 / |F| (conservative for every GKR variant here)."""
    key = (b_rows, c_rows)
    if key in _PROF_CACHE:
        return _PROF_CACHE[key]
    M['FRONT_CELLS'] = 0
    M['FRONT'] = 1 << 16
    res = {}
    amb = 1 << (b_rows - 1).bit_length()
    for nlev in (3, 4):
        if b_rows % (16 ** (nlev - 1)):
            continue
        for six in range(17, 64):
            n0 = six * amb // 16
            if n0 <= b_rows + c_rows + 64 or n0 > 4 * amb:
                continue
            for mults in ((2,) * (nlev - 1), (4,) * (nlev - 1), (2,) + (4,) * (nlev - 2)):
                for lam in range(80, 100):
                    try:
                        levels = [M['level'](b_rows, c_rows, n0, 5, lam)]
                        if levels[0] is None:
                            raise ValueError
                        for i in range(1, nlev):
                            p = levels[-1]
                            b, c = p.b // 16, math.ceil((p.k - p.b) / 16)
                            n = 1 << (mults[i - 1] * (b + c + p.t)).bit_length()
                            lv = M['level'](b, c, n, 4, lam, i == nlev - 1)
                            if lv is None:
                                raise ValueError
                            levels.append(lv)
                        w2 = M['w2_for'](levels, lam, 2048)
                    except (ValueError, AssertionError):
                        break
                    bits = M['ledger_bits'](levels, w2)
                    if bits > 100.5:
                        hashes = len(M['forest_parts'](levels[0].n)) + len(levels)
                        hashes += M['forest_max_siblings']([w2.n], w2.t)
                        for i, lv in enumerate(levels):
                            parts = M['forest_parts'](lv.n) if i == 0 else [lv.n]
                            hashes += M['forest_max_siblings'](parts, lv.t)
                        _, s32 = M['proof_bytes'](levels, w2)
                        s28 = s32 - 4 * hashes
                        cur = res.get(n0)
                        if cur is None or s28 < cur['max28_nofront']:
                            res[n0] = dict(max28_nofront=s28, bits=bits, n0=n0, rate=b_rows / n0,
                                           domains=[x.n for x in levels], queries=[x.t for x in levels],
                                           b=b_rows, c=c_rows)
                        break
    _PROF_CACHE[key] = res
    return res


TODAY_N0 = 1179648


def best_profile(b_rows, c_rows, front_cells, commit_ms_per_today_codeword, cap=500000):
    """Among profiles under the cap, the one with the smallest commitment-cost proxy (codeword size n0); returns
    (profile with max28, smallest-bytes profile)."""
    profs = opening_profiles(b_rows, c_rows)
    fit, smallest = None, None
    for n0, p in sorted(profs.items()):
        q = dict(p, max28=p['max28_nofront'] + 16 * front_cells, front_cells=front_cells,
                 commit_ms=commit_ms_per_today_codeword * n0 / TODAY_N0)
        if smallest is None or q['max28'] < smallest['max28']:
            smallest = q
        if q['max28'] <= cap and (fit is None or n0 < fit['n0']):
            fit = q
    return fit, smallest


def calibrate_incumbent():
    """Reproduce the incumbent's model number (AG half L1, all UD: 489,884 B at 28-byte nodes) with this search
    restricted to its domains, then run the free search on the same witness."""
    M['FRONT'] = 247 + 2 ** 12 + 19
    M['FRONT_CELLS'] = 257
    levels = []
    lam_ok = None
    for lam in range(80, 100):
        levels = []
        for i, n in enumerate([1179648, 131072, 16384, 2048]):
            b = 786432 // 16 ** i
            c = 9 if i == 0 else math.ceil((levels[-1].k - levels[-1].b) / 16)
            levels.append(M['level'](b, c, n, 5 if i == 0 else 4, lam, i == 3))
        w2 = M['w2_for'](levels, lam, 2048)
        if M['ledger_bits'](levels, w2) > 100.5:
            lam_ok = lam
            break
    hashes = len(M['forest_parts'](levels[0].n)) + len(levels) + M['forest_max_siblings']([w2.n], w2.t)
    for i, lv in enumerate(levels):
        hashes += M['forest_max_siblings'](M['forest_parts'](lv.n) if i == 0 else [lv.n], lv.t)
    _, s32 = M['proof_bytes'](levels, w2)
    fixed = s32 - 4 * hashes
    free = best_profile(786432, 9, 257, 1.0)
    return dict(incumbent_domains_max28=fixed, lam=lam_ok, free_search=free)


# ----------------------------------------------------------------------------------------------- work budget
def work(st, form, k_row, tau_us):
    """Estimated prover time (ms) of the GKR layers + checkpoint link for one variant."""
    blk = st['block']
    ncopy = NCOMP * GEOM[blk]['copies']       # live copies (padding copies are skipped)
    if form == 'PT':
        rowpts = sum(l['ands'] for l in st['layers']) * ncopy
        idpts = sum(l['live'] for l in st['layers']) * ncopy
        inpts = st['inputs'] * ncopy
    else:
        rowpts = st['pts_and'] * ncopy
        idpts = 0
        inpts = st['pts_in'] * ncopy
    t_and = rowpts * k_row * 1e-9
    t_id = idpts * K_BIT_LIN * 1e-9
    t_in = inpts * K_BIT_LIN * 1e-9
    t_lat = st['depth'] * tau_us * 1e-3
    return dict(rowpts=rowpts, idpts=idpts, inpts=inpts, t_and=t_and, t_id=t_id, t_in=t_in, t_lat=t_lat,
                t_gkr=t_and + t_id + t_in + t_lat)


GEN_TODAY = 10.0                                   # trace generation inside 'witness' (about 10 ms): ESTIMATE
COMMIT_TODAY = MEAS['witness'] - GEN_TODAY + MEAS['commit']   # pass 1 + pass 2 + Merkle at n0 = 1179648 (55 ms)


def lower_bound(st, n0):
    """Most favourable prover-time bound (ESTIMATE): every AND evaluated once and every (layer, claim point) pair
    swept once, each at the cheapest measured packed single-pass rate (AG round one, 16.1 ps/row, which only does
    ONE round of one sumcheck), no input link, no per-layer latency, generous commitment/opening scaling."""
    blk = st['block']
    ncopy = NCOMP * GEOM[blk]['copies']
    rows = max(st['ands'], st['layer_pts']) * ncopy
    p = pipeline(st, 'A', 0.0, 0.0, n0)
    fixed = p['gen'] + p['commit'] + p['opening']
    return dict(rows=rows, t_rows=rows * K_AG_R1 * 1e-9, fixed=fixed, total=fixed + rows * K_AG_R1 * 1e-9,
                budget_vs_zx6comb=MEAS['total'] - fixed, budget_vs_target=143.6 / 1.5 - fixed)


K_ZC_R2PLUS = (MEAS['zc'] - 19.6) / TODAY_LIVE_ROWS * 1e9   # rounds 2+ of today's zero-check per live row (AG arm alone
                                                            # measured 19.6 ms, logs/c_fusion/probe-1-*.log)


def favourable_bound(st, n0):
    """Favourable but defensible bound (ESTIMATE): every AND column pays today's measured rounds-2+ cost per row once
    (24.3 ps; assumes GKR layers could reuse Flock's packed-bit later rounds, which they cannot fully), plus ONE
    eq-weighted Boolean pass (the measured z-fold rate, 2.48 ps/bit, i.e. one evaluation instead of three) per
    (column, distinct claim point) for AND columns and for committed input columns; no per-layer latency."""
    blk = st['block']
    ncopy = NCOMP * GEOM[blk]['copies']
    p = pipeline(st, 'A', 0.0, 0.0, n0)
    fixed = p['gen'] + p['commit'] + p['opening']
    t_and = st['ands'] * ncopy * K_ZC_R2PLUS * 1e-9
    t_pts = st['pts_and'] * ncopy * K_BIT_LIN * 1e-9
    t_in = st['pts_in'] * ncopy * K_BIT_LIN * 1e-9
    return dict(t_and=t_and, t_pts=t_pts, t_in=t_in, fixed=fixed, total=fixed + t_and + t_pts + t_in)


def pipeline(st, form, k_row, tau_us, n0=None):
    """Whole-prover ESTIMATE with GENEROUS savings: commitment scales with the level-0 codeword (n0 / 1179648; with
    n0 None: with committed cells), the ENTIRE opening scales with committed cells, trace generation with ANDs; the
    zero-check, z-fold and tail are removed entirely and replaced by the GKR layers and the checkpoint link."""
    blk = st['block']
    cells = NCOMP * GEOM[blk]['slots'] * 4
    ratio = cells / TODAY_CELLS
    ands_per_comp = st['ands'] * GEOM[blk]['copies']
    gen = GEN_TODAY * ands_per_comp / TODAY_ANDS_PER_COMP
    commit = COMMIT_TODAY * (n0 / TODAY_N0 if n0 else ratio)
    w = work(st, form, k_row, tau_us)
    t = gen + commit + w['t_gkr'] + MEAS['opening'] * ratio
    return dict(ratio=ratio, gen=gen, commit=commit, opening=MEAS['opening'] * ratio, **w, total=t)


def break_even_k(st, form, target_total, n0=None):
    """Per AND row-point cost (ps) at which the generous pipeline equals target_total with tau = 20 us."""
    lo = pipeline(st, form, 0.0, TAU_LAYER_US[0], n0)
    rp = lo['rowpts']
    if rp == 0:
        return float('inf')
    return (target_total - lo['total']) / (rp * 1e-9)


def main():
    out = dict(status='COUNTED graph and bytes; ESTIMATED times; no server run; not a security proof',
               calibration=dict(meas_zx6_comb_ms=MEAS, k_zc_ag_ps=K_ZC_AG, k_zc_zx4_ps=K_ZC_ZX4, k_ag_r1_ps=K_AG_R1,
                                k_bit_lin_ps=K_BIT_LIN, tau_layer_us=TAU_LAYER_US))
    print('== calibration (ESTIMATES from measured zx6-comb/zx4 stages) ==')
    print(f'  per live zero-check row, AG zx6-comb: {K_ZC_AG:.1f} ps; RS zx4 incl. projection: {K_ZC_ZX4:.1f} ps; '
          f'AG round-one kernel alone: {K_AG_R1:.1f} ps; eq-weighted fold per bit: {K_BIT_LIN:.2f} ps')
    cal = calibrate_incumbent()
    out['opening_calibration'] = cal
    print(f"  opening model, incumbent domains: max28 {cal['incumbent_domains_max28']} B (proposed_hash_budget.json: 489,884)")
    print(f"  free search at the incumbent witness: {cal['free_search']}")
    target = 143.6 / 1.5
    rows = []
    print('\n== graph counts per block (COUNTED; simulation-checked against BLAKE3) ==')
    print(f"{'block':6} {'adder':6} {'3op':4} {'ANDs/blk':>8} {'ANDs/comp':>9} {'xToday':>6} {'depth':>5} "
          f"{'maxE':>5} {'maxU':>5} {'ptsAND/AND':>10} {'layerPts':>8} {'inPts':>5}")
    for blk in ('g', 'half', 'round'):
        for adder in ('ripple', 'bk', 'sk', 'hc', 'ks'):
            for mode in ('seq', 'csa'):
                st = block_stats(blk, adder, mode)
                st['ands_per_comp'] = st['ands'] * GEOM[blk]['copies']
                rows.append(st)
                print(f"{blk:6} {adder:6} {mode:4} {st['ands']:8d} {st['ands_per_comp']:9d} "
                      f"{st['ands_per_comp'] / TODAY_ANDS_PER_COMP:6.2f} {st['depth']:5d} "
                      f"{max(l['E'] for l in st['layers']):5d} {max(l['U'] for l in st['layers']):5d} "
                      f"{st['pts_and'] / st['ands']:10.2f} {st['layer_pts']:8d} {st['input_claim_points']:5d}")
    print('\n== proof bytes (COUNTED in the stated protocol family; 28-byte nodes; model UD ledger > 100.5 bits) ==')
    print(f"{'variant':22} {'form':4} {'GKRcells':>8} {'GKR B':>8} {'coins':>6} {'rows b':>7} {'c':>5} "
          f"{'opening+front max28':>19} {'cap ok':>6}")
    results = []
    for st in rows:
        blk = st['block']
        cells_comm = NCOMP * GEOM[blk]['slots'] * 4
        b_rows = cells_comm // 32
        for form in ('A', 'PT'):
            gcells, coins = gkr_bytes(st, form)
            front = gcells + 19                               # + lincheck 9 x 2 + zsq
            coins_tot = coins + 3 + 18 + 2                    # + lincheck masks, gadget, W2 coin
            c_rows = 16 * math.ceil(coins_tot / 512)          # rounded up to 16 rows (conservative)
            fit, smallest = best_profile(b_rows, c_rows, front, COMMIT_TODAY)
            prof = fit or smallest
            total = prof['max28'] if prof else None
            n0 = prof['n0'] if prof else None
            r = dict(block=blk, adder=st['adder'], mode=st['mode'], form=form, gkr_cells=gcells, gkr_bytes=16 * gcells,
                     coins=coins_tot, b_rows=b_rows, c_rows=c_rows, profile=prof, max28=total,
                     fits=bool(fit), smallest_possible_max28=smallest['max28'] if smallest else None)
            for k_name, k in (('ag', K_ZC_AG), ('zx4', K_ZC_ZX4), ('agr1', K_AG_R1)):
                for tau in TAU_LAYER_US:
                    r[f'time_{k_name}_{int(tau)}'] = pipeline(st, form, k, tau, n0)
            r['lower_bound'] = lower_bound(st, n0)
            r['favourable_bound'] = favourable_bound(st, n0)
            r['break_even_ps_vs_zx6comb'] = break_even_k(st, form, MEAS['total'], n0)
            r['break_even_ps_vs_target'] = break_even_k(st, form, target, n0)
            results.append(r)
            name = f"{blk}/{st['adder']}/{st['mode']}"
            print(f"{name:22} {form:4} {gcells:8d} {16 * gcells:8d} {coins_tot:6d} {b_rows:7d} {c_rows:5d} "
                  f"{(total or -1):19d} {str(r['fits']):>6}  n0 {n0} rate {prof['rate'] if prof else 0:.3f}")
    print('\n== weighted work budget (ESTIMATE; generous savings; ms) for variants that fit the cap ==')
    print('  columns: rowpts(1e9) = AND row-points incl. multi-point claims; GKR ms at k = AG zc rate / zx4 rate /'
          ' AG round-one-only rate (tau 40 us); total at AG rate; break-even ps/row vs zx6-comb 160 ms and vs target')
    for r in results:
        if not r['fits']:
            continue
        a, z, q = r['time_ag_40'], r['time_zx4_40'], r['time_agr1_40']
        print(f"  {r['block']}/{r['adder']}/{r['mode']}/{r['form']}: rowpts {a['rowpts'] / 1e9:6.2f}  GKR {a['t_gkr']:7.1f} /"
              f" {z['t_gkr']:7.1f} / {q['t_gkr']:7.1f}  total {a['total']:7.1f}  (gen {a['gen']:.1f} commit {a['commit']:.1f}"
              f" open {a['opening']:.1f} in-link {a['t_in']:.1f} lat {a['t_lat']:.1f})  break-even {r['break_even_ps_vs_zx6comb']:.2f}"
              f" ps / target {r['break_even_ps_vs_target']:.2f} ps")
    print('\n== most favourable lower bound (ESTIMATE): max(ANDs, layer claim points) x copies at 16.1 ps/row, no link/latency ==')
    print(f"{'variant':22} {'rows(1e9)':>9} {'rows ms':>8} {'fixed ms':>8} {'LB total':>8} {'GKR budget vs 160':>17} {'vs 95.7':>8}")
    for r in results:
        if r['form'] != 'A':
            continue
        lb = r['lower_bound']
        print(f"{r['block'] + '/' + r['adder'] + '/' + r['mode']:22} {lb['rows'] / 1e9:9.2f} {lb['t_rows']:8.1f} {lb['fixed']:8.1f} "
              f"{lb['total']:8.1f} {lb['budget_vs_zx6comb']:17.1f} {lb['budget_vs_target']:8.1f}")
    print('\n== favourable bound (ESTIMATE): ANDs x 24.3 ps + (column, point) pairs x 2.48 ps + inputs x points x 2.48 ps + fixed ==')
    print(f"{'variant':22} {'AND ms':>7} {'points ms':>9} {'in-link ms':>10} {'fixed ms':>8} {'total ms':>8}  vs zx6-comb 160 / target 95.7")
    for r in results:
        if r['form'] != 'A':
            continue
        fb = r['favourable_bound']
        print(f"{r['block'] + '/' + r['adder'] + '/' + r['mode']:22} {fb['t_and']:7.1f} {fb['t_pts']:9.1f} {fb['t_in']:10.1f} {fb['fixed']:8.1f} "
              f"{fb['total']:8.1f}  {'REJECT' if fb['total'] > MEAS['total'] else 'open'} / {'REJECT' if fb['total'] > 143.6 / 1.5 else 'open'}")
    out['blocks'] = [{k: v for k, v in st.items() if k != 'layers'} | {'layers': st['layers']} for st in rows]
    out['variants'] = results
    (HERE / 'gkr_count_output.json').write_text(json.dumps(out, indent=1, default=str))


if __name__ == '__main__':
    main()
