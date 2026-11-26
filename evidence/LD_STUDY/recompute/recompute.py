#!/usr/bin/env python3
"""Independent recompute for the LD study (U baseline vs L3 hybrid), exact rationals.

Written from SPEC v3.4 (sec 2.2, 7.2, 8.3, 12, 17), B01 v1.2 sec 2-5, BRIEF sec 2-4, and the
statements of the cited ArkLib theorems. No other LD_STUDY file was read.

Run: python3 -I recompute.py > recompute.out
"""
from fractions import Fraction as Fr
from math import comb, isqrt
import sys

F = 2 ** 128
P = 96                       # extra bits for rigorous sqrt brackets


def clog2(x):
    return (x - 1).bit_length()


def cdiv(a, b):
    return -((-a) // b)


# ----------------------------------------------------------------- query counts (exact)
def least_t(num, den, lam):
    """least t with (num/den)^t <= 2^-lam, num < den (exact integers)."""
    import math
    t = max(1, int(lam / -math.log2(num / den)) - 2)
    while num ** t * 2 ** lam > den ** t:
        t += 1
    while t > 1 and num ** (t - 1) * 2 ** lam <= den ** (t - 1):
        t -= 1
    return t


def sqrt_bracket(fr):
    """rational lo <= sqrt(fr) <= hi"""
    a, b = fr.numerator, fr.denominator
    s = isqrt(a * b * 4 ** P)
    return Fr(s, b * 2 ** P), Fr(s + 1, b * 2 ** P)


# ----------------------------------------------------------------- Johnson-range quantities
def johnson_radius_lo(n, K):
    """rational lower bound on 1 - sqrt((K-1)/n)"""
    lo, hi = sqrt_bracket(Fr(K - 1, n))
    return 1 - hi


def list_size(n, K, agree):
    """least l with Lambda(C^m, delta) <= l by ArkLib lambda_interleaved_le_of_le_johnson,
    using the alphabet-free J_inf <= J_q (conservative). delta = 1 - agree/n.
    condition: (1-delta)^2 >= 1 - ((l-1)/l) dmin, dmin = (n-K+1)/n."""
    a = Fr(agree, n)
    rho_m = Fr(K - 1, n)
    gap = a * a - rho_m
    assert gap > 0
    dmin = Fr(n - K + 1, n)
    l = cdiv(dmin.numerator * gap.denominator, dmin.denominator * gap.numerator)
    l = max(l, 1)
    assert a * a >= 1 - Fr(l - 1, l) * dmin
    return l


def exception_count(n, K, agree):
    """rigorous upper bound on ArkLib johnsonExceptionCount(n, D=K-1, A, eta) with
    eta = 1 - sqrt(D/n) - delta, delta = 1 - agree/n (rs_mcaError_le_johnsonExceptionCount)."""
    D = K - 1
    rho = Fr(D, n)
    s_lo, s_hi = sqrt_bracket(rho)
    a = Fr(agree, n)
    eta_lo, eta_hi = a - s_hi, a - s_lo
    assert eta_lo > 0 and 1 < K < n
    m = max(cdiv((s_hi / (2 * eta_lo)).numerator, (s_hi / (2 * eta_lo)).denominator), 3)
    t = Fr(2 * m + 1, 2)
    q = t / s_lo
    mu = cdiv(q.numerator, q.denominator) - 1
    qh = t * t / (3 * rho)
    h = cdiv(qh.numerator, qh.denominator) - 1
    A = agree                                    # = ceil((sqrt rho + eta) n) = ceil((1-delta) n)
    assert A > D
    theta = Fr(n - D, A - D)
    cnt = (2 * mu - 1) * h + theta * (h + mu + 4 * D * mu * h) + (n - D - 1) * mu
    return cnt, dict(m=m, mu=mu, h=h, theta=theta)


def printed_bchks(n, K, delta):
    """upper bound on the printed BCHKS25 Thm 4.6 numerator (rs_mcaError_le_in_johnson_range)."""
    rho = Fr(K - 1, n)
    s_lo, s_hi = sqrt_bracket(rho)
    eta_lo = 1 - s_hi - delta
    x = s_hi / eta_lo
    m = max(cdiv(x.numerator, x.denominator), 3)
    t = Fr(2 * m + 1, 2)
    rho32_lo = rho * s_lo
    return (2 * t ** 5 + 3 * t * delta * rho) / (3 * rho32_lo) * n + t / s_lo


# ----------------------------------------------------------------- shape generator
def level_code(B, C, b, lam, mode, phi):
    """returns dict for one level (s>=1) or None. mode 'U' (relUDR) or 'L' (list, 1 OOD)."""
    kappa = 1
    for _ in range(200):
        K = B + C + kappa
        n = 2 ** clog2(b * K)
        rad = (n - K) // 2
        if rad <= 0:
            return None
        if mode == 'U':
            agree = n - rad
        else:
            jlo = johnson_radius_lo(n, K)
            dJ = jlo
            dU = Fr(rad, n)
            delta = dU + phi * (dJ - dU)
            r = (delta * n).numerator // (delta * n).denominator     # floor
            r = max(r, rad + 1)
            if Fr(r, n) >= dJ:
                return None
            agree = n - r
        t = least_t(agree, n, lam)
        need = t + (1 if mode == 'L' else 0)
        if need <= kappa:
            break
        kappa = need
    else:
        return None
    return dict(B=B, C=C, kappa=kappa, K=K, n=n, d=clog2(n), agree=agree, t=t, mode=mode)


def shape(k, lam, a=4, b=4, modes_later='U', phi=None, p=64, list_from=1):
    N = 2 ** k
    q = N - p
    ell = clog2(p + q)
    N1 = q + 3 * ell + 1
    L0 = cdiv(N1, 16)
    B0 = 1 << (L0.bit_length() - 1)
    C0 = cdiv(max(0, N1 - 16 * B0), 16)
    n0 = 2 ** clog2(a * B0)
    kappa = 1
    while True:
        K0 = B0 + C0 + kappa
        rad = (n0 - K0) // 2
        if rad <= 0:
            return None
        t0 = least_t(n0 - rad, n0, lam)
        if t0 <= kappa:
            break
        kappa = t0
    if kappa > B0:
        return None
    lv = [dict(mu=4, m=16, B=B0, C=C0, kappa=kappa, K=K0, n=n0, d=clog2(n0), agree=n0 - rad,
               t=t0, mode='U')]
    while lv[-1]['K'] > 512:
        prev = lv[-1]
        got = None
        for mu in (4, 3, 2, 1):
            if prev['B'] % (2 ** mu):
                continue
            Bs = prev['B'] // 2 ** mu
            Cs = cdiv(prev['K'] - prev['B'], 2 ** mu)
            md = modes_later if len(lv) >= list_from else 'U'
            c = level_code(Bs, Cs, b if md == 'L' or modes_later == 'U' else 4, lam, md, phi)
            if c is None or c['kappa'] > Bs:
                continue
            c.update(mu=mu, m=2 ** mu)
            got = c
            break
        if got is None:
            return None
        lv.append(got)
    smu = sum(l['mu'] for l in lv)
    w2 = level_code(0, 4 + 2 * smu, 4, lam, 'U', None)
    if w2 is None:
        return None
    w2['K'] = w2['kappa'] + 4 + 2 * smu
    return dict(k=k, N=N, ell=ell, q=q, lam=lam, a=a, b=b, lv=lv, w2=w2, S=len(lv),
                NS=lv[-1]['K'], K2=w2['K'], smu=smu, modes=modes_later, phi=phi)


# ----------------------------------------------------------------- ledgers
def enrich(sh):
    for i, l in enumerate(sh['lv']):
        if l['mode'] == 'L':
            l['L'] = list_size(l['n'], l['K'], l['agree'])
            l['eJ'], l['eJpar'] = exception_count(l['n'], l['K'], l['agree'])
            l['eP'] = printed_bchks(l['n'], l['K'], Fr(l['n'] - l['agree'], l['n']))
    return sh


def ledger(sh, colunion, use_printed=False):
    lv, w2, S = sh['lv'], sh['w2'], sh['S']
    terms = {}
    terms['front'] = Fr(4 * sh['ell'] + 5, F)
    fold = Fr(0)
    ood = Fr(0)
    sw = Fr(0)
    for s, l in enumerate(lv):
        for j in range(1, l['mu'] + 1):
            if l['mode'] == 'U':
                w = (l['m'] // 2 ** j) if colunion else 1
                fold += Fr(w * l['n'] + 2, F)
            else:
                e = l['eP'] if use_printed else l['eJ']
                fold += (e + 2 * l['L']) / F
        if l['mode'] == 'L':
            ood += Fr(comb(l['L'], 2) * (l['K'] - 1), F)
        if s < S - 1:
            sw += Fr(l['agree'], l['n']) ** l['t'] + Fr(1, F)
    terms['fold'] = fold
    terms['ood'] = ood
    terms['switch'] = sw
    last = lv[-1]
    if last['mode'] == 'U':
        terms['gamma'] = Fr(last['n'] + w2['n'] + 1, F)
    else:
        e = last['eP'] if use_printed else last['eJ']
        terms['gamma'] = (e + last['L'] + w2['n'] + 1) / F
    terms['term'] = max(Fr(last['agree'], last['n']) ** last['t'],
                        Fr(w2['agree'], w2['n']) ** w2['t'])
    return sum(terms.values()), terms


def ok(sh):
    if any(l['mode'] == 'L' for l in sh['lv']):
        tot, _ = ledger(sh, False)
        return tot <= Fr(1, 2 ** 100), tot
    t1, _ = ledger(sh, False)
    t2, _ = ledger(sh, True)
    return max(t1, t2) <= Fr(1, 2 ** 100), max(t1, t2)


def lg(x):
    import math
    x = Fr(x)
    return math.log2(x.numerator) - math.log2(x.denominator)


# ----------------------------------------------------------------- costs
def reads(sh):
    lv, w2 = sh['lv'], sh['w2']
    r = 3 * sh['ell'] + 3 + 2 * sh['smu'] + sum(l['m'] * l['t'] for l in lv) + 1 + sh['NS'] \
        + sh['K2'] + lv[-1]['t'] + 2 * w2['t']
    r += sum(l['m'] for l in lv if l['mode'] == 'L')          # OOD answers (per column)
    r += 1 if lv[-1]['mode'] == 'L' else 0                    # y_G = g_a(z) before gamma
    return r


def explicit_cells(sh):
    lv = sh['lv']
    e = 1 + 3 * sh['ell'] + 2 + 2 * sh['smu'] + 1 + sh['NS'] + sh['K2']
    e += sum(l['m'] for l in lv if l['mode'] == 'L') + (1 if lv[-1]['mode'] == 'L' else 0)
    return e


def proof_bytes(sh, salt=16):
    """BRIEF sec 4: opened symbols x 16 B + Merkle paths at 32 B/node (no cap, no path dedup,
    every query distinct = worst case) + non-oracle messages (explicit cells x 16 B + roots)."""
    lv, w2, S = sh['lv'], sh['w2'], sh['S']
    opened_sym = sum(l['m'] * l['t'] for l in lv) + lv[-1]['t'] + 2 * w2['t']
    leaves = sum(l['t'] for l in lv) + lv[-1]['t'] + 2 * w2['t']
    path_nodes = sum(l['t'] * l['d'] for l in lv) + lv[-1]['t'] * lv[-1]['d'] + 2 * w2['t'] * w2['d']
    roots = S + 3                     # W1, O_1..O_{S-1}, W2, G_a, G2
    b_sym = 16 * opened_sym
    b_path = 32 * path_nodes
    b_msg = 16 * explicit_cells(sh) + 32 * roots
    b_salt = salt * leaves
    return dict(sym=b_sym, path=b_path, msg=b_msg, salt=b_salt, leaves=leaves,
                total=b_sym + b_path + b_msg, total_salted=b_sym + b_path + b_msg + b_salt)


def enc(n, K):
    return (n // 2) * clog2(K)


def merkle_H(n, m, salt=16):
    leaf = n * max(1, cdiv(16 * m + salt, 64))
    return leaf + (n - 1)


def prover(sh, nnz_per_N=3, hM=16):
    """multiplication-equivalent cost; hashing = hM * M per 64-byte compression."""
    lv, w2, S, N, ell = sh['lv'], sh['w2'], sh['S'], sh['N'], sh['ell']
    nnz = nnz_per_N * N
    c = {}
    c['matvec'] = 2 * nnz                                    # Az,Bz,Cz + sigma1 row combos
    c['front_sc'] = 13 * 2 ** ell + 2 ** ell + 3 * sh['q']   # 12*2^l rounds+folds, eq(tau), eq(alpha), sigma1 cells
    c['encode'] = sum(l['m'] * enc(l['n'], l['K']) for l in lv) + 2 * enc(w2['n'], sh['K2']) \
        + enc(lv[-1]['n'], sh['NS'])
    H = sum(merkle_H(l['n'], l['m']) for l in lv) + 2 * merkle_H(w2['n'], 1) + merkle_H(lv[-1]['n'], 1)
    c['hash'] = hM * H
    coins = (3 * ell + 1) + 2 + sum(l['m'] * l['kappa'] for l in lv) + 2 * sh['smu'] + w2['kappa'] \
        + sh['NS'] + sh['K2']
    c['sample'] = coins                                      # 1 M-equivalent per field sample
    c['fold_sc'] = sum(4 * l['K'] * (l['m'] - 1) for l in lv)
    c['kernel'] = sum(min(l['t'] * (l['K'] + clog2(l['K']) + 2 * l['d']), enc(l['n'], l['K']))
                      for l in lv[:-1])
    c['ood'] = sum(l['m'] * (l['K'] + 2 * l['d']) + l['K'] + 2 * l['d'] for l in lv if l['mode'] == 'L') \
        + (sh['NS'] if lv[-1]['mode'] == 'L' else 0)
    c['rest'] = 2 * (sh['NS'] + sh['K2']) + S * sh['K2']
    c['open'] = 0                                            # path copying: memory only
    c['total'] = sum(v for k, v in c.items())
    c['H'] = H
    return c


def oracle_cells(sh):
    lv, w2 = sh['lv'], sh['w2']
    return sum(l['m'] * l['n'] for l in lv) + 2 * w2['n'] + lv[-1]['n']


# ----------------------------------------------------------------- drivers
def best_U(k, a=4, b=4):
    for lam in range(101, 130):
        sh = shape(k, lam, a, b, 'U')
        if sh is None:
            continue
        good, tot = ok(sh)
        if good:
            return sh, tot
    return None, None


def best_L(k, a, b, phi, lam_max=200, list_from=1):
    best = None
    for lam in range(101, lam_max):
        sh = shape(k, lam, a, b, 'L', phi, list_from=list_from)
        if sh is None:
            continue
        enrich(sh)
        good, tot = ok(sh)
        if good:
            return sh, tot, True
        if best is None or tot < best[1]:
            best = (sh, tot)
    return (best[0], best[1], False) if best else (None, None, False)


def fmt_shape(sh):
    out = []
    for l in sh['lv']:
        s = f"({l['mode']} mu={l['mu']} B={l['B']} kap={l['kappa']} C={l['C']} K={l['K']} n=2^{l['d']} " \
            f"delta={l['n'] - l['agree']}/{l['n']} t={l['t']}"
        if l['mode'] == 'L':
            s += f" L={l['L']} eJ=2^{lg(l['eJ']):.2f} eP=2^{lg(l['eP']):.2f} m={l['eJpar']['m']}"
        out.append(s + ")")
    w = sh['w2']
    out.append(f"W2(kap={w['kappa']} K2={sh['K2']} n=2^{w['d']} t={w['t']})")
    return "\n      ".join(out)


def report(name, sh, tot):
    pb = proof_bytes(sh)
    pc = prover(sh)
    _, terms = ledger(sh, False) if any(l['mode'] == 'L' for l in sh['lv']) else ledger(sh, True)
    print(f"  {name}: N=2^{sh['k']} lam_q={sh['lam']} S={sh['S']} reads={reads(sh)} "
          f"budget=2^{lg(tot):.3f} (margin {-lg(tot) - 100:.3f} bits)")
    print(f"      {fmt_shape(sh)}")
    print("      terms (log2): " + ", ".join(f"{k}={lg(v):.2f}" for k, v in terms.items() if v))
    print(f"      bytes: sym={pb['sym']} path={pb['path']} msg={pb['msg']} total={pb['total']} "
          f"(+salt16 {pb['salt']} -> {pb['total_salted']}); oracle cells={oracle_cells(sh)}")
    print("      prover M-eq (nnz=3N, H=16M): " + ", ".join(f"{k}={v}" for k, v in pc.items()))
    return pb, pc


if __name__ == '__main__':
    SPEC = {16: (101, 5637, 0.743198), 20: (102, 7678, 0.651725), 24: (103, 9757, 0.696823)}
    print("=== PART 1: baseline U (SPEC v3.4 rule), check against SPEC sec 13.1 ===")
    U = {}
    for k in (16, 20, 24):
        sh, tot = best_U(k)
        U[k] = sh
        t1, _ = ledger(sh, False)
        t2, _ = ledger(sh, True)
        e = SPEC[k]
        print(f"  2^{k}: lam_q={sh['lam']} reads={reads(sh)} factor1*2^100={float(t1 * 2**100):.6f} "
              f"colunion*2^100={float(t2 * 2**100):.6f}  SPEC: {e}  "
              f"{'MATCH' if (sh['lam'], reads(sh)) == e[:2] and abs(float(t2*2**100)-e[2])<1e-6 else 'DIFF'}")
        report("U", sh, max(t1, t2))
    print()
    print("=== PART 2: L3 headline (2,8): level 0 unique at rate 1/2, levels>=1 list, rate 1/8, 1 OOD ===")
    phis = [Fr(i, 10) for i in range(1, 10)]
    res = {}
    for k in (16, 20, 24):
        rows = []
        for phi in phis:
            sh, tot, good = best_L(k, 2, 8, phi)
            if sh is None:
                continue
            rows.append((phi, sh, tot, good))
        res[k] = rows
        print(f" N=2^{k}: phi (fraction of the way from UDR to Johnson) sweep; best lam_q in [101,200)")
        for phi, sh, tot, good in rows:
            print(f"   phi={phi}: {'MEETS' if good else 'FAILS'} min total=2^{lg(tot):.3f} at lam_q={sh['lam']} "
                  f"reads={reads(sh)}")
    print()
    print("=== PART 3: details of the best L3 point per size (least total error) ===")
    for k in (16, 20, 24):
        phi, sh, tot, good = min(res[k], key=lambda r: (not r[3], reads(r[1]) if r[3] else r[2]))
        report(f"L3(2,8) phi={phi} {'MEETS' if good else 'FAILS'}", sh, tot)
    print()
    print("=== PART 4: controls (unique everywhere, level-0 inverse rate a, later b) ===")
    for k in (16, 20, 24):
        for a, b in ((2, 4), (2, 8)):
            sh, tot = best_U(k, a, b)
            if sh is None:
                print(f"  U({a},{b}) 2^{k}: no shape")
                continue
            report(f"U({a},{b})", sh, tot)
    print()
    print("=== PART 5: L3 with level 0 as U (4,8) and (4,4), best phi ===")
    for k in (16, 20, 24):
        for a, b in ((4, 8), (4, 4), (2, 4)):
            rows = [(phi,) + best_L(k, a, b, phi) for phi in phis]
            rows = [r for r in rows if r[1] is not None]
            phi, sh, tot, good = min(rows, key=lambda r: (not r[3], reads(r[1]) if r[3] else r[2]))
            print(f"  L3({a},{b}) 2^{k}: best phi={phi} {'MEETS' if good else 'FAILS'} total=2^{lg(tot):.3f} "
                  f"lam_q={sh['lam']} reads={reads(sh)}")
    print()
    print("=== PART 6: printed BCHKS25 Thm 4.6 constant instead of DKT26 count (L3(2,8), best phi) ===")
    for k in (16, 20, 24):
        best = None
        for phi in phis:
            for lam in range(101, 200):
                sh = shape(k, lam, 2, 8, 'L', phi)
                if sh is None:
                    continue
                enrich(sh)
                tot, _ = ledger(sh, False, use_printed=True)
                if best is None or tot < best[0]:
                    best = (tot, phi, lam)
        print(f"  2^{k}: min total=2^{lg(best[0]):.3f} (phi={best[1]}, lam_q={best[2]})")

    print()
    print("=== PART 7: L3(2,8) with list decoding only from level 2 (levels 0,1 unique; level 1 at rate 1/4) ===")
    for k in (20, 24):
        rows = [(phi,) + best_L(k, 2, 8, phi, list_from=2) for phi in phis]
        rows = [r for r in rows if r[1] is not None]
        for phi, sh, tot, good in rows:
            print(f"   2^{k} phi={phi}: {'MEETS' if good else 'FAILS'} total=2^{lg(tot):.3f} lam_q={sh['lam']} reads={reads(sh)}")
        phi, sh, tot, good = min(rows, key=lambda r: (not r[3], reads(r[1]) if r[3] else r[2]))
        report(f"L3s(2,8) list_from=2 phi={phi} {'MEETS' if good else 'FAILS'}", sh, tot)

    print()
    print("=== PART 8: decision quantities vs matched baseline U, with sensitivity ===")
    def pick(k, a, b, list_from=1):
        rows = [(phi,) + best_L(k, a, b, phi, list_from=list_from) for phi in phis]
        rows = [r for r in rows if r[1] is not None and r[3]]
        if not rows:
            return None
        return min(rows, key=lambda r: reads(r[1]))
    cands = {}
    for k in (16, 20, 24):
        cands[k] = {'L3(2,8)': pick(k, 2, 8), 'L3(4,8)': pick(k, 4, 8),
                    'L3(2,8) list_from=2': pick(k, 2, 8, 2) if k >= 20 else None}
        ctrl = {'U(2,8)': best_U(k, 2, 8)[0], 'U(2,4)': best_U(k, 2, 4)[0]}
        base = U[k]
        for name, r in list(cands[k].items()) + [(n, (None, sh, None, True)) for n, sh in ctrl.items()]:
            if r is None:
                print(f"  2^{k} {name}: no budget-meeting point")
                continue
            sh = r[1]
            pbL, pbU = proof_bytes(sh), proof_bytes(base)
            line = f"  2^{k} {name}: reads {reads(sh)} vs {reads(base)} ({reads(sh)/reads(base)-1:+.1%}); " \
                   f"bytes {pbL['total']} vs {pbU['total']} ({pbL['total']/pbU['total']-1:+.1%}); salted " \
                   f"({pbL['total_salted']/pbU['total_salted']-1:+.1%}); prover:"
            for nnz in (1, 3, 12):
                for hM in (4, 16, 64):
                    pl, pu = prover(sh, nnz, hM)['total'], prover(base, nnz, hM)['total']
                    line += f" [nnz={nnz}N,H={hM}M {pl/pu-1:+.1%}]"
            print(line)
