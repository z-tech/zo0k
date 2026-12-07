#!/usr/bin/env python3
"""Generator of the hand-scheduled x86-64 loop of the Zook AG suffix kernel (AVX-512 VBMI + GFNI + VPCLMULQDQ), Intel
syntax, for `core::arch::global_asm!(.., options(raw))`.

  void SYM(const K *k, const u64 *a, const u64 *b, const u64 *tw, size_t n, __m512i *acc)     (System V)
  k:   `g::K` (perm_in, s1a, s1b, s2a, s2b, s3a, s3b, eye, perm_out: 9 x 64 bytes; then m[192] u64)
  a,b: n groups of 128 words;  tw: per group [w.lo, w.hi, (w x^64).lo, (w x^64).hi];
  acc: 80 zmm, unreduced: acc[4o + 2j + h], output byte o, j = 0 even slots / 1 odd slots, h = 0 low / 1 high half.

Why a generator: on this core (Golden Cove) a 512-bit GFNI affine runs only on port 0, permutes and carry-less
multiplies only on port 5, and XOR/AND/ternary logic on either. The renamer binds a two-port uop when it is issued, by
the number of unexecuted uops per port, so a logic uop issued right behind the affines it waits for is counted against
port 5 while idle and the next ones are pushed to port 0 (measured: 1.1-1.4 of 4.0 logic uops per word pair on port 0).
The schedule below (1) issues every logic uop `LG` affine slots after its inputs, (2) spreads the port-5 work (plane
staging for the NEXT 64 words, output transposes, carry-less multiplies) evenly between the affines, (3) allocates
registers by liveness with no spills: the only memory traffic is the planned one (slice vectors, staging, accumulator).

Fixed registers: zmm0-7 planes of a, zmm8-15 planes of b, zmm28 w, zmm29 w x^64, zmm30 bit-transpose matrix,
zmm31 perm_out, k1 48-byte mask. Pool: zmm16-27 (plus 28, 29 in the even half).
Options: --lg N (logic lag, affine slots) --lc N --sp N --lct N (multiply lag / spacing / accumulate lag) --pf BYTES
(software prefetch distance, 0 = none) --sym NAME"""
import sys
def opt(name, default, cast=float):
    return cast(sys.argv[sys.argv.index(name) + 1]) if name in sys.argv else default
LG, LC, SP, LCT, PF = opt('--lg', 4.0), opt('--lc', 3.0), opt('--sp', 3.0), opt('--lct', 3.0), opt('--pf', 0, int)
SYM = opt('--sym', 'zook_ag_chunk_v2', str)
O_PIN, O_S, O_EYE, O_POUT, O_M, MB = 0, [64, 128, 192, 256, 320, 384], 448, 512, 576, 768
HB, HY, BA, BB, FRAME = 0, 20 * 64, 40 * 64, 56 * 64, 72 * 64
NG = 340.0                                   # affines of one half: the time axis
L = []
def e(s): L.append('    ' + s)
class Op:
    __slots__ = ('time', 'seq', 'uses', 'dsts', 'ntmp', 'fmt', 'defer')
    def __init__(s, time, uses, dst, ntmp, fmt, defer):
        s.time, s.uses, s.ntmp, s.fmt, s.defer = time, uses, ntmp, fmt, defer
        s.dsts = [] if dst is None else (dst if isinstance(dst, list) else [dst])
def build(odd):
    ops, vt, nv = [], {}, [0]
    def new(): nv[0] += 1; return nv[0]
    def add(time, uses, dst, inplace, ntmp, fmt, defer=False):
        o = Op(time, uses, dst, ntmp, fmt, defer); o.seq = len(ops); ops.append(o)
        for d in o.dsts: vt[d] = time
        return o
    slot = [0.0]
    def ext(arm, t, r):
        pb = 8 * arm; g = []
        for j in range(8):
            v = new(); g.append(v)
            add(slot[0], [], v, None, 0, (lambda d, j=j: lambda R, T: [f'vgf2p8affineqb zmm{R[d]}, zmm{pb + j}, qword ptr [rax + {8 * (t * 64 + r * 8 + j) - MB}]{{1to8}}, 0'])(v))
            slot[0] += 1
        def x3(a, b, c, lag):
            tm = max(vt[a], vt[b], vt[c]) + lag
            add(tm, [a, b, c], a, a, 0, lambda R, T: [f'vpternlogq zmm{R[a]}, zmm{R[b]}, zmm{R[c]}, 0x96']); vt[a] = tm
        x3(g[0], g[1], g[2], LG); x3(g[3], g[4], g[5], LG)
        tm = max(vt[g[6]], vt[g[7]]) + LG
        add(tm, [g[6], g[7]], g[6], g[6], 0, lambda R, T: [f'vpxorq zmm{R[g[6]]}, zmm{R[g[6]]}, zmm{R[g[7]]}']); vt[g[6]] = tm
        x3(g[0], g[3], g[6], 1.0)
        return g[0]
    def product(r, terms, o, masked):
        """terms: [(x, y)] registers-or-values; first is the AND, the rest fold in with a ^ (b & c)"""
        za, zb = r, 8 + r
        p = new()
        (x0, y0) = terms[0]
        tm = vt[y0] + 1.0
        add(tm, [y0], p, None, 0, lambda R, T: [f'vpandq zmm{R[p]}, zmm{za}, zmm{R[y0]}'])
        for (x, y) in terms[1:]:
            us = [p, x] + ([y] if y != 'zb' else [])
            tm = max(vt[u] for u in us) + 1.0
            add(tm, us, p, p, 0, (lambda x, y: lambda R, T: [f'vpternlogq zmm{R[p]}, zmm{R[x]}, zmm{zb if y == "zb" else R[y]}, 0x78'])(x, y)); vt[p] = tm
        tm = vt[p] + 1.0
        add(tm, [p], p, p, 0, lambda R, T: [f'vgf2p8affineqb zmm{R[p]}, zmm30, zmm{R[p]}, 0']); vt[p] = tm
        tm = vt[p] + LG
        base = HY if odd else HB
        add(tm, [p], None, None, 0, lambda R, T: [f'vpermb zmm{R[p]}' + ('{k1}{z}' if masked else '') + f', zmm31, zmm{R[p]}', f'vmovdqa64 zmmword ptr [rsp + {base + 64 * o}], zmm{R[p]}'])
        if odd:
            for i, (xs, ts) in enumerate(((0, 0), (0, 1), (1, 0), (1, 1))):
                c1, c2 = new(), new(); imm = ts | xs << 4
                t1 = tm + 3.0 + LC + SP * i
                add(t1, [], [c1, c2], None, 0, (lambda c1, c2, imm: lambda R, T: [f'vpclmulqdq zmm{R[c1]}, zmm28, zmmword ptr [rsp + {HB + 64 * o}], {imm:#04x}',
                                                                              f'vpclmulqdq zmm{R[c2]}, zmm29, zmmword ptr [rsp + {HY + 64 * o}], {imm:#04x}'])(c1, c2, imm), True)
                add(t1 + LCT, [c1, c2], None, None, 0, (lambda c1, c2, i: lambda R, T: [f'vpternlogq zmm{R[c1]}, zmm{R[c2]}, zmmword ptr [r9 + {64 * (4 * o + i)}], 0x96', f'vmovdqu64 zmmword ptr [r9 + {64 * (4 * o + i)}], zmm{R[c1]}'])(c1, c2, i))
    for r in range(8):
        a1 = ext(0, 0, r); b1 = ext(1, 0, r)
        product(r, [(None, b1), (a1, 'zb')], r, False)
        a2 = ext(0, 1, r); b2 = ext(1, 1, r)
        product(r, [(None, b2), (a1, b1), (a2, 'zb')], 8 + r, False)
        if r < 4:
            a3 = ext(0, 2, r); b3 = ext(1, 2, r)
            product(r, [(None, b3), (a1, b2), (a2, b1), (a3, 'zb')], 16 + r, r == 3)
    assert slot[0] == 320
    # plane staging for the next 64 words: 32 units of two permutes, evenly spread
    units = []
    for arm, ptr in ((0, 'r10'), (1, 'r11')):
        ba, bb = BA + arm * 512, BB + arm * 512
        lv = [[], [], [], []]
        for i in range(0, 8, 2):
            lv[0].append((lambda i, ptr=ptr, ba=ba: lambda R, T: [f'vmovdqa64 zmm{T[0]}, zmmword ptr [rdi + {O_PIN}]', f'vpermb zmm{T[1]}, zmm{T[0]}, zmmword ptr [{ptr} + {64 * i}]', f'vpermb zmm{T[0]}, zmm{T[0]}, zmmword ptr [{ptr} + {64 * i + 64}]',
                                                           f'vmovdqa64 zmmword ptr [rsp + {ba + 64 * i}], zmm{T[1]}', f'vmovdqa64 zmmword ptr [rsp + {ba + 64 * i + 64}], zmm{T[0]}'])(i))
        def pair(src, x, y, dst, o0, o1, sa, sb):
            return lambda R, T: [f'vmovdqa64 zmm{T[1]}, zmmword ptr [rsp + {src + 64 * x}]', f'vmovdqa64 zmm{T[0]}, zmmword ptr [rdi + {sa}]',
                                 f'vpermi2q zmm{T[0]}, zmm{T[1]}, zmmword ptr [rsp + {src + 64 * y}]', f'vmovdqa64 zmmword ptr [rsp + {dst + 64 * o0}], zmm{T[0]}',
                                 f'vmovdqa64 zmm{T[0]}, zmmword ptr [rdi + {sb}]',
                                 f'vpermi2q zmm{T[0]}, zmm{T[1]}, zmmword ptr [rsp + {src + 64 * y}]', f'vmovdqa64 zmmword ptr [rsp + {dst + 64 * o1}], zmm{T[0]}']
        for q in range(4): lv[1].append(pair(ba, 2 * q, 2 * q + 1, bb, 2 * q, 2 * q + 1, O_S[0], O_S[1]))
        for h in range(2):
            for q in range(2): lv[2].append(pair(bb, 4 * q + h, 4 * q + 2 + h, ba, 4 * h + 2 * q, 4 * h + 2 * q + 1, O_S[2], O_S[3]))
        for h in range(2):
            for j in range(2): lv[3].append(pair(ba, 4 * h + j, 4 * h + 2 + j, bb, 4 * h + 2 * j, 4 * h + 2 * j + 1, O_S[4], O_S[5]))
        units.append(lv)
    seqs = [units[arm][l][i] for l in range(4) for i in range(4) for arm in range(2)]
    for u, f in enumerate(seqs): add((u + 0.5) * 320.0 / 32, [], None, None, 2, f, True)
    if PF:
        for i in range(8):
            for ptr in ('r10', 'r11'): add((i + 0.25) * 40.0, [], None, None, 0, (lambda i, ptr: lambda R, T: [f'prefetcht0 byte ptr [{ptr} + {PF + 64 * i}]'])(i, ptr))
    return ops
def emit(ops, pool):
    order = sorted(ops, key=lambda o: (o.time, o.seq))
    last = {}
    for i, o in enumerate(order):
        for v in o.uses: last[v] = i
    R, free, peak, i, ndef, npull = {}, list(pool), 0, 0, 0, [0]
    while i < len(order):
        o = order[i]
        need = sum(1 for d in o.dsts if d not in R) + o.ntmp
        if need > len(free):
            if o.defer and i + 1 < len(order) and not order[i + 1].defer and not set(order[i + 1].uses) & set(o.dsts):
                # plane staging and multiplies wait one position
                order[i], order[i + 1] = order[i + 1], order[i]; ndef += 1
            else:
                # otherwise pull forward the nearest later op that releases registers and whose inputs exist
                for j in range(i + 1, min(i + 60, len(order))):
                    p = order[j]
                    if p.ntmp == 0 and all(v in R for v in p.uses) and sum(1 for v in dict.fromkeys(p.uses) if last[v] == j) > sum(1 for d in p.dsts if d not in R):
                        order.insert(i, order.pop(j)); npull[0] += 1; break
                else: raise AssertionError(f'out of registers at op {i} (time {o.time}); lower --lg')
            last = {}
            for j, p in enumerate(order):
                for v in p.uses: last[v] = j
            continue
        for d in o.dsts:
            if d not in R: R[d] = free.pop(0)
        T = [free.pop(0) for _ in range(o.ntmp)]
        peak = max(peak, len(pool) - len(free))
        for s in o.fmt(R, T): e(s)
        for t in T: free.insert(0, t)
        for v in dict.fromkeys(o.uses):
            if last[v] == i: free.append(R.pop(v))
        i += 1
    assert len(free) == len(pool), (len(free), len(pool))
    return peak, ndef, npull[0]
def load_planes():
    for arm in range(2):
        for i in range(8): e(f'vmovdqa64 zmm{8 * arm + i}, zmmword ptr [rsp + {BB + arm * 512 + 64 * i}]')
def planes_now(pa, pb):
    for arm, ptr in ((0, pa), (1, pb)):
        ba, bb = BA + arm * 512, BB + arm * 512
        e(f'vmovdqa64 zmm16, zmmword ptr [rdi + {O_PIN}]')
        for i in range(8): e(f'vpermb zmm17, zmm16, zmmword ptr [{ptr} + {64 * i}]'); e(f'vmovdqa64 zmmword ptr [rsp + {ba + 64 * i}], zmm17')
        def pair(src, x, y, dst, o0, o1, sa, sb):
            e(f'vmovdqa64 zmm18, zmmword ptr [rsp + {src + 64 * x}]'); e(f'vmovdqa64 zmm16, zmmword ptr [rdi + {sa}]'); e(f'vmovdqa64 zmm17, zmmword ptr [rdi + {sb}]')
            e(f'vpermi2q zmm16, zmm18, zmmword ptr [rsp + {src + 64 * y}]'); e(f'vpermi2q zmm17, zmm18, zmmword ptr [rsp + {src + 64 * y}]')
            e(f'vmovdqa64 zmmword ptr [rsp + {dst + 64 * o0}], zmm16'); e(f'vmovdqa64 zmmword ptr [rsp + {dst + 64 * o1}], zmm17')
        for q in range(4): pair(ba, 2 * q, 2 * q + 1, bb, 2 * q, 2 * q + 1, O_S[0], O_S[1])
        for h in range(2):
            for q in range(2): pair(bb, 4 * q + h, 4 * q + 2 + h, ba, 4 * h + 2 * q, 4 * h + 2 * q + 1, O_S[2], O_S[3])
        for h in range(2):
            for j in range(2): pair(ba, 4 * h + j, 4 * h + 2 + j, bb, 4 * h + 2 * j, 4 * h + 2 * j + 1, O_S[4], O_S[5])
    load_planes()
L += [f'# GENERATED by gen_asm2.py --lg {LG} --lc {LC} --sp {SP} --lct {LCT} --pf {PF}. Zook AG suffix kernel, hand-scheduled loop; see the generator.',
      '    .text', '    .p2align 6', f'    .globl {SYM}', f'    .type {SYM},@function', SYM + ':']
e('push rbp'); e('mov rbp, rsp'); e('and rsp, -64'); e(f'sub rsp, {FRAME}')
e('mov rax, 0x0000FFFFFFFFFFFF'); e('kmovq k1, rax'); e(f'lea rax, [rdi + {O_M + MB}]')
e(f'vmovdqa64 zmm30, zmmword ptr [rdi + {O_EYE}]'); e(f'vmovdqa64 zmm31, zmmword ptr [rdi + {O_POUT}]')
planes_now('rsi', 'rdx')
e('.p2align 5'); L.append(f'.L{SYM}_group:')
e('lea r10, [rsi + 512]'); e('lea r11, [rdx + 512]')
pk0 = emit(build(0), list(range(16, 30)))
load_planes()
e('lea r10, [rsi + 1024]'); e('lea r11, [rdx + 1024]'); e('cmp r8, 1'); e(f'jne .L{SYM}_next')
e('lea r10, [rsi + 512]'); e('lea r11, [rdx + 512]')     # last group: rebuild its own second half (unused) instead of reading past the end
L.append(f'.L{SYM}_next:')
e('vbroadcasti64x2 zmm28, xmmword ptr [rcx]'); e('vbroadcasti64x2 zmm29, xmmword ptr [rcx + 16]')
pk1 = emit(build(1), list(range(16, 28)))
load_planes()
e('add rsi, 1024'); e('add rdx, 1024'); e('add rcx, 32'); e('dec r8'); e(f'jnz .L{SYM}_group')
e('vzeroupper'); e('mov rsp, rbp'); e('pop rbp'); e('ret')
L.append(f'    .size {SYM}, .-{SYM}')
L.insert(1, f'# (peak pool registers in use, deferred positions, logic uops pulled forward): even half {pk0} of 14, odd half {pk1} of 12')
print('\n'.join(L))
