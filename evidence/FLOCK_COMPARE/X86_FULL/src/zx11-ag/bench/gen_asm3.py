#!/usr/bin/env python3
"""Generator of the hand-scheduled x86-64 loop of the Zook AG suffix kernel (AVX-512 VBMI + GFNI + VPCLMULQDQ), Intel
syntax, for `core::arch::global_asm!(.., options(raw))`.

  void SYM(const K *k, const u64 *a, const u64 *b, const u64 *tw, size_t n, __m512i *acc)     (System V)
  k:   `g::K`: perm_in, s1a, s1b, s2a, s2b, s3a, s3b, eye, perm_out (9 x 64 bytes), m[192] u64, km[4] u64 (byte masks of
       the third product byte per byte position: all ones, all ones, all ones, low 48)
  a,b: n groups of 128 words;  tw: per group [w.lo, w.hi, (w x^64).lo, (w x^64).hi];
  acc: 80 zmm, unreduced: acc[4o + 2j + h], output byte o, j = 0 even slots / 1 odd slots, h = 0 low / 1 high half.

What is scheduled by hand, and why (measured on Golden Cove, X86_FULL/AG_KERNEL2.md):
  * A 512-bit GFNI affine runs only on port 0; permutes and carry-less multiplies only on port 5; XOR/AND/ternary logic on
    either. The renamer binds a two-port uop when it is issued, by the unexecuted uops per port, so logic issued right
    behind the affines it waits for sits in port 5's count and pushes later logic onto port 0. Here every logic uop is
    issued `LG` affine slots after its inputs, and the port-5 work (the plane transposes of the NEXT 64 words, output
    transposes, multiplies) is spread between the affines.
  * The loop must stay in the decoded-uop cache: one half is four two-iteration loops over the byte position (one per
    level of the plane transpose), about 10 KiB in all, instead of 25 KiB of straight-line code that decodes too slowly.
  * Registers by liveness, no spills. zmm0-15 byte planes of a and b (also kept in memory for the per-position operand),
    zmm28 w, zmm29 w x^64, zmm30 bit-transpose matrix, zmm31 perm_out, k1 byte mask; pool zmm16-27 (+28, 29 in the even half).
Options: --lg N (logic lag in affine slots) --lc N --sp N --lct N (multiply lag, spacing, accumulate lag) --pf BYTES
(software prefetch distance; 0 = none) --sym NAME"""
import sys
def opt(name, default, cast=float):
    return cast(sys.argv[sys.argv.index(name) + 1]) if name in sys.argv else default
LG, LC, SP, LCT, PF = opt('--lg', 4.0), opt('--lc', 3.0), opt('--sp', 3.0), opt('--lct', 3.0), opt('--pf', 0, int)
SYM = opt('--sym', 'zook_ag_chunk_v3', str)
O_PIN, O_S, O_EYE, O_POUT, O_M, O_KM = 0, [64, 128, 192, 256, 320, 384], 448, 512, 576, 576 + 192 * 8
HB, HY, BA, BB, PL0, PL1, FRAME = 0, 20 * 64, 40 * 64, 56 * 64, 72 * 64, 88 * 64, 104 * 64
L = []
def e(s): L.append('    ' + s)
def mem(base, disp, idx=None, scale=1):
    s = base + (f' + {idx}*{scale}' if idx and scale != 1 else (f' + {idx}' if idx else ''))
    return f'[{s} + {disp}]' if disp > 0 else (f'[{s} - {-disp}]' if disp < 0 else f'[{s}]')
class Op:
    __slots__ = ('time', 'seq', 'uses', 'dsts', 'ntmp', 'fmt', 'defer')
    def __init__(s, time, uses, dst, ntmp, fmt, defer):
        s.time, s.uses, s.ntmp, s.fmt, s.defer = time, uses, ntmp, fmt, defer
        s.dsts = [] if dst is None else (dst if isinstance(dst, list) else [dst])
def build(odd, level):
    """ops of one byte position r (rbx = 64 r) of plane-transpose level `level` (r = 2 level, 2 level + 1)"""
    t2 = level < 2
    ops, vt, nv = [], {}, [0]
    def new(): nv[0] += 1; return nv[0]
    def add(time, uses, dst, ntmp, fmt, defer=False):
        o = Op(time, uses, dst, ntmp, fmt, defer); o.seq = len(ops); ops.append(o)
        for d in o.dsts: vt[d] = time
    slot = [0.0]
    def ext(arm, t):
        pb = 8 * arm; g = []
        for j in range(8):
            v = new(); g.append(v)
            add(slot[0], [], v, 0, (lambda d, j: lambda R, T: [f'vgf2p8affineqb zmm{R[d]}, zmm{pb + j}, qword ptr {mem("rax", 8 * j + 512 * (t - 1))}{{1to8}}, 0'])(v, j))
            slot[0] += 1
        def x3(a, b, c, lag):
            tm = max(vt[a], vt[b], vt[c]) + lag
            add(tm, [a, b, c], a, 0, lambda R, T: [f'vpternlogq zmm{R[a]}, zmm{R[b]}, zmm{R[c]}, 0x96'])
        x3(g[0], g[1], g[2], LG); x3(g[3], g[4], g[5], LG)
        add(max(vt[g[6]], vt[g[7]]) + LG, [g[6], g[7]], g[6], 0, lambda R, T: [f'vpxorq zmm{R[g[6]]}, zmm{R[g[6]]}, zmm{R[g[7]]}'])
        x3(g[0], g[3], g[6], 1.0)
        return g[0]
    def product(terms, t, masked):
        """terms[0] = y (AND with plane r of a); then (x, y): p ^= x & y, y = 'zb' for plane r of b"""
        p = new(); y0 = terms[0]
        add(vt[y0] + 1.0, [y0], p, 0, lambda R, T: [f'vpandq zmm{R[p]}, zmm{R[y0]}, zmmword ptr {mem("r12", 0, "rbx")}'])
        for (x, y) in terms[1:]:
            us = [p, x] + ([y] if y != 'zb' else [])
            add(max(vt[u] for u in us) + 1.0, us, p, 0, (lambda x, y: lambda R, T: [f'vpternlogq zmm{R[p]}, zmm{R[x]}, ' + (f'zmmword ptr {mem("r12", 512, "rbx")}' if y == 'zb' else f'zmm{R[y]}') + ', 0x78'])(x, y))
        add(vt[p] + 1.0, [p], p, 0, lambda R, T: [f'vgf2p8affineqb zmm{R[p]}, zmm30, zmm{R[p]}, 0'])
        tm = vt[p] + LG
        add(tm, [p], None, 0, lambda R, T: [f'vpermb zmm{R[p]}' + ('{k1}{z}' if masked else '') + f', zmm31, zmm{R[p]}', f'vmovdqa64 zmmword ptr {mem("rsp", (HY if odd else HB) + 512 * t, "rbx")}, zmm{R[p]}'])
        if odd:
            for i, (xs, ts) in enumerate(((0, 0), (0, 1), (1, 0), (1, 1))):
                c1, c2 = new(), new(); imm = ts | xs << 4
                t1 = tm + 3.0 + LC + SP * i
                add(t1, [], [c1, c2], 0, (lambda c1, c2, imm: lambda R, T: [f'vpclmulqdq zmm{R[c1]}, zmm28, zmmword ptr {mem("rsp", HB + 512 * t, "rbx")}, {imm:#04x}',
                                                                        f'vpclmulqdq zmm{R[c2]}, zmm29, zmmword ptr {mem("rsp", HY + 512 * t, "rbx")}, {imm:#04x}'])(c1, c2, imm), True)
                add(t1 + LCT, [c1, c2], None, 0, (lambda c1, c2, i: lambda R, T: [f'vpternlogq zmm{R[c1]}, zmm{R[c2]}, zmmword ptr {mem("r9", 2048 * t + 64 * i, "rbx", 4)}, 0x96',
                                                                              f'vmovdqu64 zmmword ptr {mem("r9", 2048 * t + 64 * i, "rbx", 4)}, zmm{R[c1]}'])(c1, c2, i))
    a1 = ext(0, 0); b1 = ext(1, 0); product([b1, (a1, 'zb')], 0, False)
    a2 = ext(0, 1); b2 = ext(1, 1); product([b2, (a1, b1), (a2, 'zb')], 1, False)
    if t2: a3 = ext(0, 2); b3 = ext(1, 2); product([b3, (a1, b2), (a2, b1), (a3, 'zb')], 2, True)
    ng = slot[0]
    # plane staging for the next 64 words: this level's four units (two permutes each)
    units = []
    for u in range(2):
        for arm, ptr in ((0, 'r10'), (1, 'r11')):
            ba, bb = BA + arm * 512, BB + arm * 512
            def pair(x, y, d0, d1, sa, sb):
                return lambda R, T: [f'vmovdqa64 zmm{T[1]}, zmmword ptr {x}', f'vmovdqa64 zmm{T[0]}, zmmword ptr [rdi + {sa}]', f'vpermi2q zmm{T[0]}, zmm{T[1]}, zmmword ptr {y}', f'vmovdqa64 zmmword ptr {d0}, zmm{T[0]}',
                                     f'vmovdqa64 zmm{T[0]}, zmmword ptr [rdi + {sb}]', f'vpermi2q zmm{T[0]}, zmm{T[1]}, zmmword ptr {y}', f'vmovdqa64 zmmword ptr {d1}, zmm{T[0]}']
            if level == 0:
                units.append((lambda u, ptr, ba: lambda R, T: [f'vmovdqa64 zmm{T[0]}, zmmword ptr [rdi + {O_PIN}]', f'vpermb zmm{T[1]}, zmm{T[0]}, zmmword ptr {mem(ptr, 128 * u, "rbx", 4)}', f'vpermb zmm{T[0]}, zmm{T[0]}, zmmword ptr {mem(ptr, 128 * u + 64, "rbx", 4)}',
                                                               f'vmovdqa64 zmmword ptr {mem("rsp", ba + 128 * u, "rbx", 4)}, zmm{T[1]}', f'vmovdqa64 zmmword ptr {mem("rsp", ba + 128 * u + 64, "rbx", 4)}, zmm{T[0]}'])(u, ptr, ba))
            elif level == 1:
                units.append(pair(mem('rsp', ba - 512 + 128 * u, 'rbx', 4), mem('rsp', ba - 512 + 128 * u + 64, 'rbx', 4), mem('rsp', bb - 512 + 128 * u, 'rbx', 4), mem('rsp', bb - 512 + 128 * u + 64, 'rbx', 4), O_S[0], O_S[1]))
            elif level == 2:
                units.append(pair(mem('rsp', bb - 256 + 256 * u, 'rbx'), mem('rsp', bb - 256 + 256 * u + 128, 'rbx'), mem('rsp', ba - 1024 + 128 * u, 'rbx', 4), mem('rsp', ba - 1024 + 128 * u + 64, 'rbx', 4), O_S[2], O_S[3]))
            else:
                units.append(pair(mem('rsp', ba - 1536 + 64 * u, 'rbx', 4), mem('rsp', ba - 1536 + 64 * u + 128, 'rbx', 4), mem('r13', 512 * arm - 1536 + 128 * u, 'rbx', 4), mem('r13', 512 * arm - 1536 + 128 * u + 64, 'rbx', 4), O_S[4], O_S[5]))
    for u, f in enumerate(units): add((u + 0.5) * ng / 4, [], None, 2, f, True)
    if PF:
        for q, ptr in enumerate(('r10', 'r11')): add((q + 0.3) * ng / 2, [], None, 0, (lambda ptr: lambda R, T: [f'prefetcht0 byte ptr {mem(ptr, PF, "rbx")}'])(ptr))
    return ops
def emit(ops, pool):
    order = sorted(ops, key=lambda o: (o.time, o.seq))
    def lasts():
        last = {}
        for j, p in enumerate(order):
            for v in p.uses: last[v] = j
        return last
    last = lasts()
    R, free, peak, i, ndef, npull = {}, list(pool), 0, 0, 0, 0
    while i < len(order):
        o = order[i]
        if sum(1 for d in o.dsts if d not in R) + o.ntmp > len(free):
            if o.defer and i + 1 < len(order) and not order[i + 1].defer and not set(order[i + 1].uses) & set(o.dsts):
                order[i], order[i + 1] = order[i + 1], order[i]; ndef += 1          # staging and multiplies wait one position
            else:                                                                  # else pull forward the nearest op that releases registers
                for j in range(i + 1, min(i + 60, len(order))):
                    p = order[j]
                    if p.ntmp == 0 and all(v in R for v in p.uses) and sum(1 for v in dict.fromkeys(p.uses) if last[v] == j) > sum(1 for d in p.dsts if d not in R):
                        order.insert(i, order.pop(j)); npull += 1; break
                else: raise AssertionError(f'out of registers at op {i} (time {o.time}); lower --lg')
            last = lasts(); continue
        for d in o.dsts:
            if d not in R: R[d] = free.pop(0)
        T = [free.pop(0) for _ in range(o.ntmp)]
        peak = max(peak, len(pool) - len(free))
        for s in o.fmt(R, T): e(s)
        for t in T: free.insert(0, t)
        for v in dict.fromkeys(o.uses):
            if last[v] == i: free.append(R.pop(v))
        i += 1
    assert len(free) == len(pool) and not R
    return peak, ndef, npull
def load_planes(base):
    for i in range(16): e(f'vmovdqa64 zmm{i}, zmmword ptr {mem(base, 64 * i)}')
def planes_now():
    """planes of the first 64 words (cold path, once per call): a from rsi, b from rdx, into [r12], then registers"""
    for arm, ptr in ((0, 'rsi'), (1, 'rdx')):
        ba, bb = BA + arm * 512, BB + arm * 512
        e(f'vmovdqa64 zmm16, zmmword ptr [rdi + {O_PIN}]')
        for i in range(8): e(f'vpermb zmm17, zmm16, zmmword ptr {mem(ptr, 64 * i)}'); e(f'vmovdqa64 zmmword ptr [rsp + {ba + 64 * i}], zmm17')
        def pair(x, y, d0, d1, sa, sb):
            e(f'vmovdqa64 zmm18, zmmword ptr {x}'); e(f'vmovdqa64 zmm16, zmmword ptr [rdi + {sa}]'); e(f'vmovdqa64 zmm17, zmmword ptr [rdi + {sb}]')
            e(f'vpermi2q zmm16, zmm18, zmmword ptr {y}'); e(f'vpermi2q zmm17, zmm18, zmmword ptr {y}')
            e(f'vmovdqa64 zmmword ptr {d0}, zmm16'); e(f'vmovdqa64 zmmword ptr {d1}, zmm17')
        s = lambda b, i: mem('rsp', b + 64 * i)
        for q in range(4): pair(s(ba, 2 * q), s(ba, 2 * q + 1), s(bb, 2 * q), s(bb, 2 * q + 1), O_S[0], O_S[1])
        for h in range(2):
            for q in range(2): pair(s(bb, 4 * q + h), s(bb, 4 * q + 2 + h), s(ba, 4 * h + 2 * q), s(ba, 4 * h + 2 * q + 1), O_S[2], O_S[3])
        for h in range(2):
            for j in range(2): pair(s(ba, 4 * h + j), s(ba, 4 * h + 2 + j), mem('r12', 512 * arm + 64 * (4 * h + 2 * j)), mem('r12', 512 * arm + 64 * (4 * h + 2 * j + 1)), O_S[4], O_S[5])
    load_planes('r12')
stats = []
def half(odd):
    e('xor ebx, ebx'); e(f'lea rax, [rdi + {O_M + 512}]'); e(f'lea r14, [rdi + {O_KM}]')
    for level in range(4):
        e('.p2align 5'); L.append(f'.L{SYM}_h{odd}l{level}:')
        if level < 2: e('kmovq k1, qword ptr [r14]'); e('add r14, 8')
        stats.append(emit(build(odd, level), list(range(16, 28 if odd else 30))))
        e('add rax, 64'); e('add rbx, 64'); e(f'cmp ebx, {128 * (level + 1)}'); e(f'jne .L{SYM}_h{odd}l{level}')
    load_planes('r13'); e('xchg r12, r13')
L += [f'# GENERATED by gen_asm3.py --lg {LG} --lc {LC} --sp {SP} --lct {LCT} --pf {PF}. Zook AG suffix kernel, hand-scheduled loop; see the generator.',
      '    .text', '    .p2align 6', f'    .globl {SYM}', f'    .type {SYM},@function', SYM + ':']
for r in ('rbp', 'rbx', 'r12', 'r13', 'r14'): e('push ' + r)
e('mov rbp, rsp'); e('and rsp, -64'); e(f'sub rsp, {FRAME}')
e(f'vmovdqa64 zmm30, zmmword ptr [rdi + {O_EYE}]'); e(f'vmovdqa64 zmm31, zmmword ptr [rdi + {O_POUT}]')
e(f'lea r12, [rsp + {PL0}]'); e(f'lea r13, [rsp + {PL1}]')
planes_now()
e('.p2align 5'); L.append(f'.L{SYM}_group:')
e('lea r10, [rsi + 512]'); e('lea r11, [rdx + 512]')
half(0)
e('lea r10, [rsi + 1024]'); e('lea r11, [rdx + 1024]'); e('cmp r8, 1'); e(f'jne .L{SYM}_next')
e('lea r10, [rsi + 512]'); e('lea r11, [rdx + 512]')     # last group: rebuild its own second half (unused) instead of reading past the end
L.append(f'.L{SYM}_next:')
e('vbroadcasti64x2 zmm28, xmmword ptr [rcx]'); e('vbroadcasti64x2 zmm29, xmmword ptr [rcx + 16]')
half(1)
e('add rsi, 1024'); e('add rdx, 1024'); e('add rcx, 32'); e('dec r8'); e(f'jnz .L{SYM}_group')
e('vzeroupper'); e('mov rsp, rbp')
for r in ('r14', 'r13', 'r12', 'rbx', 'rbp'): e('pop ' + r)
e('ret'); L.append(f'    .size {SYM}, .-{SYM}')
L.insert(1, '# (peak pool registers, staging/multiply deferrals, logic uops pulled forward) per loop body: ' + ' '.join(str(s) for s in stats))
print('\n'.join(L))
