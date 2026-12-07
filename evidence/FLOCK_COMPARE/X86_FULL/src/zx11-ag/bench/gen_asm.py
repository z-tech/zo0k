#!/usr/bin/env python3
"""Generates the hand-scheduled x86-64 (AVX-512 VBMI + GFNI + VPCLMULQDQ) loop of the Zook AG suffix kernel, Intel syntax,
for `core::arch::global_asm!(.., options(raw))`.   Usage: gen_asm.py [--nostage] [--sym NAME] > ag_chunk.s

  void SYM(const K *k, const u64 *a, const u64 *b, const u64 *tw, size_t n, __m512i *acc)     (System V)
  k:   constants, layout of `g::K` (perm_in, s1a, s1b, s2a, s2b, s3a, s3b, eye, perm_out: 9 x 64 bytes; then m[192] u64)
  a,b: n groups of 128 words each;  tw: per group [w.lo, w.hi, (w x^64).lo, (w x^64).hi];  acc: 80 zmm, unreduced
       (acc[4o + 2j + h]: output byte o, j = 0 even slots / 1 odd slots, h = 0 low / 1 high product half).

Register plan (no spills; every temporary is named here):
  zmm0-7  byte planes of a (current 64 words)      zmm8-15 byte planes of b
  zmm16..21 = a1 b1 a2 b2 a3 b3 (extension bytes of the current byte position)
  zmm22-24 scratch (XOR trees, plane staging, multiplies)   zmm25 product / slice vector   zmm26 scratch
  zmm27 perm_in   zmm28 w   zmm29 w x^64   zmm30 bit-transpose matrix   zmm31 perm_out   k1 = 48-byte mask
Software pipelining: the 64 permutes (port 5) that build the planes of the NEXT 64 words are spread over the 8 byte
positions of the current half, between the GFNI runs (port 0); in the odd half the 8 carry-less multiplies of an output
byte follow its transpose directly. Stack: 20 slice vectors of the even half, 4 x 8 staging vectors."""
import sys
STAGED = '--nostage' not in sys.argv
SYM = sys.argv[sys.argv.index('--sym') + 1] if '--sym' in sys.argv else 'zook_ag_chunk_v1'
O_PIN, O_S = 0, [64, 128, 192, 256, 320, 384]; O_EYE, O_POUT, O_M = 448, 512, 576
MB = 768                                    # rax = k + O_M + MB, so every matrix displacement fits disp8*8
HB, BA, BB = 0, 20 * 64, 36 * 64             # stack: slices; staging A (a: 8, b: 8); staging B (a: 8, b: 8)
FRAME = 52 * 64
L = []
def e(s): L.append('    ' + s)
def lab(s): L.append(s + ':')
A1, B1, A2, B2, A3, B3 = 16, 17, 18, 19, 20, 21
def stage_units(pa, pb):
    """64 permutes as 32 units per arm-pair order; returns list of 8 steps x 4 slots, each slot a list of lines"""
    steps = [[] for _ in range(8)]
    for arm, ptr in ((0, pa), (1, pb)):
        ba, bb = BA + arm * 512, BB + arm * 512
        per = [[] for _ in range(8)]
        for i in range(8):                   # T: byte transpose inside each 8-word row -> staging A
            per[i // 4].append([f'vpermb zmm22, zmm27, zmmword ptr [{ptr} + {64 * i}]', f'vmovdqa64 zmmword ptr [rsp + {ba + 64 * i}], zmm22'])
        def pair(src, x, y, dst, o0, o1, sa, sb):
            return [f'vmovdqa64 zmm24, zmmword ptr [rsp + {src + 64 * x}]', f'vmovdqa64 zmm22, zmmword ptr [rdi + {sa}]', f'vmovdqa64 zmm23, zmmword ptr [rdi + {sb}]',
                    f'vpermi2q zmm22, zmm24, zmmword ptr [rsp + {src + 64 * y}]', f'vpermi2q zmm23, zmm24, zmmword ptr [rsp + {src + 64 * y}]',
                    f'vmovdqa64 zmmword ptr [rsp + {dst + 64 * o0}], zmm22', f'vmovdqa64 zmmword ptr [rsp + {dst + 64 * o1}], zmm23']
        for q in range(4): per[2 + q // 2].append(pair(ba, 2 * q, 2 * q + 1, bb, 2 * q, 2 * q + 1, O_S[0], O_S[1]))          # U -> B
        for h in range(2):
            for q in range(2): per[4 + h].append(pair(bb, 4 * q + h, 4 * q + 2 + h, ba, 4 * h + 2 * q, 4 * h + 2 * q + 1, O_S[2], O_S[3]))  # V -> A
        for h in range(2):
            for j in range(2): per[6 + h].append(pair(ba, 4 * h + j, 4 * h + 2 + j, bb, 4 * h + 2 * j, 4 * h + 2 * j + 1, O_S[4], O_S[5]))  # Z -> B
        for s in range(8):
            # T steps have 4 single units per arm, the others 2 pairs per arm: give each arm two slots per step
            u = per[s]
            if len(u) == 4: u = [u[0] + u[1], u[2] + u[3]]
            steps[s].append(u)
    return [[steps[s][0][0], steps[s][1][0], steps[s][0][1], steps[s][1][1]] for s in range(8)]
def load_planes():
    for arm in range(2):
        for i in range(8): e(f'vmovdqa64 zmm{8 * arm + i}, zmmword ptr [rsp + {BB + arm * 512 + 64 * i}]')
def aff(d, s, t, r, j): e(f'vgf2p8affineqb zmm{d}, zmm{s}, qword ptr [rax + {8 * (t * 64 + r * 8 + j) - MB}]{{1to8}}, 0')
def ext(d, pb, t, r):
    aff(d, pb + 0, t, r, 0); aff(22, pb + 1, t, r, 1); aff(23, pb + 2, t, r, 2); e(f'vpternlogq zmm{d}, zmm22, zmm23, 0x96')
    aff(22, pb + 3, t, r, 3); aff(23, pb + 4, t, r, 4); aff(24, pb + 5, t, r, 5); e('vpternlogq zmm22, zmm23, zmm24, 0x96')
    aff(23, pb + 6, t, r, 6); aff(24, pb + 7, t, r, 7); e('vpxorq zmm23, zmm23, zmm24'); e(f'vpternlogq zmm{d}, zmm22, zmm23, 0x96')
def sink(o, odd, masked=False):
    e('vgf2p8affineqb zmm25, zmm30, zmm25, 0')
    e('vpermb zmm25{k1}{z}, zmm31, zmm25' if masked else 'vpermb zmm25, zmm31, zmm25')
    if not odd: e(f'vmovdqa64 zmmword ptr [rsp + {HB + 64 * o}], zmm25'); return
    for i, (xs, ts) in enumerate(((0, 0), (0, 1), (1, 0), (1, 1))):
        c1, c2 = (22, 23) if i % 2 == 0 else (24, 26)
        e(f'vpclmulqdq zmm{c1}, zmm28, zmmword ptr [rsp + {HB + 64 * o}], {ts | xs << 4:#04x}')
        e(f'vpclmulqdq zmm{c2}, zmm25, zmm29, {xs | ts << 4:#04x}')
        e(f'vpternlogq zmm{c1}, zmm{c2}, zmmword ptr [r9 + {64 * (4 * o + i)}], 0x96')
        e(f'vmovdqu64 zmmword ptr [r9 + {64 * (4 * o + i)}], zmm{c1}')
def half(odd):
    st = stage_units('r10', 'r11') if STAGED else [[[]] * 4] * 8
    for r in range(8):
        za, zb = r, 8 + r
        ext(A1, 0, 0, r); [e(x) for x in st[r][0]]; ext(B1, 8, 0, r); [e(x) for x in st[r][1]]
        e(f'vpandq zmm25, zmm{za}, zmm{B1}'); e(f'vpternlogq zmm25, zmm{A1}, zmm{zb}, 0x78'); sink(r, odd)
        ext(A2, 0, 1, r); [e(x) for x in st[r][2]]; ext(B2, 8, 1, r); [e(x) for x in st[r][3]]
        e(f'vpandq zmm25, zmm{za}, zmm{B2}'); e(f'vpternlogq zmm25, zmm{A1}, zmm{B1}, 0x78'); e(f'vpternlogq zmm25, zmm{A2}, zmm{zb}, 0x78'); sink(8 + r, odd)
        if r < 4:
            ext(A3, 0, 2, r); ext(B3, 8, 2, r)
            e(f'vpandq zmm25, zmm{za}, zmm{B3}'); e(f'vpternlogq zmm25, zmm{A1}, zmm{B2}, 0x78'); e(f'vpternlogq zmm25, zmm{A2}, zmm{B1}, 0x78'); e(f'vpternlogq zmm25, zmm{A3}, zmm{zb}, 0x78')
            sink(16 + r, odd, masked=(r == 3))
def planes_now(pa, pb):
    for step in stage_units(pa, pb):
        for slot in step: [e(x) for x in slot]
    load_planes()
L += ['# GENERATED by gen_asm.py' + ('' if STAGED else ' --nostage') + '. Zook AG suffix kernel, hand-scheduled loop. See the generator for the register plan.',
      '    .text', '    .p2align 6', f'    .globl {SYM}', f'    .type {SYM},@function']
lab(SYM)
e('push rbp'); e('mov rbp, rsp'); e('and rsp, -64'); e(f'sub rsp, {FRAME}')
e('mov rax, 0x0000FFFFFFFFFFFF'); e('kmovq k1, rax'); e(f'lea rax, [rdi + {O_M + MB}]')
e(f'vmovdqa64 zmm27, zmmword ptr [rdi + {O_PIN}]'); e(f'vmovdqa64 zmm30, zmmword ptr [rdi + {O_EYE}]'); e(f'vmovdqa64 zmm31, zmmword ptr [rdi + {O_POUT}]')
if STAGED: planes_now('rsi', 'rdx')
e('.p2align 5')
lab(f'.L{SYM}_group')
if STAGED: e('lea r10, [rsi + 512]'); e('lea r11, [rdx + 512]')
else: planes_now('rsi', 'rdx')
half(0)
if STAGED:
    load_planes()
    e('lea r10, [rsi + 1024]'); e('lea r11, [rdx + 1024]'); e('cmp r8, 1'); e(f'jne .L{SYM}_next')
    e('lea r10, [rsi + 512]'); e('lea r11, [rdx + 512]')     # last group: rebuild its own second half (unused) instead of reading past the end
    lab(f'.L{SYM}_next')
else: planes_now('rsi + 512', 'rdx + 512')
e('vbroadcasti64x2 zmm28, xmmword ptr [rcx]'); e('vbroadcasti64x2 zmm29, xmmword ptr [rcx + 16]')
half(1)
if STAGED: load_planes()
e('add rsi, 1024'); e('add rdx, 1024'); e('add rcx, 32'); e('dec r8'); e(f'jnz .L{SYM}_group')
e('vzeroupper'); e('mov rsp, rbp'); e('pop rbp'); e('ret')
L.append(f'    .size {SYM}, .-{SYM}')
print('\n'.join(L))
