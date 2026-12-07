#!/usr/bin/env python3
# Summarize functions holding GFNI ops in an objdump: op-class sequence (G affine, P p5-only permute, C clmul, x flex logic,
# L load-only move, S store, m reg move, . other), with counts.
import sys, re, collections
f = sys.argv[1]; want = sys.argv[2] if len(sys.argv) > 2 else None
cur = None; funcs = collections.OrderedDict()
for line in open(f, errors='replace'):
    m = re.match(r'^[0-9a-f]+ <(.*)>:$', line)
    if m: cur = m.group(1); funcs[cur] = []; continue
    m = re.match(r'^\s*[0-9a-f]+:\s+(\S+)\s*(.*)$', line)
    if m and cur is not None: funcs[cur].append((m.group(1), m.group(2)))
def cls(op, args):
    mem = '(' in args
    if op.startswith('vgf2p8affine'): return 'G'
    if op.startswith(('vpermb', 'vpermt2q', 'vpermi2q', 'vpunpck', 'vshuf', 'vperm', 'valign', 'vpshuf', 'vinsert', 'vextract', 'vpbroadcast')): return 'P' if not (op.startswith('vpbroadcast') and mem) else 'L'
    if op.startswith('vpclmul'): return 'C'
    if op.startswith(('vpternlog', 'vpxor', 'vpand', 'vpor', 'vxorp', 'vandp')): return 'x'
    if op.startswith(('vmovdq', 'vmovap', 'vmovup')):
        a = args.split(',')
        if '(' in a[-1]: return 'S'
        if mem: return 'L'
        return 'm'
    if op.startswith('j'): return '|'
    return '.'
for name, ins in funcs.items():
    s = ''.join(cls(o, a) for o, a in ins)
    if s.count('G') < 100: continue
    if want and want not in name: continue
    c = collections.Counter(s)
    print('==', name[:150], len(ins), dict(c))
    stk = sum(1 for o, a in ins if cls(o, a) == 'S' and 'rsp' in a); lds = sum(1 for o, a in ins if 'rsp' in a and cls(o, a) != 'S' and (o.startswith('v')))
    print('   zmm/ymm stack stores', stk, 'stack reads (loads or memory operands)', lds)
    if len(sys.argv) > 3: print(s)
