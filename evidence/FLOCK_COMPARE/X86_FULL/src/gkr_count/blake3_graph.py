#!/usr/bin/env python3
"""BLAKE3 compression as a Boolean AND/XOR graph, for the checkpoint-GKR count (Round 5 T2).

COUNTED, not measured. Every block built here is checked by simulation against a plain-integer BLAKE3 reference,
and the full 7-round compression against the published BLAKE3("") digest.

Representation. "Base" wires are block inputs (checkpoint bits, message bits) and gate outputs AND(x, y) + z
(degree-2 gates; carries, prefix generates and majority words are base wires). Every other wire
is linear: an XOR set of base wires plus a constant bit, stored as (python-int bitmask over base ids, const).
Rotations and XORs therefore cost nothing and never create a GKR layer; only ANDs do. Depth of an AND is
1 + max depth over the base wires in the support of its two inputs (inputs have depth 0): this is the ASAP layering
of the actual graph, so ripple adders that pipeline diagonally get their real (shorter) depth.

Adders (32-bit, mod 2^32; carry-in 0; carries c_1..c_31 needed):
  ripple   c_{i+1} = c_i + AND(x_i + c_i, y_i + c_i)           (one AND per carry; 31 ANDs)
  ks/bk/sk/hc  prefix networks (Kogge-Stone, Brent-Kung, Sklansky, Han-Carlson) on (G, P), g = xy, p = x + y,
           (G,P)o(G',P') = (G + P G', P P'); unused P products are removed by reachability.
Three-operand additions a + b + m (2 per G): 'seq' = two adders; 'csa' = majority layer W_i = m_i + AND(a_i+m_i,b_i+m_i)
then (a+b+m) + (W << 1) with one adder (Fable's carry-save form).
Run: python3 -I -B blake3_graph.py   (self-test)
"""
import random

MASK32 = 0xFFFFFFFF
IV = [0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19]
PERM = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8]
COLS = [(0, 4, 8, 12), (1, 5, 9, 13), (2, 6, 10, 14), (3, 7, 11, 15)]
DIAG = [(0, 5, 10, 15), (1, 6, 11, 12), (2, 7, 8, 13), (3, 4, 9, 14)]


# ---------------------------------------------------------------------------------------------------------------- reference
def rotr(x, n):
    return ((x >> n) | (x << (32 - n))) & MASK32


def g_ref(v, a, b, c, d, mx, my):
    v[a] = (v[a] + v[b] + mx) & MASK32
    v[d] = rotr(v[d] ^ v[a], 16)
    v[c] = (v[c] + v[d]) & MASK32
    v[b] = rotr(v[b] ^ v[c], 12)
    v[a] = (v[a] + v[b] + my) & MASK32
    v[d] = rotr(v[d] ^ v[a], 8)
    v[c] = (v[c] + v[d]) & MASK32
    v[b] = rotr(v[b] ^ v[c], 7)


def round_ref(v, m, half=None):
    if half in (None, 0):
        for i, (a, b, c, d) in enumerate(COLS):
            g_ref(v, a, b, c, d, m[2 * i], m[2 * i + 1])
    if half in (None, 1):
        for i, (a, b, c, d) in enumerate(DIAG):
            g_ref(v, a, b, c, d, m[8 + 2 * i], m[9 + 2 * i])


def compress_ref(cv, block, counter, block_len, flags):
    v = list(cv) + IV[:4] + [counter & MASK32, counter >> 32, block_len, flags]
    m = list(block)
    for r in range(7):
        round_ref(v, m)
        if r < 6:
            m = [m[PERM[i]] for i in range(16)]
    return [v[i] ^ v[i + 8] for i in range(8)] + [v[i + 8] ^ cv[i] for i in range(8)]


def blake3_empty():
    out = compress_ref(IV, [0] * 16, 0, 0, 1 | 2 | 8)
    return b''.join(w.to_bytes(4, 'little') for w in out[:8]).hex()


# ---------------------------------------------------------------------------------------------------------------- graph
class Circ:
    def __init__(self):
        self.kind = []      # 'in' or 'and'
        self.ins = []       # for 'and': (lin1, lin2)
        self.depth = []
        self.names = []

    def new_input(self, name):
        i = len(self.kind)
        self.kind.append('in'); self.ins.append(None); self.depth.append(0); self.names.append(name)
        return (1 << i, 0)

    def word_input(self, name):
        return [self.new_input((name, k)) for k in range(32)]

    def _dep(self, mask):
        d = 0
        while mask:
            low = mask & -mask
            i = low.bit_length() - 1
            if self.depth[i] > d:
                d = self.depth[i]
            mask ^= low
        return d

    def AND(self, x, y, z=(0, 0)):
        """New base wire AND(x, y) + z (a degree-2 gate; z linear, e.g. the previous carry, so that carries and
        prefix generates are themselves base wires). Constant operands fold to a linear wire."""
        if x[0] == 0:
            return X(y, z) if x[1] else z
        if y[0] == 0:
            return X(x, z) if y[1] else z
        i = len(self.kind)
        self.kind.append('and'); self.ins.append((x, y, z)); self.names.append(None)
        self.depth.append(1 + max(self._dep(x[0]), self._dep(y[0]), self._dep(z[0])))
        return (1 << i, 0)

    # ------------------------------------------------------------------ evaluation
    def evaluate(self, assign):
        """assign: dict input-id -> bit. Returns list of all base wire values."""
        val = [0] * len(self.kind)

        def lin(l):
            mask, c = l
            acc = c
            while mask:
                low = mask & -mask
                acc ^= val[low.bit_length() - 1]
                mask ^= low
            return acc
        for i, k in enumerate(self.kind):
            if k == 'in':
                val[i] = assign[i]
            else:
                x, y, z = self.ins[i]
                val[i] = (lin(x) & lin(y)) ^ lin(z)
        return val, lin


def X(a, b):
    return (a[0] ^ b[0], a[1] ^ b[1])


def xw(p, q):
    return [X(a, b) for a, b in zip(p, q)]


def rw(p, n):  # rotate right by n: out bit i = in bit (i + n) mod 32
    return [p[(i + n) % 32] for i in range(32)]


ZERO = (0, 0)


def add_ripple(C, x, y):
    s, c = [], ZERO
    for i in range(32):
        s.append(X(X(x[i], y[i]), c))
        if i < 31:
            c = C.AND(X(x[i], c), X(y[i], c), c)
    return s


def prefix_ops(kind, n=31):
    """Combine operations (level by level) of a prefix network on positions 0..n-1: list of levels of (i, j)."""
    levels = []
    if kind == 'ks':
        d = 1
        while d < n:
            levels.append([(i, i - d) for i in range(d, n)]); d *= 2
    elif kind == 'sk':
        lvl = 0
        while (1 << lvl) < n:
            levels.append([(i, ((i >> lvl) << lvl) - 1) for i in range(n) if (i >> lvl) & 1]); lvl += 1
    elif kind == 'bk':
        d = 1
        while d < n:
            ops = [(i, i - d) for i in range(2 * d - 1, n, 2 * d)]
            if ops:
                levels.append(ops)
            d *= 2
        d //= 2
        while d >= 1:
            ops = [(i, i - d) for i in range(3 * d - 1, n, 2 * d)]
            if ops:
                levels.append(ops)
            d //= 2
    elif kind == 'hc':  # Kogge-Stone on odd positions, then one fix-up level for even positions
        levels.append([(i, i - 1) for i in range(1, n, 2)])
        d = 2
        while d < n:
            levels.append([(i, i - d) for i in range(1, n, 2) if i - d >= 0]); d *= 2
        levels.append([(i, i - 1) for i in range(2, n, 2)])
    else:
        raise ValueError(kind)
    return levels


def add_prefix(C, x, y, kind):
    n = 31
    G = [C.AND(x[i], y[i]) for i in range(n)]
    P = [X(x[i], y[i]) for i in range(n)]
    for ops in prefix_ops(kind, n):
        G2, P2 = list(G), list(P)
        for i, j in ops:
            G2[i] = C.AND(P[i], G[j], G[i])
            P2[i] = C.AND(P[i], P[j])   # dead ones removed later by reachability
        G, P = G2, P2
    carries = [ZERO] + G  # c_0 = 0, c_{i+1} = G[0..i]
    return [X(X(x[i], y[i]), carries[i]) for i in range(32)]


def make_adder(kind):
    if kind == 'ripple':
        return add_ripple
    return lambda C, x, y: add_prefix(C, x, y, kind)


def add3(C, a, b, m, adder, mode):
    if mode == 'seq':
        return adder(C, adder(C, a, b), m)
    # carry-save: W_i = maj(a_i, b_i, m_i) for i < 31, then (a+b+m) + (W << 1)
    W = [C.AND(X(a[i], m[i]), X(b[i], m[i]), m[i]) for i in range(31)]
    s = [X(X(a[i], b[i]), m[i]) for i in range(32)]
    return adder(C, s, [ZERO] + W)


def g_sym(C, v, a, b, c, d, mx, my, adder, mode):
    v[a] = add3(C, v[a], v[b], mx, adder, mode)
    v[d] = rw(xw(v[d], v[a]), 16)
    v[c] = adder(C, v[c], v[d])
    v[b] = rw(xw(v[b], v[c]), 12)
    v[a] = add3(C, v[a], v[b], my, adder, mode)
    v[d] = rw(xw(v[d], v[a]), 8)
    v[c] = adder(C, v[c], v[d])
    v[b] = rw(xw(v[b], v[c]), 7)


def build_block(block, adder_kind, mode):
    """block in {'g', 'half', 'round'}; returns (Circ, input word map, output words).
    'g': one G on 4 state words + 2 message words (the copy index carries round, half and column).
    'half': the four parallel G of one half-round on the 16-word state + 8 message words.
    'round': one full round (column step then diagonal step) on the 16-word state + 16 message words."""
    C = Circ()
    adder = make_adder(adder_kind)
    if block == 'g':
        v = [C.word_input(('v', i)) for i in range(4)]
        m = [C.word_input(('m', i)) for i in range(2)]
        g_sym(C, v, 0, 1, 2, 3, m[0], m[1], adder, mode)
        return C, v, m
    v = [C.word_input(('v', i)) for i in range(16)]
    if block == 'half':
        m = [C.word_input(('m', i)) for i in range(8)]
        for i, (a, b, c, d) in enumerate(COLS):
            g_sym(C, v, a, b, c, d, m[2 * i], m[2 * i + 1], adder, mode)
        return C, v, m
    m = [C.word_input(('m', i)) for i in range(16)]
    for i, (a, b, c, d) in enumerate(COLS):
        g_sym(C, v, a, b, c, d, m[2 * i], m[2 * i + 1], adder, mode)
    for i, (a, b, c, d) in enumerate(DIAG):
        g_sym(C, v, a, b, c, d, m[8 + 2 * i], m[9 + 2 * i], adder, mode)
    return C, v, m


def reachable_ands(C, outs):
    """Base ids reachable from the output words (dead prefix P products removed)."""
    need = 0
    for w in outs:
        for l in w:
            need |= l[0]
    seen = set()
    stack = []
    mask = need
    while mask:
        low = mask & -mask; stack.append(low.bit_length() - 1); mask ^= low
    while stack:
        i = stack.pop()
        if i in seen:
            continue
        seen.add(i)
        if C.kind[i] == 'and':
            for l in C.ins[i]:
                mm = l[0]
                while mm:
                    low = mm & -mm; j = low.bit_length() - 1; mm ^= low
                    if j not in seen:
                        stack.append(j)
    return seen


def check_block(block, adder_kind, mode, trials=20, seed=1):
    C, outs, _ = build_block(block, adder_kind, mode)
    rng = random.Random(seed)
    inputs = [i for i, k in enumerate(C.kind) if k == 'in']
    for _ in range(trials):
        assign = {i: rng.getrandbits(1) for i in inputs}
        val, lin = C.evaluate(assign)
        # reconstruct input words
        nv = 4 if block == 'g' else 16
        nm = 2 if block == 'g' else (8 if block == 'half' else 16)
        vin = [0] * nv; minw = [0] * nm
        for i in inputs:
            kind, idx, bit = C.names[i][0][0], C.names[i][0][1], C.names[i][1]
            if kind == 'v':
                vin[idx] |= assign[i] << bit
            else:
                minw[idx] |= assign[i] << bit
        ref = list(vin)
        if block == 'g':
            g_ref(ref, 0, 1, 2, 3, minw[0], minw[1])
        elif block == 'half':
            round_ref(ref, minw + [0] * 8, half=0)
        else:
            round_ref(ref, minw)
        got = [sum(lin(outs[w][k]) << k for k in range(32)) for w in range(nv)]
        if got != ref:
            return False
    return True


def check_compression(adder_kind, mode, trials=3, seed=7):
    """Full 7-round compression from 7 symbolic rounds (fresh round blocks chained by value) against compress_ref."""
    rng = random.Random(seed)
    C, outs, m_in = build_block('round', adder_kind, mode)
    inputs = [i for i, k in enumerate(C.kind) if k == 'in']
    vid = {}
    for i in inputs:
        (kind, idx), bit = C.names[i]
        vid[(kind, idx, bit)] = i

    def run_round(v, m):
        assign = {}
        for w in range(16):
            for k in range(32):
                assign[vid[('v', w, k)]] = (v[w] >> k) & 1
                assign[vid[('m', w, k)]] = (m[w] >> k) & 1
        val, lin = C.evaluate(assign)
        return [sum(lin(outs[w][k]) << k for k in range(32)) for w in range(16)]
    for t in range(trials):
        cv = [rng.getrandbits(32) for _ in range(8)]
        blk = [rng.getrandbits(32) for _ in range(16)]
        if t == 0:
            cv, blk, ctr, bl, fl = IV, [0] * 16, 0, 0, 11
        else:
            ctr, bl, fl = rng.getrandbits(64), 64, rng.getrandbits(4)
        v = list(cv) + IV[:4] + [ctr & MASK32, ctr >> 32, bl, fl]
        m = list(blk)
        for r in range(7):
            v = run_round(v, m)
            if r < 6:
                m = [m[PERM[i]] for i in range(16)]
        out = [v[i] ^ v[i + 8] for i in range(8)] + [v[i + 8] ^ cv[i] for i in range(8)]
        if out != compress_ref(cv, blk, ctr, bl, fl):
            return False
    return True


if __name__ == '__main__':
    assert blake3_empty() == 'af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262', blake3_empty()
    print('reference BLAKE3("") OK')
    for ak in ['ripple', 'ks', 'bk', 'sk', 'hc']:
        for mode in ['seq', 'csa']:
            ok = all(check_block(b, ak, mode, trials=8) for b in ['g', 'half'])
            print(ak, mode, 'blocks', ok)
    print('compression ripple/seq', check_compression('ripple', 'seq'))
    print('compression ks/csa', check_compression('ks', 'csa', trials=2))
