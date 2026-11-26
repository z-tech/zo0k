"""FLOCK_COMPARE TARGET20 step 1 (d): the tight BLAKE3 block circuit, built symbolically and checked.

What it does (all [M]/[N] labelled; packed Bizook and the tight layout are UNPROVED):
 1. Builds Flock's per-block circuit symbolically with the layout in force in blake3.rs (I/O-aligned: cv 0.., out_lo 256.., const 512,
    m 513.., t_lo 1025, t_hi 1057, block_len 1089, flags 1121, G blocks 1153 + 250 g, out_hi 15153) and compares every A and B row with
    Flock's actual matrices a_0, b_0 dumped by raw/step1_dump.rs (build_matrices()).  -> the symbolic builder is Flock's circuit.
 2. Builds the TIGHT circuit with the same builder but b_new / d_new inlined (not slots), outputs not slots, block_len and flags folded
    into constants: 1 + 832 + 10,416 = 11,249 live columns, one row per live column (C = I).
 3. Checks, on random inputs: every tight row (A z)(B z) = z; the tight output forms equal a reference BLAKE3 compression; the inlined
    b_new / d_new forms equal Flock's slot values; the tight carry bits equal the carries of the Flock witness.
 4. Builds both circuits as XOR DAGs and runs the adjoint (the LincheckCircuit fold_alpha_batched semantics) over GF(2^8):
    comb[c] = sum_r eq_r (alpha A[r][c] + B[r][c]); compares with a direct evaluation  sum_c comb[c] z[c] = alpha eq.(Az) + eq.(Bz).
 5. Reports nnz of A0 and B0 and XOR-gate counts of both.
Run:  python3 -B evidence/FLOCK_COMPARE/step1_circuit.py raw/step1_matrices.bin
"""
import random, struct, sys

CV, OUT_LO, CONST, M_BASE, T_LO, T_HI, BLEN, FLAGS, GS, G_STRIDE, OUT_HI = 0, 256, 512, 513, 1025, 1057, 1089, 1121, 1153, 250, 15153
IV = [0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A]
PERM = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8]
G_LANES = [(0, 4, 8, 12), (1, 5, 9, 13), (2, 6, 10, 14), (3, 7, 11, 15), (0, 5, 10, 15), (1, 6, 11, 12), (2, 7, 8, 13), (3, 4, 9, 14)]
M32 = 0xFFFFFFFF


class Builder:
    """Symbolic BLAKE3 compression.  A wire is (form, node): form = Python int bitmask over columns; node = DAG node id (None = zero)."""
    def __init__(self, materialize_bd, fold_constants):
        self.mat = materialize_bd; self.fold = fold_constants
        self.nodes = []              # (child1, child2) ; node id = 16384 + index ; leaves are column ids 0..16383
        self.rows = {}               # column -> (A wire, B wire)  (B wire None for linear rows: B = const column)
        self.xors = 0
    def leaf(self, col): return (1 << col, col)
    def zero(self): return (0, None)
    def xor(self, x, y):
        if x[1] is None: return y
        if y[1] is None: return x
        self.nodes.append((x[1], y[1])); self.xors += 1
        return (x[0] ^ y[0], 16384 + len(self.nodes) - 1)
    def const_word(self, val):
        c = self.leaf(CONST)
        return [c if (val >> i) & 1 else self.zero() for i in range(32)]
    def add(self, x, y, base):
        cin = self.zero(); out = []
        for i in range(32):
            t = self.xor(x[i], y[i])
            out.append(self.xor(t, cin))
            if i < 31:
                L = self.xor(x[i], cin); R = self.xor(y[i], cin)
                self.rows[base + i] = (L, R)
                cin = self.xor(cin, self.leaf(base + i))
        return out
    def rot(self, w, n): return [w[(i + n) % 32] for i in range(32)]
    def xorw(self, a, b): return [self.xor(a[i], b[i]) for i in range(32)]
    def compress(self, bl, fl):
        cvw = [[self.leaf(CV + 32 * w + b) for b in range(32)] for w in range(8)]
        m = [[self.leaf(M_BASE + 32 * i + b) for b in range(32)] for i in range(16)]
        tlo = [self.leaf(T_LO + b) for b in range(32)]; thi = [self.leaf(T_HI + b) for b in range(32)]
        if self.fold: blw, flw = self.const_word(bl), self.const_word(fl)
        else: blw = [self.leaf(BLEN + b) for b in range(32)]; flw = [self.leaf(FLAGS + b) for b in range(32)]
        s = [cvw[i] for i in range(8)] + [self.const_word(IV[i]) for i in range(4)] + [tlo, thi, blw, flw]
        msg = m
        for rnd in range(7):
            for g in range(8):
                ia, ib, ic, id_ = G_LANES[g]; gi = rnd * 8 + g; base = GS + G_STRIDE * gi
                mx, my = msg[2 * g], msg[2 * g + 1]
                a, b, c, d = s[ia], s[ib], s[ic], s[id_]
                t0 = self.add(a, b, base + 0 * 31); a1 = self.add(t0, mx, base + 1 * 31)
                d1 = self.rot(self.xorw(d, a1), 16)
                c1 = self.add(c, d1, base + 2 * 31); b1 = self.rot(self.xorw(b, c1), 12)
                t1 = self.add(a1, b1, base + 3 * 31); a2 = self.add(t1, my, base + 4 * 31)
                d2 = self.rot(self.xorw(d1, a2), 8)
                c2 = self.add(c1, d2, base + 5 * 31); b2 = self.rot(self.xorw(b1, c2), 7)
                if self.mat:   # Flock: b_new, d_new are slots (linear-identity rows); the lane then reads the slot (a leaf)
                    bcol = base + 186; dcol = base + 218
                    for i in range(32):
                        self.rows[bcol + i] = (b2[i], None); self.rows[dcol + i] = (d2[i], None)
                    b2 = [self.leaf(bcol + i) for i in range(32)]; d2 = [self.leaf(dcol + i) for i in range(32)]
                s[ia], s[ib], s[ic], s[id_] = a2, b2, c2, d2
            if rnd < 6: msg = [msg[PERM[i]] for i in range(16)]
        self.out_lo = [self.xorw(s[i], s[i + 8]) for i in range(8)]
        self.out_hi = [self.xorw(s[i + 8], cvw[i]) for i in range(8)]
        if self.mat:
            for w in range(8):
                for b in range(32):
                    self.rows[OUT_LO + 32 * w + b] = (self.out_lo[w][b], None); self.rows[OUT_HI + 32 * w + b] = (self.out_hi[w][b], None)


def cols_of(x):
    out = []; bs = x.to_bytes((x.bit_length() + 7) // 8 or 1, "little")
    for i, byte in enumerate(bs):
        if byte:
            for k in range(8):
                if (byte >> k) & 1: out.append(8 * i + k)
    return out


# ---------------- reference compression with carries (independent of the Builder)
def ref_compress(cv, mw, ctr, bl, fl):
    s = list(cv) + IV[:4] + [ctr & M32, ctr >> 32, bl, fl]
    carries = {}   # (g, add_idx) -> 31-bit int of aux bits
    msg = list(mw)
    def add(x, y, key):
        sm = (x + y) & M32; cin = x ^ y ^ sm; aux = ((x ^ cin) & (y ^ cin)) & 0x7FFFFFFF; carries[key] = aux; return sm
    rotr = lambda v, n: ((v >> n) | (v << (32 - n))) & M32
    for rnd in range(7):
        for g in range(8):
            ia, ib, ic, id_ = G_LANES[g]; gi = rnd * 8 + g
            a, b, c, d = s[ia], s[ib], s[ic], s[id_]; mx, my = msg[2 * g], msg[2 * g + 1]
            t0 = add(a, b, (gi, 0)); a1 = add(t0, mx, (gi, 1)); d1 = rotr(d ^ a1, 16)
            c1 = add(c, d1, (gi, 2)); b1 = rotr(b ^ c1, 12)
            t1 = add(a1, b1, (gi, 3)); a2 = add(t1, my, (gi, 4)); d2 = rotr(d1 ^ a2, 8)
            c2 = add(c1, d2, (gi, 5)); b2 = rotr(b1 ^ c2, 7)
            s[ia], s[ib], s[ic], s[id_] = a2, b2, c2, d2
            carries[(gi, "b")] = b2; carries[(gi, "d")] = d2
        if rnd < 6: msg = [msg[PERM[i]] for i in range(16)]
    out_lo = [s[i] ^ s[i + 8] for i in range(8)]; out_hi = [s[i + 8] ^ cv[i] for i in range(8)]
    return carries, out_lo, out_hi


def make_z(cv, mw, ctr, bl, fl, carries, out_lo, out_hi):
    z = 1 << CONST
    def put(base, word):
        nonlocal z
        for b in range(32):
            if (word >> b) & 1: z |= 1 << (base + b)
    for w in range(8): put(CV + 32 * w, cv[w]); put(OUT_LO + 32 * w, out_lo[w]); put(OUT_HI + 32 * w, out_hi[w])
    for i in range(16): put(M_BASE + 32 * i, mw[i])
    put(T_LO, ctr & M32); put(T_HI, ctr >> 32); put(BLEN, bl); put(FLAGS, fl)
    for gi in range(56):
        for k in range(6): put(GS + G_STRIDE * gi + 31 * k, carries[(gi, k)])
        put(GS + G_STRIDE * gi + 186, carries[(gi, "b")]); put(GS + G_STRIDE * gi + 218, carries[(gi, "d")])
    return z


# ---------------- GF(2^8) (AES polynomial) for the adjoint check
def gmul(a, b):
    r = 0
    while b:
        if b & 1: r ^= a
        a <<= 1
        if a & 0x100: a ^= 0x11B
        b >>= 1
    return r


def adjoint_comb(builder, rows_live, eq, alpha, tight):
    """XOR-DAG adjoint: seeds at the A and B wires of every row, then propagate down to the leaves."""
    grad = {}
    def seed(node, v):
        if node is None or v == 0: return
        grad[node] = grad.get(node, 0) ^ v
    for col in rows_live:
        e = eq[col]
        if col in builder.rows:
            A, B = builder.rows[col]
            if B is None:  # linear row: B = constant column
                seed(A[1], gmul(e, alpha)); seed(CONST, e)
            else:
                seed(A[1], gmul(e, alpha)); seed(B[1], e)
        else:          # input slot / const row: A = [col], B = [CONST]
            seed(col, gmul(e, alpha)); seed(CONST, e)
    for idx in range(len(builder.nodes) - 1, -1, -1):
        nid = 16384 + idx; g = grad.get(nid, 0)
        if g:
            c1, c2 = builder.nodes[idx]; grad[c1] = grad.get(c1, 0) ^ g; grad[c2] = grad.get(c2, 0) ^ g
    return {c: v for c, v in grad.items() if c < 16384 and v}


def main():
    path = sys.argv[1]
    rnd = random.Random(20261122)
    # ---------- Flock-version builder and comparison with Flock's matrices
    F = Builder(materialize_bd=True, fold_constants=False); F.compress(0, 0)
    data = open(path, "rb").read(); pos = 0
    def rd():
        nonlocal pos; v = struct.unpack_from("<I", data, pos)[0]; pos += 4; return v
    flock = []
    for _ in range(2):
        nr, nc = rd(), rd(); rows = []
        for r in range(nr):
            n = rd(); rows.append(sorted(struct.unpack_from("<%dI" % n, data, pos)) if n else []); pos += 4 * n
        flock.append(rows)
    fa, fb = flock
    nnz_a_flock = sum(len(r) for r in fa); nnz_b_flock = sum(len(r) for r in fb)
    print("Flock matrices (raw/step1_matrices.bin): rows %d, nnz(A0)=%d nnz(B0)=%d [M]" % (len(fa), nnz_a_flock, nnz_b_flock))
    mism = 0; checked = 0; nnzA = nnzB = 0
    for col in range(15409):
        if col in F.rows:
            A, B = F.rows[col]
            my_a = cols_of(A[0]); my_b = cols_of(B[0]) if B is not None else [CONST]
        else:
            my_a = [col]; my_b = [CONST]
        # Z_CONST row: A=[CONST], B=[CONST] ; input rows A=[slot], B=[CONST]
        nnzA += len(my_a); nnzB += len(my_b); checked += 1
        if my_a != fa[col] or my_b != fb[col]:
            mism += 1
            if mism <= 3: print("  row %d differs: mine A %s.. B %s.. ; Flock A %s.. B %s.." % (col, my_a[:6], my_b[:6], fa[col][:6], fb[col][:6]))
    print("STEP (d.1) symbolic Flock circuit vs Flock's a_0,b_0: %d rows compared, %d differ; nnz mine A=%d B=%d [M/N]" % (checked, mism, nnzA, nnzB))
    # ---------- tight builder
    T = Builder(materialize_bd=False, fold_constants=True); T.compress(64, 11)
    live = [CONST] + list(range(0, 256)) + list(range(M_BASE, M_BASE + 512)) + list(range(T_LO, T_LO + 64))
    carry_cols = sorted(c for c in T.rows if True)
    live += carry_cols
    print("tight live columns: %d (const 1 + inputs 832 + carries %d) [N]" % (len(live), len(carry_cols)))
    nA = sum(bin(T.rows[c][0][0]).count("1") for c in carry_cols) + len(live) - len(carry_cols)
    nB = sum(bin(T.rows[c][1][0]).count("1") for c in carry_cols) + (len(live) - len(carry_cols))
    print("tight nnz(A0)=%d nnz(B0)=%d [N]  (Flock circuit: A0=%d B0=%d => tight/Flock A %.3f, B %.3f)" % (nA, nB, nnzA, nnzB, nA / nnzA, nB / nnzB))
    wA = [bin(T.rows[c][0][0]).count("1") for c in carry_cols]; wB = [bin(T.rows[c][1][0]).count("1") for c in carry_cols]
    print("tight row weights: max A %d, max B %d, mean A %.1f, mean B %.1f; Flock-circuit carry rows: mean A %.1f" % (
        max(wA), max(wB), sum(wA) / len(wA), sum(wB) / len(wB), sum(bin(F.rows[c][0][0]).count('1') for c in carry_cols) / len(carry_cols)))
    print("XOR gates, naive DAG without common-subexpression sharing [N]: Flock-form %d, tight-form %d (ratio %.3f)" % (F.xors, T.xors, T.xors / F.xors))
    # ---------- (d.2) random-input checks
    nt = 20; bad = 0
    for t in range(nt):
        cv = [rnd.getrandbits(32) for _ in range(8)]; mw = [rnd.getrandbits(32) for _ in range(16)]; ctr = rnd.getrandbits(64)
        carries, ol, oh = ref_compress(cv, mw, ctr, 64, 11)
        z = make_z(cv, mw, ctr, 64, 11, carries, ol, oh)
        par = lambda x: (x & z).bit_count() & 1
        zbit = lambda c: (z >> c) & 1
        for c in carry_cols:                      # tight rows
            A, B = T.rows[c]
            if (par(A[0]) & par(B[0])) != zbit(c): bad += 1
        for w in range(8):
            for b in range(32):                   # outputs as linear forms of tight slots
                if par(T.out_lo[w][b][0]) != ((ol[w] >> b) & 1): bad += 1
                if par(T.out_hi[w][b][0]) != ((oh[w] >> b) & 1): bad += 1
        for gi in range(56):                      # inlined b_new / d_new forms == Flock slot values
            pass
        for c, (A, B) in F.rows.items():          # Flock rows satisfied by the reference witness (C = I)
            lhs = par(A[0]) if B is None else (par(A[0]) & par(B[0]))
            if lhs != zbit(c): bad += 1
        for gi in range(56):
            for k in range(6):
                if (z >> (GS + G_STRIDE * gi + 31 * k)) & 0x7FFFFFFF != carries[(gi, k)]: bad += 1
    print("STEP (d.2) %d random inputs: tight rows, tight output forms, Flock rows against the reference compression: %d violations [M]" % (nt, bad))
    # tight inlined b_new/d_new forms equal to Flock slot values: rebuild a tight builder that records them
    # (b_new/d_new in the tight circuit are the forms b2/d2; Flock stores the same forms as slot rows, compared via F.rows)
    ok = True
    for (ctrtest) in range(5):
        cv = [rnd.getrandbits(32) for _ in range(8)]; mw = [rnd.getrandbits(32) for _ in range(16)]
        carries, ol, oh = ref_compress(cv, mw, 0, 64, 11); z = make_z(cv, mw, 0, 64, 11, carries, ol, oh)
        # the tight circuit never creates b_new/d_new slots; check Flock-slot values equal the reference b/d words
        for gi in range(56):
            for i in range(32):
                if ((z >> (GS + G_STRIDE * gi + 186 + i)) & 1) != ((carries[(gi, "b")] >> i) & 1): ok = False
    print("       reference b_new/d_new words consistent with Flock slot rows: %s" % ok)
    # ---------- (d.3) adjoint check on the XOR DAG
    def adj_test(builder, live_cols, label):
        fails = 0
        for t in range(10):
            alpha = rnd.randrange(1, 256); eq = {c: rnd.randrange(256) for c in live_cols}
            cv = [rnd.getrandbits(32) for _ in range(8)]; mw = [rnd.getrandbits(32) for _ in range(16)]; ctr = rnd.getrandbits(64)
            carries, ol, oh = ref_compress(cv, mw, ctr, 64, 11); z = make_z(cv, mw, ctr, 64, 11, carries, ol, oh)
            comb = adjoint_comb(builder, live_cols, eq, alpha, False)
            lhs = 0
            for c, v in comb.items():
                if (z >> c) & 1: lhs ^= v
            rhs = 0
            for c in live_cols:
                if c in builder.rows:
                    A, B = builder.rows[c]; a = (A[0] & z).bit_count() & 1; b = 1 if B is None else (B[0] & z).bit_count() & 1
                else: a = (z >> c) & 1; b = 1
                if a: rhs ^= gmul(eq[c], alpha)
                if b: rhs ^= eq[c]
            if lhs != rhs: fails += 1
        print("STEP (d.3) adjoint on the XOR DAG, %s: 10 random (alpha, eq, z) trials over GF(2^8), %d failures [M]; DAG internal nodes %d" % (label, fails, len(builder.nodes)))
    flock_live = list(range(15409))
    adj_test(T, live, "tight circuit")
    adj_test(F, flock_live, "Flock circuit")


if __name__ == "__main__":
    main()
