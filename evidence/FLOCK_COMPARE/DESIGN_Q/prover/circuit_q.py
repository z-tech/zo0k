"""Design Q "4-in-3" tight BLAKE3 circuit: explicit R1CS of one block triple, and its checker.

UNPROVED PROTOTYPE. Nothing here is covered by a proof (packed Bizook, the tight circuit, the triple layout).

A triple = three Flock-shaped blocks of K = 2^14 slots (block j of the triple is block i of sub-instance j).  It holds four tight
BLAKE3 compressions.  C = I: every slot r is a row  (A z)_r * (B z)_r = z_r  over GF(2).  Slot map and rows: CIRCUIT_Q.md.

What this script does (pure Python, no dependencies):
  1. builds one tight compression symbolically (rows as XORs of LOCAL columns), and the four LOCAL -> GLOBAL slot maps;
  2. asserts the slot counts and the constant-b windows (every slot of [0,1153) and [15104,15409) of every block has B = {C0});
  3. on random inputs: builds the witness from an independent bit-serial reference compression and the documented slot map,
     checks every one of the 3*2^14 rows a*b = z, checks the 4 x 512 output forms against the reference compression,
     checks a sample of rows again with explicitly built GLOBAL masks, and checks that flipped witness bits are caught;
  4. known-answer test of the reference compression (BLAKE3 of the empty input);
  5. optional: writes the explicit matrices (--matrices FILE) and test vectors (--vectors FILE N) for the Rust programs.
Run:  python3 -B circuit_q.py [--trials 40] [--matrices q4_matrices.bin] [--vectors q4_vectors.bin 16]
"""
import random, struct, sys

K = 16384
NBLK = 3
# ---- block slot map (same numbers as Flock's blake3.rs layout where they coincide)
CV, FREE_LO, CONST, M_BASE, T_LO, T_HI, BLEN, FLAGS, GS = 0, 256, 512, 513, 1025, 1057, 1089, 1121, 1153
G_BITS = 186                      # 6 adds x 31 carry bits; no linear-identity slots in the tight circuit
OWN_END = GS + 56 * G_BITS        # 11569: end of the block's own compression's carries
CHUNK = OWN_END                   # compression 3's carries of this block start here
CHUNK_G = [(0, 19), (19, 38), (38, 56)]   # G functions of compression 3 held by block 0, 1, 2
FREE_HI = 15153
USEFUL = 15409
C0 = 0 * K + CONST                # the one constant slot of the triple
B_ONE_TAIL = 15104                # Flock's kernels expect b = 1 on [15104, 15409) (mixed row K4..K7 and the single-K0 tail)

IV = [0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A]
PERM = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8]
G_LANES = [(0, 4, 8, 12), (1, 5, 9, 13), (2, 6, 10, 14), (3, 7, 11, 15), (0, 5, 10, 15), (1, 6, 11, 12), (2, 7, 8, 13), (3, 4, 9, 14)]
M32 = 0xFFFFFFFF

# ---- local columns of one compression
L_CONST = 0
L_IN = 1                          # 896 input bits: cv 256, m 512, t_lo 32, t_hi 32, block_len 32, flags 32
N_IN = 896
L_CARRY = L_IN + N_IN             # 897
N_CARRY = 56 * G_BITS             # 10416
NLOC = L_CARRY + N_CARRY          # 11313


def l_cv(w, b): return L_IN + 32 * w + b
def l_m(i, b): return L_IN + 256 + 32 * i + b
def l_misc(j, b): return L_IN + 768 + 32 * j + b          # j = 0 t_lo, 1 t_hi, 2 block_len, 3 flags
def l_carry(g, k, b): return L_CARRY + G_BITS * g + 31 * k + b


# ---------------- symbolic tight compression: a wire is an int bitmask over the local columns
class Tight:
    def __init__(self):
        self.rows = {}            # local carry column -> (A mask, B mask)
        one = 1 << L_CONST
        cword = lambda v: [one if (v >> i) & 1 else 0 for i in range(32)]
        cvw = [[1 << l_cv(w, b) for b in range(32)] for w in range(8)]
        msg = [[1 << l_m(i, b) for b in range(32)] for i in range(16)]
        misc = [[1 << l_misc(j, b) for b in range(32)] for j in range(4)]
        s = cvw[:] + [cword(IV[i]) for i in range(4)] + misc
        rot = lambda w, n: [w[(i + n) % 32] for i in range(32)]
        xw = lambda a, b: [a[i] ^ b[i] for i in range(32)]
        for rnd in range(7):
            for g in range(8):
                ia, ib, ic, idd = G_LANES[g]; gi = 8 * rnd + g
                mx, my = msg[2 * g], msg[2 * g + 1]
                a, b, c, d = s[ia], s[ib], s[ic], s[idd]
                t0 = self.add(a, b, gi, 0); a1 = self.add(t0, mx, gi, 1)
                d1 = rot(xw(d, a1), 16)
                c1 = self.add(c, d1, gi, 2); b1 = rot(xw(b, c1), 12)
                t1 = self.add(a1, b1, gi, 3); a2 = self.add(t1, my, gi, 4)
                d2 = rot(xw(d1, a2), 8)
                c2 = self.add(c1, d2, gi, 5); b2 = rot(xw(b1, c2), 7)
                s[ia], s[ib], s[ic], s[idd] = a2, b2, c2, d2
            if rnd < 6: msg = [msg[PERM[i]] for i in range(16)]
        self.out_lo = [xw(s[i], s[i + 8]) for i in range(8)]
        self.out_hi = [xw(s[i + 8], cvw[i]) for i in range(8)]

    def add(self, x, y, g, k):
        """sum = x + y mod 2^32.  cin_0 = 0, cin_{i+1} = cin_i + aux_i, row of aux_i: (x_i + cin_i)(y_i + cin_i) = aux_i, i < 31."""
        cin = 0; out = []
        for i in range(32):
            out.append(x[i] ^ y[i] ^ cin)
            if i < 31:
                col = l_carry(g, k, i)
                self.rows[col] = (x[i] ^ cin, y[i] ^ cin)
                cin ^= 1 << col
        return out


# ---------------- local -> global slot maps of the four compressions
def colmap(c):
    m = [None] * NLOC
    m[L_CONST] = C0
    if c < 3:
        base = c * K
        for w in range(8):
            for b in range(32): m[l_cv(w, b)] = base + CV + 32 * w + b
        for i in range(16):
            for b in range(32): m[l_m(i, b)] = base + M_BASE + 32 * i + b
        for j, s in enumerate((T_LO, T_HI, BLEN, FLAGS)):
            for b in range(32): m[l_misc(j, b)] = base + s + b
        for g in range(56):
            for k in range(6):
                for b in range(31): m[l_carry(g, k, b)] = base + GS + G_BITS * g + 31 * k + b
    else:
        for w in range(8):
            for b in range(32): m[l_cv(w, b)] = 0 * K + FREE_LO + 32 * w + b
        for i in range(8):
            for b in range(32): m[l_m(i, b)] = 0 * K + FREE_HI + 32 * i + b
        for i in range(8, 16):
            for b in range(32): m[l_m(i, b)] = 1 * K + FREE_LO + 32 * (i - 8) + b
        for j in range(4):
            for b in range(32): m[l_misc(j, b)] = 1 * K + FREE_HI + 32 * j + b
        for blk, (g0, g1) in enumerate(CHUNK_G):
            for g in range(g0, g1):
                for k in range(6):
                    for b in range(31): m[l_carry(g, k, b)] = blk * K + CHUNK + G_BITS * (g - g0) + 31 * k + b
    assert all(x is not None for x in m)
    return m


# ---------------- independent reference: bit-serial ripple adder, true carries
def ref_add(x, y):
    c = 0; s = 0; aux = 0
    for i in range(32):
        xi, yi = (x >> i) & 1, (y >> i) & 1
        s |= (xi ^ yi ^ c) << i
        cn = (xi & yi) | (xi & c) | (yi & c)
        if i < 31: aux |= (cn ^ c) << i          # aux_i = carry-out XOR carry-in
        c = cn
    return s, aux


def ref_compress(cv, mw, ctr, bl, fl):
    s = list(cv) + IV[:4] + [ctr & M32, ctr >> 32, bl, fl]
    aux = {}
    msg = list(mw)
    rotr = lambda v, n: ((v >> n) | (v << (32 - n))) & M32
    def add(x, y, key):
        sm, a = ref_add(x, y); aux[key] = a; assert sm == (x + y) & M32; return sm
    for rnd in range(7):
        for g in range(8):
            ia, ib, ic, idd = G_LANES[g]; gi = 8 * rnd + g
            a, b, c, d = s[ia], s[ib], s[ic], s[idd]; mx, my = msg[2 * g], msg[2 * g + 1]
            a = add(add(a, b, (gi, 0)), mx, (gi, 1)); d = rotr(d ^ a, 16)
            c = add(c, d, (gi, 2)); b = rotr(b ^ c, 12)
            a = add(add(a, b, (gi, 3)), my, (gi, 4)); d = rotr(d ^ a, 8)
            c = add(c, d, (gi, 5)); b = rotr(b ^ c, 7)
            s[ia], s[ib], s[ic], s[idd] = a, b, c, d
        if rnd < 6: msg = [msg[PERM[i]] for i in range(16)]
    return aux, [s[i] ^ s[i + 8] for i in range(8)], [s[i + 8] ^ cv[i] for i in range(8)]


def known_answer():
    # BLAKE3("") = one compression of the zero block: cv = IV, counter 0, block_len 0, flags CHUNK_START|CHUNK_END|ROOT = 11
    iv8 = IV + [0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19]
    _, lo, _ = ref_compress(iv8, [0] * 16, 0, 0, 11)
    got = b"".join(struct.pack("<I", w) for w in lo).hex()
    assert got == "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262", got


# ---------------- witness of a triple, written from the slot map of CIRCUIT_Q.md (not from colmap)
def put(z, base, word, nbits=32):
    for b in range(nbits):
        if (word >> b) & 1: z[base + b] = 1


def make_witness(comps):
    """comps: four tuples (cv[8], m[16], counter, block_len, flags).  Returns (z list of 3K bits, outputs [(lo, hi)] * 4)."""
    z = [0] * (NBLK * K); outs = []
    z[C0] = 1
    for c, (cv, mw, ctr, bl, fl) in enumerate(comps):
        aux, lo, hi = ref_compress(cv, mw, ctr, bl, fl); outs.append((lo, hi))
        misc = [ctr & M32, ctr >> 32, bl, fl]
        if c < 3:
            base = c * K
            for w in range(8): put(z, base + CV + 32 * w, cv[w])
            for i in range(16): put(z, base + M_BASE + 32 * i, mw[i])
            for j, s in enumerate((T_LO, T_HI, BLEN, FLAGS)): put(z, base + s, misc[j])
            for g in range(56):
                for k in range(6): put(z, base + GS + G_BITS * g + 31 * k, aux[(g, k)], 31)
        else:
            for w in range(8): put(z, 0 * K + FREE_LO + 32 * w, cv[w])
            for i in range(8): put(z, 0 * K + FREE_HI + 32 * i, mw[i])
            for i in range(8, 16): put(z, 1 * K + FREE_LO + 32 * (i - 8), mw[i])
            for j in range(4): put(z, 1 * K + FREE_HI + 32 * j, misc[j])
            for g in range(56):
                blk = 0 if g < 19 else 1 if g < 38 else 2
                gl = g - (0, 19, 38)[blk]
                for k in range(6): put(z, blk * K + CHUNK + G_BITS * gl + 31 * k, aux[(g, k)], 31)
    return z, outs


def bits_to_int(bits):
    return int("".join("1" if x else "0" for x in reversed(bits)), 2)


class Triple:
    """The explicit R1CS of a triple.  Row classes: 'pad' (A = B = 0), 'zero' (A = 0, B = {C0}), 'id' (A = {r}, B = {C0}),
    'const' (A = B = {C0}), 'carry' (A, B = XORs of slots through the local forms and a slot map)."""
    def __init__(self):
        self.T = Tight()
        self.maps = [colmap(c) for c in range(4)]
        self.kind = ["pad"] * (NBLK * K); self.owner = {}
        for blk in range(NBLK):
            for s in range(USEFUL): self.kind[blk * K + s] = "zero"
        seen = {}
        for c in range(4):
            for lc, gslot in enumerate(self.maps[c]):
                if lc == L_CONST: continue
                assert gslot not in seen, "slot used twice"
                seen[gslot] = (c, lc)
                assert self.kind[gslot] == "zero"
                if lc >= L_CARRY: self.kind[gslot] = "carry"; self.owner[gslot] = (c, lc)
                else: self.kind[gslot] = "id"
        assert self.kind[C0] == "zero"; self.kind[C0] = "const"
        self.carry_cols = sorted(self.T.rows)
        assert len(self.carry_cols) == N_CARRY

    def global_row(self, r):
        """(A, B) as sorted lists of global slots: the explicit matrix rows."""
        k = self.kind[r]
        if k == "pad": return [], []
        if k == "zero": return [], [C0]
        if k == "id": return [r], [C0]
        if k == "const": return [C0], [C0]
        c, lc = self.owner[r]; A, B = self.T.rows[lc]; mp = self.maps[c]
        f = lambda x: sorted(mp[i] for i in range(NLOC) if (x >> i) & 1)
        return f(A), f(B)

    def eval_ab(self, z):
        """a = A z, b = B z for all 3K rows (carry rows through the local forms)."""
        n = NBLK * K; a = [0] * n; b = [0] * n
        zc = z[C0]
        for r in range(n):
            k = self.kind[r]
            if k == "zero": b[r] = zc
            elif k == "id": a[r] = z[r]; b[r] = zc
            elif k == "const": a[r] = zc; b[r] = zc
        for c in range(4):
            mp = self.maps[c]
            zl = bits_to_int([z[mp[i]] for i in range(NLOC)])
            for lc in self.carry_cols:
                A, B = self.T.rows[lc]; r = mp[lc]
                a[r] = (A & zl).bit_count() & 1; b[r] = (B & zl).bit_count() & 1
        return a, b

    def eval_outputs(self, z):
        res = []
        for c in range(4):
            mp = self.maps[c]
            zl = bits_to_int([z[mp[i]] for i in range(NLOC)])
            word = lambda forms: sum(((f & zl).bit_count() & 1) << i for i, f in enumerate(forms))
            res.append(([word(w) for w in self.T.out_lo], [word(w) for w in self.T.out_hi]))
        return res


def rand_comp(rnd, general):
    cv = [rnd.getrandbits(32) for _ in range(8)]; mw = [rnd.getrandbits(32) for _ in range(16)]
    if general: return (cv, mw, rnd.getrandbits(64), rnd.getrandbits(32), rnd.getrandbits(32))
    return (cv, mw, rnd.getrandbits(32), 64, 11)


def pack_block(bits, blk):
    return bytes(sum(bits[blk * K + i + j] << j for j in range(8)) for i in range(0, K, 8))


def main():
    args = sys.argv[1:]
    trials = int(args[args.index("--trials") + 1]) if "--trials" in args else 40
    rnd = random.Random(20261123)
    known_answer()
    print("reference compression: BLAKE3(\"\") known answer OK")
    tr = Triple()
    kinds = {}
    for blk in range(NBLK):
        for s in range(K): kinds.setdefault((blk, tr.kind[blk * K + s]), 0); kinds[(blk, tr.kind[blk * K + s])] += 1
    tot = lambda k: sum(v for (b, kk), v in kinds.items() if kk == k)
    for blk in range(NBLK):
        print("block %d: carry %5d  identity(input) %4d  const %d  zero rows %4d  padding %d" % (
            blk, kinds.get((blk, "carry"), 0), kinds.get((blk, "id"), 0), kinds.get((blk, "const"), 0), kinds.get((blk, "zero"), 0), kinds.get((blk, "pad"), 0)))
    print("triple: carry %d  identity %d  const %d  zero %d  padding %d  (used %d of %d)" % (
        tot("carry"), tot("id"), tot("const"), tot("zero"), tot("pad"), tot("carry") + tot("id") + tot("const"), NBLK * USEFUL))
    assert tot("carry") == 4 * N_CARRY == 41664 and tot("id") == 4 * N_IN == 3584 and tot("const") == 1
    assert tot("zero") == NBLK * USEFUL - 41664 - 3584 - 1 == 978 and tot("pad") == NBLK * (K - USEFUL)
    # constant-b windows: no carry row inside, i.e. B = {C0} for every slot (classes zero / id / const)
    gen_zero = 0; win_zero = 0
    for blk in range(NBLK):
        for s in list(range(0, GS)) + list(range(B_ONE_TAIL, USEFUL)):
            assert tr.kind[blk * K + s] in ("zero", "id", "const"), (blk, s)
        for s in range(USEFUL, K): assert tr.kind[blk * K + s] == "pad"
        for s in range(GS, FREE_HI):
            assert tr.kind[blk * K + s] in ("carry", "zero")
            gen_zero += tr.kind[blk * K + s] == "zero"
        win_zero += sum(tr.kind[blk * K + s] == "zero" for s in list(range(0, GS)) + list(range(FREE_HI, USEFUL)))
    print("constant-b windows [0,1153) and [15104,15409) of every block: only rows with B = {C0}  OK")
    print("general region [1153,15153): 3 x 14000 = 42000 slots, carries 41664, unused (zero rows) %d; window zero rows %d" % (gen_zero, win_zero))
    assert gen_zero == 336 and win_zero == 642
    wA = [tr.T.rows[c][0].bit_count() for c in tr.carry_cols]; wB = [tr.T.rows[c][1].bit_count() for c in tr.carry_cols]
    nzA = 4 * sum(wA) + 4 * N_IN + 1; nzB = 4 * sum(wB) + 4 * N_IN + 1 + 978
    print("explicit matrices of the triple: nnz(A0) = %d, nnz(B0) = %d; carry row weight mean A %.1f B %.1f, max A %d B %d" % (
        nzA, nzB, sum(wA) / len(wA), sum(wB) / len(wB), max(wA), max(wB)))

    bad_rows = bad_out = bad_expl = 0; caught = 0; flips = 0
    for t in range(trials):
        comps = [rand_comp(rnd, general=(t % 2 == 0)) for _ in range(4)]
        z, outs = make_witness(comps)
        a, b = tr.eval_ab(z)
        bad_rows += sum((a[r] & b[r]) != z[r] for r in range(NBLK * K))
        # b = 1 on the windows, a = z on the identity prefix (the values Flock's guarded kernels look for)
        for blk in range(NBLK):
            for s in list(range(0, GS)) + list(range(B_ONE_TAIL, USEFUL)):
                assert b[blk * K + s] == 1 and a[blk * K + s] == z[blk * K + s]
            for s in range(USEFUL, K): assert a[blk * K + s] == b[blk * K + s] == z[blk * K + s] == 0
        got = tr.eval_outputs(z)
        for c in range(4):
            bad_out += sum(x != y for x, y in zip(got[c][0] + got[c][1], outs[c][0] + outs[c][1]))
        if t < 4:
            # explicit global rows on a sample: must agree with the factored evaluation
            for r in rnd.sample(sorted(tr.owner), 150) + [C0, 5, K + 300, 2 * K + 15200, 2 * K + 15000, K + 16000]:
                A, B = tr.global_row(r)
                ea = sum(z[c] for c in A) & 1; eb = sum(z[c] for c in B) & 1
                bad_expl += (ea != a[r]) or (eb != b[r])
        if t < 6:
            # teeth: flip one witness bit, some row must fail
            for _ in range(4):
                r = rnd.randrange(NBLK * K); z2 = list(z); z2[r] ^= 1
                a2, b2 = tr.eval_ab(z2); flips += 1
                caught += any((a2[i] & b2[i]) != z2[i] for i in range(NBLK * K))
    print("%d random triples (half with random block_len/flags/64-bit counter): row violations %d (of %d rows each), output-form mismatches %d (of 2048 bits each), explicit-row disagreements %d" % (
        trials, bad_rows, NBLK * K, bad_out, bad_expl))
    print("single-bit witness flips caught by some row: %d of %d" % (caught, flips))
    ok = bad_rows == 0 and bad_out == 0 and bad_expl == 0 and caught == flips

    if "--matrices" in args:
        path = args[args.index("--matrices") + 1]
        RB = ((NLOC + 63) // 64) * 8
        with open(path, "wb") as f:
            f.write(struct.pack("<8sIIII", b"Q4MATv1\0", NLOC, N_CARRY, RB, NBLK * K))
            for lc in tr.carry_cols: f.write(struct.pack("<I", lc))
            for lc in tr.carry_cols: f.write(tr.T.rows[lc][0].to_bytes(RB, "little"))
            for lc in tr.carry_cols: f.write(tr.T.rows[lc][1].to_bytes(RB, "little"))
            for forms in tr.T.out_lo + tr.T.out_hi:
                for x in forms: f.write(x.to_bytes(RB, "little"))
            for c in range(4): f.write(struct.pack("<%dI" % NLOC, *tr.maps[c]))
            code = {"pad": 0, "zero": 1, "id": 2, "const": 3, "carry": 4}
            f.write(bytes(code[k] for k in tr.kind))
        print("wrote matrices:", path)
    if "--vectors" in args:
        i = args.index("--vectors"); path = args[i + 1]; n = int(args[i + 2])
        with open(path, "wb") as f:
            f.write(struct.pack("<8sI", b"Q4VECv1\0", n))
            for t in range(n):
                comps = [rand_comp(rnd, general=(t % 4 == 3)) for _ in range(4)]
                z, outs = make_witness(comps); a, b = tr.eval_ab(z)
                assert all((a[r] & b[r]) == z[r] for r in range(NBLK * K))
                for (cv, mw, ctr, bl, fl) in comps: f.write(struct.pack("<8I16IQII", *cv, *mw, ctr, bl, fl))
                for v in (z, a, b):
                    for blk in range(NBLK): f.write(pack_block(v, blk))
                for lo, hi in outs: f.write(struct.pack("<16I", *lo, *hi))
        print("wrote %d triples of test vectors: %s" % (n, path))
    print("RESULT:", "PASS" if ok else "FAIL")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
