#!/usr/bin/env python3
"""Generate ag_code_consts.rs from the AG-skip verification certificate (AG Step 0).

Run (isolated mode; the certificate directory is data, never imported):

    python3 -I gen_ag_code.py <F2_human_audit dir> [out.rs]

Default output: ag_code_consts.rs next to this script.

Parsed inputs (all from F2_human_audit/ of succinctlabs/AG-skip-Verification-Certificate at commit
84f045a08292b4a3dadc0cbf257f391fe9641fc5):
  paper_instance.json                                   R rows (u64 hex) and eta exponents
  R_matrix_F2_genus95_candidate.sage                    R_rows (0/1 lists), row_profile
  F2_genus95_candidate_product_evaluator_polynomials.sage  eta, cover basis, gamma_numerator_coeffs [i][a][j]
  F2_genus95_candidate_base_evaluator_polynomials.sage  base_denominator, base_gamma_numerator_coeffs [j][a][k]
  check_F2_product_properties.sage                      artin_schreier_rhs_coeffs (g_1..g_3), base curve equation

Polynomials over GF(2) in x are emitted as u64 bitmasks (bit k = coefficient of x^k).
Also emitted (computed here, checked again by the Rust test): the GF(2^128) trace mask and a 128x128
GF(2) right inverse of a -> a^2 + a for the GHASH polynomial basis (x^128 + x^7 + x^2 + x + 1).
"""
import ast
import hashlib
import json
import os
import re
import sys

COMMIT = "84f045a08292b4a3dadc0cbf257f391fe9641fc5"
FILES = [
    "paper_instance.json",
    "R_matrix_F2_genus95_candidate.sage",
    "F2_genus95_candidate_product_evaluator_polynomials.sage",
    "F2_genus95_candidate_base_evaluator_polynomials.sage",
    "check_F2_product_properties.sage",
    "README.md",
]


def die(msg):
    sys.stderr.write("gen_ag_code: FAIL: %s\n" % msg)
    sys.exit(1)


def poly(s):
    """Parse 'x^49 + x^3 + x + 1' (GF(2) coefficients) into a bitmask."""
    s = s.strip()
    if s.startswith("(") and s.endswith(")") and s.count("(") == 1:
        s = s[1:-1]
    if s == "0":
        return 0
    m = 0
    for t in s.split("+"):
        t = t.strip()
        if t == "1":
            e = 0
        elif t == "x":
            e = 1
        else:
            mm = re.fullmatch(r"x\^(\d+)", t)
            if not mm:
                die("bad monomial %r in %r" % (t, s))
            e = int(mm.group(1))
        if (m >> e) & 1:
            die("repeated monomial in %r" % s)
        m |= 1 << e
    return m


def literal_after(text, name):
    """ast.literal_eval of the bracketed literal assigned to `name` at line start."""
    m = re.search(r"^%s = " % re.escape(name), text, re.M)
    if not m:
        die("missing %s" % name)
    i = m.end()
    if text[i] not in "[(":
        die("%s is not a list literal" % name)
    depth, j, instr = 0, i, None
    while True:
        c = text[j]
        if instr:
            if c == instr:
                instr = None
        elif c in "'\"":
            instr = c
        elif c in "[(":
            depth += 1
        elif c in "])":
            depth -= 1
            if depth == 0:
                break
        j += 1
    return ast.literal_eval(text[i:j + 1])


def scalar_after(text, name):
    m = re.search(r"^%s = C\((.*)\)\s*$" % re.escape(name), text, re.M)
    if not m:
        die("missing %s" % name)
    return poly(m.group(1))


def pmul(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        a <<= 1
        b >>= 1
    return r


def pdivmod(a, b):
    q = 0
    db = b.bit_length()
    while a.bit_length() >= db:
        s = a.bit_length() - db
        q |= 1 << s
        a ^= b << s
    return q, a


# ---- GF(2^128), GHASH polynomial basis ----
MOD = (1 << 128) | 0x87


def fmul(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        b >>= 1
        a <<= 1
        if a >> 128:
            a ^= MOD
    return r


def fsq(a):
    return fmul(a, a)


def trace(a):
    s, t = a, a
    for _ in range(127):
        t = fsq(t)
        s ^= t
    return s


def main():
    if len(sys.argv) < 2:
        die("usage: python3 -I gen_ag_code.py <F2_human_audit dir> [out.rs]")
    src = sys.argv[1]
    out = sys.argv[2] if len(sys.argv) > 2 else os.path.join(os.path.dirname(os.path.abspath(__file__)), "ag_code_consts.rs")
    raw = {f: open(os.path.join(src, f), "rb").read() for f in FILES}
    sha = {f: hashlib.sha256(raw[f]).hexdigest() for f in FILES}
    txt = {f: raw[f].decode("utf-8") for f in FILES}

    # ---- R ----
    inst = json.loads(txt["paper_instance.json"])
    r_json = [int(h, 16) for h in inst["R_rows_u64"]]
    if len(r_json) != 222:
        die("R json length")
    rows = literal_after(txt["R_matrix_F2_genus95_candidate.sage"], "R_rows")
    if len(rows) != 222 or any(len(r) != 64 for r in rows):
        die("R_rows shape")
    r_sage = [sum(b << j for j, b in enumerate(r)) for r in rows]
    if r_sage != r_json:
        die("R_rows (sage) != R_rows_u64 (paper_instance.json)")
    for i in range(64):
        if r_json[i] != 1 << i:
            die("R row %d is not identity" % i)
    profile = literal_after(txt["R_matrix_F2_genus95_candidate.sage"], "row_profile")
    exp_profile = [("finite", p, o) for o in range(3) for p in range(64)] + [("finite", p, 3) for p in range(30)]
    if [tuple(p) for p in profile] != exp_profile:
        die("row_profile is not 64+64+64+30 block order")
    # Every suffix row of R has even weight (R * all-ones = (1,0)); used by design choice C2.
    even_suffix = all(bin(r).count("1") % 2 == 0 for r in r_json[64:])

    # ---- eta ----
    pe = txt["F2_genus95_candidate_product_evaluator_polynomials.sage"]
    eta = scalar_after(pe, "product_denominator")
    eta_json = sum(1 << e for e in inst["eta_nonzero_powers"])
    if eta != eta_json:
        die("eta mismatch between json and product evaluator")
    readme_eta = poly(re.search(r"^eta = (.*)\.$", txt["README.md"], re.M).group(1))
    if readme_eta != eta:
        die("eta mismatch with README")
    cover = literal_after(pe, "cover_basis_exponents")
    if [tuple(c) for c in cover] != [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1)]:
        die("cover basis order (z1,z2,z3) exponents differ from (1,z3,z2,z2z3,z1,z1z3,z1z2,z1z2z3)")
    curve_re = r"^base_curve_polynomial = Y\^4 \+ \(x \+ 1\)\*Y\^2 \+ \(x\^3 \+ x\)\*Y \+ x\^7 \+ x\^3\s*$"
    for f in ("F2_genus95_candidate_product_evaluator_polynomials.sage", "F2_genus95_candidate_base_evaluator_polynomials.sage"):
        if not re.search(curve_re, txt[f], re.M):
            die("base curve equation differs in %s" % f)
    gam = literal_after(pe, "gamma_numerator_coeffs")
    if len(gam) != 222 or any(len(g) != 8 or any(len(c) != 4 for c in g) for g in gam):
        die("gamma_numerator_coeffs shape")
    E = [[[poly(gam[i][a][j]) for j in range(4)] for a in range(8)] for i in range(222)]
    nz = sum(1 for i in range(222) for a in range(8) for j in range(4) if E[i][a][j])
    bits = sum(bin(E[i][a][j]).count("1") for i in range(222) for a in range(8) for j in range(4))
    for i in range(222):
        for a in range(8):
            for j in range(4):
                if E[i][a][j].bit_length() - 1 > 49 - 2 * j:
                    die("deg E[%d][%d][%d] > 49-2j" % (i, a, j))

    # ---- base evaluator ----
    be = txt["F2_genus95_candidate_base_evaluator_polynomials.sage"]
    bden = scalar_after(be, "base_denominator")
    bcover = literal_after(be, "cover_basis_exponents")
    if bcover != cover:
        die("base cover basis differs")
    bg = literal_after(be, "base_gamma_numerator_coeffs")
    if len(bg) != 64 or any(len(g) != 8 or any(len(c) != 4 for c in g) for g in bg):
        die("base_gamma_numerator_coeffs shape")
    BE = [[[poly(bg[i][a][j]) for j in range(4)] for a in range(8)] for i in range(64)]
    if max(BE[i][a][j].bit_length() for i in range(64) for a in range(8) for j in range(4)) > 64:
        die("base evaluator degree >= 64")

    # ---- g_i ----
    cp = txt["check_F2_product_properties.sage"]
    asr = literal_after(cp, "artin_schreier_rhs_coeffs")
    if len(asr) != 3 or any(len(c) != 4 for c in asr):
        die("artin_schreier_rhs_coeffs shape")
    h2 = poly("x^10 + x^4 + 1")
    D = pmul(0b11, h2)  # d = (x+1)(x^10+x^4+1)
    gnum_raw, gden_raw, gnum = [], [], []
    for i in range(3):
        nr, dr, nc = [], [], []
        for j in range(4):
            s = asr[i][j].replace(" ", "")
            if s == "0":
                n, d = 0, 1
            elif "/" in s:
                ns, ds = s.split("/")
                n, d = poly(ns.replace("+", " + ")), poly(ds.replace("+", " + "))
            else:
                n, d = poly(s.replace("+", " + ")), 1
            q, r = pdivmod(D, d)
            if r:
                die("g_%d denominator does not divide d" % (i + 1))
            nr.append(n)
            dr.append(d)
            nc.append(pmul(n, q))
        gnum_raw.append(nr)
        gden_raw.append(dr)
        gnum.append(nc)
    # Cross-check against the human-readable comment block (z_i^2 + z_i = ...) in the same file.
    if "z2^2 + z2 =   (x^4+x^2+x)/(x^11+x^10+x^5+x^4+x+1) * y^3" not in cp:
        die("g_2 comment block changed")

    # ---- trace mask, AS right inverse ----
    trmask = 0
    for k in range(128):
        t = trace(1 << k)
        if t not in (0, 1):
            die("trace not in F2")
        trmask |= t << k
    # f(a) = a^2 + a, F2-linear; columns f(e_k)
    fcol = [fsq(1 << k) ^ (1 << k) for k in range(128)]
    # Gaussian elimination: for each target in the image, find preimage with bit 0 clear.
    # Use basis vectors e_1..e_127 only (preimages with bit 0 = 0): f restricted to them is injective
    # (kernel of f is {0,1}) with image = trace-0 hyperplane (dimension 127).
    basis = {}
    for k in range(1, 128):
        v, c = fcol[k], 1 << k
        while v:
            h = v.bit_length() - 1
            if h in basis:
                bv, bc = basis[h]
                v ^= bv
                c ^= bc
            else:
                basis[h] = (v, c)
                break
        else:
            die("f not injective on e_1..e_127")

    def solve(al):
        v, c = al, 0
        while v:
            h = v.bit_length() - 1
            if h not in basis:
                return None
            bv, bc = basis[h]
            v ^= bv
            c ^= bc
        return c

    u = next(1 << k for k in range(128) if (trmask >> k) & 1)  # trace-1 element, mapped to 0
    rinv = []
    for k in range(128):
        t = 1 << k
        if (trmask >> k) & 1:
            t ^= u
        a = solve(t)
        if a is None or a & 1:
            die("AS right inverse construction failed at %d" % k)
        if fsq(a) ^ a != t:
            die("AS right inverse check failed at %d" % k)
        rinv.append(a)

    # ---- emit ----
    def h64(v):
        return "0x%016x" % v

    def pair(v):
        return "[0x%016x, 0x%016x]" % (v & ((1 << 64) - 1), v >> 64)

    L = []
    w = L.append
    w("// GENERATED by gen_ag_code.py -- DO NOT EDIT. AG Step 0 constants for the explicit binary-preserving code of")
    w("// \"Speeding up Sumcheck using Algebraic Geometry\" (ePrint 2026/2494), from")
    w("// github.com/succinctlabs/AG-skip-Verification-Certificate, F2_human_audit/, commit %s." % COMMIT)
    w("// Source SHA-256:")
    for f in FILES:
        w("//   %s  %s" % (sha[f], f))
    w("// Polynomials over GF(2) in x are u64 bitmasks (bit k = coefficient of x^k). The curve is defined over GF(2), so")
    w("// any basis of GF(2^128) works; this file uses F128's GHASH polynomial basis (x^128 + x^7 + x^2 + x + 1, bit i of")
    w("// lo = x^i) only for AG_TR_MASK and AG_AS_RINV ([lo, hi] pairs).")
    w("// Checked by the generator: R (sage) == R_rows_u64 (json); rows 0..63 identity; row_profile = 64+64+64+30 jets;")
    w("// eta equal in json/README/evaluator; cover order (1,z3,z2,z2z3,z1,z1z3,z1z2,z1z2z3); deg E[i][a][j] <= 49-2j;")
    w("// every g_i denominator divides d; AS right inverse f(G t) = t on the trace-0 hyperplane, bit 0 of G t = 0.")
    w("// E: %d nonzero entries, %d coefficient bits. Suffix rows of R have even weight: %s." % (nz, bits, even_suffix))
    w("")
    w("pub const AG_SRC_COMMIT: &str = \"%s\";" % COMMIT)
    w("pub const AG_SRC_SHA256: [(&str, &str); %d] = [" % len(FILES))
    for f in FILES:
        w("    (\"%s\", \"%s\")," % (f, sha[f]))
    w("];")
    w("")
    w("/// R = (I_64; R_0), 222 rows; bit j of row i = R[i][j]. Rows 64k..64k+63 = k-th Hasse jet at points 0..63 (k=0,1,2),")
    w("/// rows 192..221 = third jet at points 0..29.")
    w("pub const AG_R: [u64; 222] = [")
    for i in range(0, 222, 4):
        w("    " + " ".join(h64(v) + "," for v in r_json[i:i + 4]))
    w("];")
    w("/// eta(x), the common denominator of the product evaluator.")
    w("pub const AG_ETA: u64 = %s;" % h64(eta))
    w("/// d(x) = (x+1)(x^10+x^4+1).")
    w("pub const AG_D: u64 = %s;" % h64(D))
    w("/// x^10+x^4+1 (= h^2, h = x^5+x^2+1).")
    w("pub const AG_H2: u64 = %s;" % h64(h2))
    w("")
    w("/// g_i = sum_j (AG_G_NUM_RAW[i][j] / AG_G_DEN_RAW[i][j]) y^j, as printed in check_F2_product_properties.sage.")
    w("pub const AG_G_NUM_RAW: [[u64; 4]; 3] = [")
    for i in range(3):
        w("    [" + ", ".join(h64(v) for v in gnum_raw[i]) + "],")
    w("];")
    w("pub const AG_G_DEN_RAW: [[u64; 4]; 3] = [")
    for i in range(3):
        w("    [" + ", ".join(h64(v) for v in gden_raw[i]) + "],")
    w("];")
    w("/// g_i = (sum_j AG_G_NUM[i][j] y^j) / AG_D (common denominator d).")
    w("pub const AG_G_NUM: [[u64; 4]; 3] = [")
    for i in range(3):
        w("    [" + ", ".join(h64(v) for v in gnum[i]) + "],")
    w("];")
    w("")
    w("/// Trace mask: Tr(a) = parity(a.lo & M[0]) ^ parity(a.hi & M[1]).")
    w("pub const AG_TR_MASK: [u64; 2] = %s;" % pair(trmask))
    w("/// Column k = G(x^k) for a linear G with G(t)^2 + G(t) = t for every trace-0 t, and bit 0 of G(t) = 0.")
    w("pub const AG_AS_RINV: [[u64; 2]; 128] = [")
    for k in range(0, 128, 2):
        w("    " + " ".join(pair(v) + "," for v in rinv[k:k + 2]))
    w("];")
    w("")
    w("/// Product evaluator numerators, storage order [i][a][j] (coordinate, cover monomial, y exponent):")
    w("/// E_i = sum_{a<8, j<4} AG_E[i][a][j](x) y^j m_a, m = (1, z3, z2, z2 z3, z1, z1 z3, z1 z2, z1 z2 z3); psi_i = E_i / eta.")
    w("pub const AG_E: [[[u64; 4]; 8]; 222] = [")
    for i in range(222):
        w("    [ // %d" % i)
        for a in range(8):
            w("        [" + ", ".join(h64(v) for v in E[i][a]) + "],")
        w("    ],")
    w("];")
    w("")
    w("/// Direct base evaluator (test oracle only): phi_j = (sum AG_BASE_E[j][a][k](x) y^k m_a) / AG_BASE_DEN(x).")
    w("pub const AG_BASE_DEN: u64 = %s;" % h64(bden))
    w("pub const AG_BASE_E: [[[u64; 4]; 8]; 64] = [")
    for i in range(64):
        w("    [ // %d" % i)
        for a in range(8):
            w("        [" + ", ".join(h64(v) for v in BE[i][a]) + "],")
        w("    ],")
    w("];")
    data = "\n".join(L) + "\n"
    with open(out, "w") as fh:
        fh.write(data)
    print("gen_ag_code: wrote %s (%d bytes, sha256 %s)" % (out, len(data), hashlib.sha256(data.encode()).hexdigest()))
    print("gen_ag_code: E nonzero=%d bits=%d; eta=%s; d=%s; even suffix rows=%s" % (nz, bits, h64(eta), h64(D), even_suffix))
    for f in FILES:
        print("  %s  %s" % (sha[f], f))


if __name__ == "__main__":
    main()
