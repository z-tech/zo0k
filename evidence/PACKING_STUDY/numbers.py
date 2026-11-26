"""PACKING_STUDY numbers: constraint rows, committed bits (unpacked cells) and packed cells (128 bits per
GF(2^128) cell) for (A) 2^18 BLAKE3 compressions, (B) SHA-256 hash chains, (C) ML-DSA-65 verification split into
SHAKE and mod-q parts; plus (D) the SPEC v3.4 profile rule evaluated at the packed sizes.

Stdlib only. Read-only: imports evidence/G03/checks/g03_params.py (not modified; run with -B so no bytecode is
written) and parses the SHA-256 round constants from the local Flock source. Prints to stdout only.

Run from the Lake root:
  python3 -I -B evidence/PACKING_STUDY/numbers.py > evidence/PACKING_STUDY/numbers.out

Every constant below carries its source. "fork" = rust/zlock (Layr-Labs/flock-challenge-multi@5382d65, the local
Flock checkout); "HEAD" = github.com/succinctlabs/flock@4a7f4706e3cd696b0d9809c329109a521d869600 (2026-11-21,
read with `gh api`). The ML-DSA bit-circuit counts are the measured shape of this user's earlier binary-CCS
ML-DSA-65 circuit (../zkgolf_ml_dsa/Application/binary_ccs/optimized-results/construction.json), not a Flock
circuit; Flock has no ML-DSA or mod-q circuit. Evidence class of every derived number: [COMP] (a deterministic
recomputation), never a proof.
"""
import math
import os
import re
import sys

ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", ".."))
sys.path.insert(0, os.path.join(ROOT, "evidence", "G03", "checks"))
import g03_params as g  # noqa: E402  (read-only import; SPEC v3.4 generator)

PACK = 128  # bits per GF(2^128) cell (Flock App. B.1: basis {b_v}, v in {0,1}^7)


def clog2(n):
    return (n - 1).bit_length()


def hr(t):
    print("=" * 110)
    print(t)


# ---------------------------------------------------------------------------------------------------------------
# Circuit constants (sourced)
# ---------------------------------------------------------------------------------------------------------------
BLAKE3 = {
    # fork: rust/zlock/crates/flock-prover/src/r1cs_hashes/blake3.rs:8-10 (7 x 8 x 6 x 31 = 10,416 ANDs),
    #       :31-45 layout, :111 K_LOG = 14, :200 USEFUL_BITS = 15,409; rows C = I (:67-75)
    "fork": dict(k_log=14, ands=7 * 8 * 6 * 31, useful=15_409, inputs=256 + 512 + 4 * 32, const=1,
                 lin=56 * 64, outputs=512),
    # HEAD: blake3.rs:26 (52*184 + 2*183 + 2*182 = 10,298 ANDs), :45-53 layout, :142 K_LOG = 14,
    #       :265 Z_CONST_POS = 11,706 (useful = 11,707)
    "HEAD": dict(k_log=14, ands=52 * 184 + 2 * 183 + 2 * 182, useful=11_707, inputs=256 + 512 + 128, const=1,
                 lin=0, outputs=512),
}


def sha256_k_constants(path):
    src = open(path, encoding="utf-8").read()
    m = re.search(r"pub const SHA256_K: \[u32; 64\] = \[(.*?)\];", src, re.S)
    ks = [int(x, 16) for x in re.findall(r"0x([0-9a-fA-F]{8})", m.group(1))]
    assert len(ks) == 64
    return ks


SHA_K = sha256_k_constants(os.path.join(ROOT, "rust", "zlock", "crates", "flock-prover", "src", "r1cs_hashes",
                                        "sha2.rs"))


def tz(x):
    return (x & -x).bit_length() - 1


# HEAD sha2.rs:136-208: round aux block = 184 + (31 - t_r), t_r = trailing_zeros(K[r]) + 1; ROUND_BASE[64] = 18,757
SHA_HEAD_ROUND_AUX = sum(184 + (31 - (tz(k) + 1)) for k in SHA_K)
SHA256 = {
    # fork: rust/zlock/.../sha2.rs:1-25 layout, :57 K_LOG = 15, :118 USEFUL_BITS = 31,401
    "fork": dict(k_log=15, ands=64 * 32 + 64 * 32 + 64 * 7 * 31 + 48 * 3 * 31 + 8 * 31, useful=31_401,
                 inputs=256 + 512, const=1, lin=48 * 32 + 3 * 64 * 32, outputs=256),
    # HEAD: sha2.rs:80 K_LOG = 15, :193 SCHED_ADD_BITS = 92, :202 N_EA_SLOTS = 32, :208 USEFUL_BITS = 25,470
    "HEAD": dict(k_log=15, ands=64 * 32 + 64 * 32 + SHA_HEAD_ROUND_AUX + 48 * 92 + 8 * 31, useful=25_470,
                 inputs=256 + 512, const=1, lin=2 * 32 * 32, outputs=256),
}

# Keccak-f[1600]: paper Sec. 4.5 (24 rounds x 1600 chi ANDs = 38,400; only-ANDs witness 26 x 1600 = 41,600 bits,
# m0 = 16); fork keccak.rs:437 K_LOG = 16, :452 USEFUL_BITS = 42,560; keccak3.rs:60 K_LOG = 17, :89 USEFUL = 127,552.
# binary_ccs hash.rs keccak_f: per round 320 materialized theta words + 1600 chi product rows -> 24 x 1920 = 46,080.
KECCAK_FLOCK_ANDS = 24 * 1600
KECCAK_FLOCK_COMMITTED = 26 * 1600
KECCAK_BCCS_VARS = 24 * (320 + 1600)

# binary_ccs (this user's earlier ML-DSA-65 bit circuit), optimized-results/construction.json, cumulative
# (rows, variables) after each phase; the credential verifies TWO ML-DSA-65 signatures: an issuer signature under a
# public key (public matrix) and a device signature under a private key (private matrix).
PHASES = [
    ("mdoc binding", 753_351, 751_914),
    ("private signature decoding and bounds", 1_061_569, 1_110_050),
    ("public issuer matrix", 1_061_569, 1_110_050),
    ("private device matrix", 16_204_409, 16_245_180),
    ("both key/message hashes", 18_711_487, 18_752_256),
    ("both challenge samplers", 19_284_417, 19_320_706),
    ("issuer lattice and UseHint", 30_325_141, 30_111_337),
    ("device lattice and UseHint", 53_010_709, 52_524_949),
    ("both challenge hash equalities", 53_656_597, 53_170_069),
]
DELTA = {}
prev = (0, 0)
for name, rows, var in PHASES:
    DELTA[name] = (rows - prev[0], var - prev[1])
    prev = (rows, var)

# FIPS 204 (NIST, 2024; Table 1, Algorithm 8) ML-DSA-65: (k, l) = (6, 5), lambda = 192 (c~ = 48 bytes), q = 8380417.
K_, L_, N_ = 6, 5, 256
RATE256, RATE128 = 136, 168   # binary_ccs hash.rs: shake256 rate 136, shake128 rate 168 (with test vectors)


def absorb_blocks(nbytes, rate):
    """binary_ccs hash.rs `fixed`: blocks = len // rate + 1 (pad10*1 always appends)."""
    return nbytes // rate + 1


def perms(in_bytes, out_bytes, rate):
    """Keccak-f calls of SHAKE(in, out): absorb blocks, plus one extra permutation per further squeezed block."""
    return absorb_blocks(in_bytes, rate) + max(0, math.ceil(out_bytes / rate) - 1)


def profile_row(cells):
    """SPEC v3.4 profile size class for a committed message of `cells` field cells (p = 64)."""
    k = max(16, clog2(cells + 64 + 3 * 64))
    return k


def spec_profile(k):
    p, q = 64, 2 ** k - 64
    Pf, Pc, lam = g.sm_budgeted_both(p, q)
    if Pf is None:
        P1, lam1 = g.sm_budgeted(p, q, 4, 512, rule="dpmu")
        return None, (P1, lam1)
    return (Pf, Pc, lam), None


def describe_k(k):
    if k > 32:
        return "k=%d: beyond any computed profile" % k
    res, alt = spec_profile(k)
    if res is None:
        P1, lam1 = alt
        if P1 is None:
            return "k=%d: NO shape (either ledger)" % k
        return ("k=%d: NO shape meeting 2^-100 under column union; factor-1-only shape lambda_q=%d reads=%d "
                "(margin %.3f bits)" % (k, lam1, P1["reads"], -math.log2(P1["total"]) - 100))
    Pf, Pc, lam = res
    tag = "Lean-proved shape (V04All/H04All, field-valued capstone)" if 16 <= k <= 24 else "[COMP] only (no Lean)"
    return ("k=%d: lambda_q=%d S=%d reads=%d oracle=%d explicit=%d N_S=%d K2=%d margins f1 %.3f / cu %.3f bits; %s"
            % (k, lam, Pf["S"], Pf["reads"], Pf["oracle"], Pf["explicit"], Pf["NS"], Pf["K2"],
               -math.log2(Pf["total"]) - 100, -math.log2(Pc["total"]) - 100, tag))


# ---------------------------------------------------------------------------------------------------------------
hr("0. Consistency checks on the sourced circuit constants")
for name, c in (("BLAKE3", BLAKE3), ("SHA-256", SHA256)):
    for rev, d in c.items():
        tot = d["inputs"] + d["const"] + d["ands"] + d["lin"] + d["outputs"]
        print("  %-7s %-4s slots/instance 2^%d = %d ; ANDs %d ; inputs %d ; lin-id %d ; outputs %d ; const 1 ; "
              "sum %d == useful %d : %s"
              % (name, rev, d["k_log"], 2 ** d["k_log"], d["ands"], d["inputs"], d["lin"], d["outputs"], tot,
                 d["useful"], tot == d["useful"]))
print("  SHA-256 HEAD round aux (sum over r of 184 + 31 - t_r, t_r = tz(K[r]) + 1) = %d ; ROUND_BASE[64] - 5,120 = %d"
      % (SHA_HEAD_ROUND_AUX, 18_757 - 5_120))
print("  Keccak-f: Flock ANDs %d, Flock only-AND committed bits %d ; binary_ccs variables %d"
      % (KECCAK_FLOCK_ANDS, KECCAK_FLOCK_COMMITTED, KECCAK_BCCS_VARS))

# ---------------------------------------------------------------------------------------------------------------
hr("A. 2^18 BLAKE3 compressions (Flock C = I block layout; rows = slots per block = 2^14)")
K = 2 ** 18
for rev in ("fork", "HEAD"):
    d = BLAKE3[rev]
    rows = K * 2 ** d["k_log"]
    print("  %s: constraint rows = committed bits (unpacked cells) = %d = 2^%d ; AND rows %d (2^%.2f) ; "
          "non-padding slots %d" % (rev, rows, clog2(rows), K * d["ands"], math.log2(K * d["ands"]), K * d["useful"]))
rows = K * 2 ** 14
print("  packed cells (Flock layout) = %d = 2^%d ; dense layout (HEAD useful bits) = %d = 2^%.2f"
      % (rows // PACK, clog2(rows // PACK), K * BLAKE3["HEAD"]["useful"] // PACK,
         math.log2(K * BLAKE3["HEAD"]["useful"] / PACK)))
print("  capacity at the largest proved size 2^24: unpacked %d compressions (Flock layout); packed %d compressions"
      % (2 ** 24 // 2 ** 14, 2 ** 24 * PACK // 2 ** 14))

# ---------------------------------------------------------------------------------------------------------------
hr("B. SHA-256 hash chain of L compressions (Flock C = I block layout; 2^15 slots per compression)")
for rev in ("fork", "HEAD"):
    d = SHA256[rev]
    print("  %s per compression: rows 2^15 = %d ; ANDs %d ; non-padding %d ; packed cells %d"
          % (rev, 2 ** 15, d["ands"], d["useful"], 2 ** 15 // PACK))
print("  %-6s %14s %16s %16s %12s  %s" % ("L", "rows=bits", "AND rows (HEAD)", "AND rows (fork)", "packed",
                                           "packed size class"))
for e in (9, 10, 14, 16, 17, 18):
    L = 2 ** e
    print("  2^%-4d %14d %16d %16d %12d  2^%d"
          % (e, L * 2 ** 15, L * SHA256["HEAD"]["ands"], L * SHA256["fork"]["ands"], L * 2 ** 15 // PACK,
             clog2(L * 2 ** 15 // PACK)))
print("  capacity at the largest proved size 2^24: unpacked L = %d ; packed L = %d"
      % (2 ** 24 // 2 ** 15, 2 ** 24 * PACK // 2 ** 15))

# ---------------------------------------------------------------------------------------------------------------
hr("C. ML-DSA-65 verification (FIPS 204 Alg. 8), external mu; SHAKE part vs mod-q part as bit circuits")
w1enc = K_ * N_ * 4 // 8           # mldsa65.py w1_encode: 4 bits per coefficient, 128 bytes per polynomial
p_ct = perms(64 + w1enc, 48, RATE256)
p_sib_bound = perms(48, 272, RATE256)     # binary_ccs sampling.rs: 272 SHAKE256 bytes
p_sib_min = perms(48, 136, RATE256)       # one squeeze block (8 sign bytes + >= 49 index bytes when few rejections)
p_sib_golf = perms(48, 4096, RATE256)     # zkGolf finite profile: 4096 bytes
p_expA_bound = K_ * L_ * perms(34, 6 * RATE128, RATE128)   # binary_ccs: six SHAKE128 blocks per polynomial
p_expA_min = K_ * L_ * perms(34, 5 * RATE128, RATE128)     # 5 blocks = 840 bytes >= 768 needed without rejection
p_expA_golf = K_ * L_ * perms(34, 4096, RATE128)
p_tr = perms(1952, 64, RATE256)
print("  Keccak-f calls: c~' = H(mu||w1Encode) %d (input %d bytes) ; SampleInBall %d (272-byte bound; %d minimum; "
      "%d at the zkGolf 4096-byte bound)" % (p_ct, 64 + w1enc, p_sib_bound, p_sib_min, p_sib_golf))
print("                  private key only: ExpandA %d (6-block bound; %d with 5 blocks; %d at 4096 bytes) ; "
      "tr = H(pk) %d" % (p_expA_bound, p_expA_min, p_expA_golf, p_tr))
for name in ("private signature decoding and bounds", "private device matrix", "both key/message hashes",
             "both challenge samplers", "issuer lattice and UseHint", "device lattice and UseHint",
             "both challenge hash equalities"):
    print("  binary_ccs phase %-40s +rows %11d  +variables %11d" % (name, *DELTA[name]))

half = lambda name, i: DELTA[name][i] // 2  # the two signatures have identical format (assumption, stated)
pub = {
    "decode/bounds (half of both)": (half("private signature decoding and bounds", 0),
                                     half("private signature decoding and bounds", 1)),
    "SampleInBall incl. its Keccak (half of both)": (half("both challenge samplers", 0),
                                                     half("both challenge samplers", 1)),
    "c~' hash + equality (half of both)": (half("both challenge hash equalities", 0),
                                           half("both challenge hash equalities", 1)),
    "mod-q: NTTs, products, INTT, UseHint (public A, t1)": DELTA["issuer lattice and UseHint"],
}
priv = dict(pub)
del priv["mod-q: NTTs, products, INTT, UseHint (public A, t1)"]
priv["ExpandA incl. its Keccak (30 polys, 6-block bound)"] = DELTA["private device matrix"]
priv["tr = H(pk): %d Keccak-f (derived, x 46,080)" % p_tr] = (p_tr * KECCAK_BCCS_VARS, p_tr * KECCAK_BCCS_VARS)
priv["mod-q: NTTs, products, INTT, UseHint (private A, t1)"] = DELTA["device lattice and UseHint"]

for label, parts, nperm in (("PUBLIC key (A expanded outside the circuit)", pub, p_ct + p_sib_bound),
                            ("PRIVATE key (A, tr derived in the circuit)", priv,
                             p_ct + p_sib_bound + p_expA_bound + p_tr)):
    rows = sum(r for r, _ in parts.values())
    var = sum(v for _, v in parts.values())
    kec_b = nperm * KECCAK_BCCS_VARS
    modq = sum(v for n, (_, v) in parts.items() if n.startswith("mod-q"))
    print("  -- %s" % label)
    for n, (r, v) in parts.items():
        print("     %-55s rows %11d  variables %11d" % (n, r, v))
    print("     TOTAL rows %d (2^%.2f) ; committed bits = unpacked cells %d (2^%.2f) ; packed cells %d (2^%.2f)"
          % (rows, math.log2(rows), var, math.log2(var), -(-var // PACK), math.log2(var / PACK)))
    print("     Keccak-f calls %d: binary_ccs %d bits (%.1f%%), Flock encoding %d AND rows ; mod-q part %d bits "
          "(%.1f%%) ; other (sampler logic, decoding, bounds) %d bits (%.1f%%)"
          % (nperm, kec_b, 100.0 * kec_b / var, nperm * KECCAK_FLOCK_ANDS, modq, 100.0 * modq / var,
             var - kec_b - modq, 100.0 * (var - kec_b - modq) / var))
    print("     unpacked size class 2^%d ; packed size class 2^%d" % (clog2(max(rows, var)), clog2(-(-var // PACK))))

# ---------------------------------------------------------------------------------------------------------------
hr("D. SPEC v3.4 profile rule (g03_params.sm_budgeted_both, rule 'dpmu', p = 64) at the relevant size classes")
for k in (16, 17, 19, 22, 24, 25, 26):
    print("  " + describe_k(k))
print("  note: the packed protocol's front end has more rounds (bit-level zero-check with l = log2(rows) <= 32, a")
print("        univariate-skip row 2(2^6-1)/|F|, about 32 lincheck rows 2/|F|, linking and bridge rows) than the")
print("        field-valued schedule this rule prices. They add a few hundred /2^128 in total (< 2^-119), which")
print("        leaves every margin above unchanged at the printed precision. Profiles price committed cells only.")
