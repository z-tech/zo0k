"""FLOCK_COMPARE MODEL: parametric prover-time model of Flock (measured baseline) and packed Bizook B^pk (UNPROVED), plus knobs.

Extends estimate.py (stage 1, unchanged; imported with its prints suppressed) and shapes_probe.py (profile generator wrapper).
Labels in every printed row:  [M] measured unit cost or measured Flock phase, [N] counted work (formula in protocol parameters),
[E] estimate = counted work x measured unit.  The packed protocol is UNPROVED.

Run: python3 -B evidence/FLOCK_COMPARE/model.py > evidence/FLOCK_COMPARE/model.out     (python3 -B, not -I: it imports its siblings)
"""
import contextlib, io, math, os, re, sys, importlib.util
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
RAW = os.path.join(HERE, "raw")

with contextlib.redirect_stdout(io.StringIO()):
    import estimate as E1          # stage-1 parse of the Flock runs (cool / median phases, totals)
import shapes_probe as SP          # generator wrapper (rule dpmu with mu0, mu_later, rate0, Tmax)
P25 = SP.P                         # profile25 module (byte_model)
Q = SP.Q
N1 = 2 ** 25                       # packed cells = 2^18 BLAKE3 compressions x 2^14 rows / 128

# ------------------------------------------------------------------ measured unit costs
def parse_micro2():
    ntt, mer, misc = {}, {}, {}
    for l in open(os.path.join(RAW, "micro2.txt")):
        m = re.match(r"NTT k=(\d+) lanes=(\d+) .* ns_per_butterfly=([\d.]+)", l)
        if m: ntt[(int(m[1]), int(m[2]))] = float(m[3])
        m = re.match(r"MERKLE leaves=(\d+) leaf_bytes=(\d+) wall_s=([\d.]+) .* ns_per_block=([\d.]+)", l)
        if m: mer[(int(m[1]), int(m[2]))] = (float(m[3]), float(m[4]))
        m = re.match(r"COPY .* \(([\d.]+) ns/cell\)", l)
        if m: misc["copy_ns_cell"] = float(m[1])
        m = re.match(r"SALT /dev/urandom .*\(([\d.]+) GB/s\)", l)
        if m: misc["urandom_GBps"] = float(m[1])
        m = re.match(r"SALT BLAKE3 keyed XOF .*\(([\d.]+) GB/s\)", l)
        if m: misc["xof_GBps"] = float(m[1])
    return ntt, mer, misc
NTT_NS, MERKLE, MISC = parse_micro2()
BLOCK_NS = sum(v[1] for v in MERKLE.values() if v[0] > 0.1) / sum(1 for v in MERKLE.values() if v[0] > 0.1)  # mean over trees >= 0.1 s (31.8..32.6)
MULADD_NS = 1.887                  # raw/micro_field.txt: a[i]=a[i]*s+b[i], 2^25 cells, streaming
UNTUNED_SALT_FACTOR = (3.3861 / (8388608 * 5 + 8388607)) * 1e9 / BLOCK_NS   # raw/micro_merkle.txt: 2^23 x 272 B through Flock's unbatched kernel

# Flock production-vs-generic NTT factor, from the fastest Flock run
FL_LANES, FL_K, FL_KMSG = 64, 20, 19
FL_BF = FL_LANES * (2 ** (FL_K - 1)) * FL_KMSG                       # butterflies of Flock level 0 (rate 1/2, 2^19 message)
FL_MER_BLOCKS = 2 ** 20 * 16 + (2 ** 20 - 1)                          # 2^20 leaves x 1024 B = 16 blocks + internal nodes
FL_MER_S = FL_MER_BLOCKS * BLOCK_NS * 1e-9
FL_NTT_GENERIC_S = FL_BF * NTT_NS[(20, 64)] * 1e-9
FL_NTT_PROD_S = E1.cool["commit"] - FL_MER_S
F_PROD = FL_NTT_PROD_S / FL_NTT_GENERIC_S

LAST = {}
ALLROWS = {}
STATUS = {}
INFO = {}
def clog2(n): return (n - 1).bit_length()

# ------------------------------------------------------------------ counted mask work (B^pk front end), mul-adds
def mask_counts(m_bits=32, k_skip=6, k_log=14):
    """Counted from SPEC section 4 (front mask), section 5 (sum-zero mask) and PACKING_STUDY section 2 (skip mask).
    Each item: (description, mul-adds)."""
    rounds_zc = m_bits - k_skip                                   # per-variable zero-check rounds after the skip round (26)
    items = []
    # SPEC s4: M(X)=tail+sum s_j(X_{j-1}) prod X_i ; s_j(Y)=sum_{e=1..3} m_{j,e}Y^e ; rounds send (c0,c2,c3), Q = eps*P + M
    items.append(("zero-check front mask: per round s_j(theta) Horner deg 3 (3) + running R update (1) + eps scaling of c0,c2,c3 (3)", rounds_zc * 7))
    # PACKING_STUDY s2: skip round mask eq*V_S(Y)*g(Y), deg g <= 2^k_skip - 2 = 62 (63 coins); sent values on 128 points (P^ab, P^z on Lambda)
    pts = 2 * 2 ** k_skip
    items.append(("zero-check skip-round mask: g (62 Horner steps) + V_S (6) at 128 transmitted points", pts * (2 ** k_skip - 2 + k_skip)))
    # lincheck sum-zero mask s_1(Y)=m_1(Y^2+Y) per round (SPEC s5): per round eval (2) + R update (1) + message (2)
    items.append(("lincheck sum-zero mask: 8 per-variable rounds x 5", (k_log - k_skip) * 5))
    items.append(("lincheck skip-part mask: 64 coins at 64 points, degree 62", 2 ** k_skip * (2 ** k_skip - 2)))
    # trace-dual link (PACKING_STUDY s2): e_k from s_hat in O(128^2); 127 squares + Horner chain; bridge z = rho + t*sum mu_j x_j
    items.append(("link: e_k from s_hat (128^2) + Horner chain (127 x 2) + bridge (128)", 128 * 128 + 127 * 2 + 128))
    items.append(("hidden product gadget, eta batching, mu~, eps, constants", 64))
    return items

# ------------------------------------------------------------------ the model
def merkle_blocks(leaves, row_cells, salted, tuned=True):
    leaf_bytes = row_cells * 16
    rb = (leaf_bytes + 63) // 64
    return leaves * (rb + (1 if salted else 0)) + (leaves - 1)

def bizook_time(Pf, salted=True, tuned=True, salt_src="xof", pair_leaf=False, cost_basis="cool",
                mask_model="counted", sigma_model="counted", wit_etc=None):
    """Returns (rows, total_seconds).  rows: list of dict(name, formula, unit, seconds, kind, relation)."""
    c = E1.cool if cost_basis == "cool" else E1.med
    st = Pf["stages"]; S = len(st)
    rows = []
    def add(name, formula, unit, sec, rel): rows.append(dict(name=name, formula=formula, unit=unit, sec=sec, rel=rel))
    add("witness generation + packing", "Flock's own witness phase, same 2^25-cell packed witness", "Flock measured phase (raw/f18_*.txt)", c["witness"], "identical to Flock")
    add("LAY-DP column arrangement", "2 passes x N1 cells", "copy %.3f ns/cell [M]" % MISC["copy_ns_cell"], 2 * N1 * MISC["copy_ns_cell"] * 1e-9, "Bizook addition")
    # level-0 encode + Merkle
    s0 = st[0]; k0 = int(math.log2(s0["n"])); m0 = s0["m"]; L0 = clog2(s0["K"])
    bf0 = m0 * (s0["n"] // 2) * L0
    add("level-0 encode", "m0 x (n0/2) x ceil(log2 K0) = %d x %d x %d = %.3e butterflies" % (m0, s0["n"] // 2, L0, bf0),
        "%.3f ns/butterfly (generic NTT k=%d, %d lanes, micro2) x production factor %.3f" % (NTT_NS[(k0, m0)], k0, m0, F_PROD),
        bf0 * NTT_NS[(k0, m0)] * F_PROD * 1e-9, "replacement of Flock's encode (different shape)")
    leaves0 = s0["n"] // (2 if pair_leaf else 1); row0 = m0 * (2 if pair_leaf else 1)
    b0 = merkle_blocks(leaves0, row0, salted)
    unit0 = BLOCK_NS * (1.0 if (tuned or not salted) else UNTUNED_SALT_FACTOR)
    add("level-0 Merkle tree", "leaves x (ceil(16 m0 /64) + salt block) + (leaves-1) = %d x (%d%s) + %d = %.3e blocks" % (leaves0, (row0 * 16 + 63) // 64, "+1" if salted else "", leaves0 - 1, b0),
        "%.2f ns per 64-B BLAKE3 block [M]%s" % (unit0, "" if tuned or not salted else " (unbatched 272-B kernel, measured 2.1x)"), b0 * unit0 * 1e-9, "replacement of Flock's Merkle (different leaf)")
    nsalts = leaves0 * (1 if salted else 0)
    if salted:
        gbps = MISC["xof_GBps"] if salt_src == "xof" else MISC["urandom_GBps"]
        add("salt generation, all level-0 leaves", "leaves x 16 B = %d B" % (nsalts * 16), "%s %.3f GB/s [M]" % ("BLAKE3 keyed XOF" if salt_src == "xof" else "/dev/urandom", gbps),
            nsalts * 16 / (gbps * 1e9), "Bizook addition (SPEC section 17: every leaf salted)")
    # levels >= 1
    enc = mer = fold = ker = salt1 = 0.0
    desc = []
    for s, lv in enumerate(st):
        k = int(math.log2(lv["n"])); m = lv["m"]; L = clog2(lv["K"])
        fold += 4 * lv["K"] * (m - 1) * MULADD_NS * 1e-9
        if s == 0: fold0 = 4 * lv["K"] * (m - 1) * MULADD_NS * 1e-9
        if s >= 1:
            u = NTT_NS[(k, m)]
            enc += m * (lv["n"] // 2) * L * u * F_PROD * 1e-9
            lv_leaves = lv["n"]
            mer += merkle_blocks(lv_leaves, m, salted) * BLOCK_NS * (1.0 if tuned else UNTUNED_SALT_FACTOR) * 1e-9
            if salted:
                gbps = MISC["xof_GBps"] if salt_src == "xof" else MISC["urandom_GBps"]
                salt1 += lv_leaves * 16 / (gbps * 1e9)
        if s < S - 1:  # kernel update P-tenc (B01 5.2): min(t(K+log K+2d), (n/2) log K) multiplications
            d = int(math.log2(lv["n"]))
            mults = min(lv["t"] * (lv["K"] + L + 2 * d), (lv["n"] // 2) * L)
            if s == 0:
                ker0 = mults * NTT_NS[(k, m)] * 1e-9
            else:
                ker += mults * NTT_NS[(k, m)] * 1e-9
    n2, K2 = Pf["n2"], Pf["K2"]
    blind = (2 * (n2 // 2) * clog2(K2) + (st[-1]["n"] // 2) * clog2(Pf["NS"])) * 1.5e-9 + 2 * 1024 * 16 / 1e9
    add("levels >= 1: encode (all levels)", "sum_s m_s (n_s/2) ceil(log2 K_s), s=1..%d (shapes %s)" % (S - 1, ", ".join("%dx2^%d" % (l["m"], int(math.log2(l["n"]))) for l in st[1:])),
        "per-shape ns/butterfly [M] x production factor", enc, "Bizook replacement of Flock's recursive encodes")
    add("levels >= 1: Merkle + salts", "sum_s (leaves_s x (m_s+salt block)+leaves_s-1) blocks", "%.2f ns/block [M]; salts %.4f s" % (BLOCK_NS, salt1), mer + salt1, "Bizook replacement")
    add("masked folds, all levels", "sum_s 4 K_s (m_s - 1) mul-adds; level 0 = %d" % (4 * st[0]["K"] * (st[0]["m"] - 1)), "%.3f ns/mul-add [M]" % MULADD_NS, fold, "Bizook addition (Flock folds inside its 0.2 s recursive prover)")
    add("kernel updates P-tenc, all levels", "sum_{s<S-1} min(t_s(K_s+logK_s+2d_s), (n_s/2) logK_s) butterflies; level 0 %.2e" % min(st[0]["t"] * (st[0]["K"] + L0 + 2 * k0), (st[0]["n"] // 2) * L0),
        "ns/butterfly [M] (same shapes)", ker0 + ker, "Bizook addition")
    add("blinders + W2/G2/G_a encodes + queries/openings + pads/mask coins", "Enc(n2,K2) x2 + Enc(n_{S-1},N_S) + ~%d reads + ~%d coin cells" % (Pf["reads"], Pf["coins"]), "1.5 ns/butterfly (small shapes) + 16 B x cells at /dev/urandom", blind + Pf["coins"] * 16 / (MISC["urandom_GBps"] * 1e9) + 1e-3, "Bizook addition")
    add("zero-check (bit level, skip round, eq-factored rounds)", "Flock's rounds over 2^25 packed cells: %.1f ns per packed cell (round 1 skip 23, round 2 22, rounds 3+4 21, tail 2)" % (c["zerocheck"] / N1 * 1e9), "Flock measured phase", c["zerocheck"], "identical to Flock (assumes eq-factored rounds are usable, see 'what bounds the result')")
    mc = mask_counts()
    nma = sum(v for _, v in mc)
    msec = nma * MULADD_NS * 1e-9
    if mask_model == "scaled":
        msec = c["zerocheck"] * (97.1 / 71.2 - 1)
    add("front-end masks (suffix-selector, skip-round, lincheck sum-zero, link)", "COUNTED: %d mul-adds total (items listed in section 3)" % nma if mask_model == "counted" else "stage-1 scaling by the zlock zero-check ratio 97.1/71.2",
        "%.3f ns/mul-add [M]" % MULADD_NS, msec, "Bizook addition")
    add("lincheck (adjoint plan)", "Flock phase: 2^25-cell fold by the outer eq + XOR-DAG plan (%.1f ns/cell)" % (c["lincheck"] / N1 * 1e9), "Flock measured phase", c["lincheck"], "identical to Flock")
    if mask_model == "scaled":
        add("lincheck mask (stage-1 scaled)", "ratio 13.0/5.8", "zlock", c["lincheck"] * (13.0 / 5.8 - 1), "Bizook addition")
    if sigma_model == "counted":
        add("sigma1 dense kernel + link operand", "(4 + 1) x N1 mul-adds = 5 x 2^25 (B01 5.2: sigma1 = 4N; link operand one pass)", "%.3f ns/mul-add [M]" % MULADD_NS, 5 * N1 * MULADD_NS * 1e-9, "replaces Flock's ring-switch combine kernel (%.2f s measured)" % c["combine"])
    else:
        add("sigma1 + link operand (stage-1)", "Flock combine kernel + 1 pass", "Flock measured", c["combine"] + N1 * MULADD_NS * 1e-9, "replaces Flock's combine kernel")
    total = sum(r["sec"] for r in rows)
    LAST.update(enc=enc, mer=mer + salt1, fold_ge1=fold - fold0, ker_ge1=ker)
    return rows, total

def flock_rows(profile="Fast"):
    c = E1.cool
    rows = []
    add = lambda n, f, u, s, k: rows.append(dict(name=n, formula=f, unit=u, sec=s, rel=k))
    add("witness generation + packing", "2^18 BLAKE3 compressions -> 2^32 bits -> 2^25 packed cells", "Flock measured phase", c["witness"], "-")
    add("commit: encode", "64 lanes x 2^19 x 19 = %.3e butterflies" % FL_BF, "%.3f ns/butterfly (generic k=20, 64 lanes [M]) x production factor %.3f (derived: commit - Merkle)" % (NTT_NS[(20, 64)], F_PROD), FL_NTT_PROD_S, "-")
    add("commit: Merkle", "2^20 leaves x 16 blocks + 2^20 internal = %.3e blocks" % FL_MER_BLOCKS, "%.2f ns/block [M]" % BLOCK_NS, FL_MER_S, "-")
    add("zero-check", "rounds over 2^25 packed cells, %.1f ns/cell" % (c["zerocheck"] / N1 * 1e9), "Flock measured phase", c["zerocheck"], "-")
    add("lincheck", "%.1f ns/cell" % (c["lincheck"] / N1 * 1e9), "Flock measured phase", c["lincheck"], "-")
    add("ring switching + opening combine kernel", "%.1f ns/cell" % (c["combine"] / N1 * 1e9), "Flock measured phase", c["combine"], "-")
    add("recursive Ligerito opening (5 levels, queries, fold grinding)", "measured; counted subset (encode+Merkle of levels 1-5) shown in section 2", "Flock measured phase", c["recursive"], "-")
    return rows

def fmt_rows(rows, total, label):
    out = ["| component | (a) work formula [N] | (b) unit cost [M] | (c) seconds | share | (d) vs Flock |", "|---|---|---|---:|---:|---|"]
    for r in rows:
        out.append("| %s | %s | %s | %.3f | %.1f%% | %s |" % (r["name"], r["formula"], r["unit"], r["sec"], 100 * r["sec"] / total, r["rel"]))
    out.append("| **total %s** | | | **%.3f** | 100%% | |" % (label, total))
    return "\n".join(out)

# ------------------------------------------------------------------ profiles, budgets, proof bytes
q = 2 ** 25 - 64
def prof(mu0, ml, rinv, Tmax=512):
    return SP.both(64, q, mu0, ml, Tmax, rinv)

def budget_str(Pf, Pc, lam):
    return "lambda_q %d, S %d, reads %d, oracle %.3e; sum-kappa x2^100 = %.3f (f1, margin %.2f b) / %.3f (col-union, margin %.2f b)" % (
        lam, Pf["S"], Pf["reads"], Pf["oracle"], float(Pf["total"] * 2 ** 100), -math.log2(Pf["total"]) - 100,
        float(Pc["total"] * 2 ** 100), -math.log2(Pc["total"]) - 100)

def bytes_of(Pf, pair_leaf=False):
    bm = P25.byte_model(Pf)
    b = bm["bytes"]
    if pair_leaf:   # level 0 only: each opened leaf carries 2 rows and its path is one level shorter
        l0 = Pf["stages"][0]
        b += l0["m"] * l0["t"] * 16 - l0["t"] * 32
    return b

def main():
    print("# model.py output (all [M]/[N]/[E] labelled; packed protocol UNPROVED)\n")
    print("## Units\n")
    print("- BLAKE3 tree unit (mean over trees >= 0.1 s, leaf sizes 64..1024 B): **%.2f ns per 64-byte block** [M] (per-tree values %s)" % (BLOCK_NS, ", ".join("%.1f" % v[1] for k, v in sorted(MERKLE.items()) if v[0] > 0.1)))
    print("- salted 272-byte leaf through Flock's unbatched kernel: %.2fx the per-block cost [M]" % UNTUNED_SALT_FACTOR)
    print("- F128 mul-add (streaming): %.3f ns [M]; copy %.3f ns/cell [M]; salt source: /dev/urandom %.3f GB/s, BLAKE3 keyed XOF %.3f GB/s [M]" % (MULADD_NS, MISC["copy_ns_cell"], MISC["urandom_GBps"], MISC["xof_GBps"]))
    print("- Flock production NTT factor: Flock level 0 = %.3e butterflies; generic NTT %.3f s; production NTT = fastest-run commit %.3f - Merkle %.3f = %.3f s; factor %.3f [M, derived]" % (FL_BF, FL_NTT_GENERIC_S, E1.cool["commit"], FL_MER_S, FL_NTT_PROD_S, F_PROD))
    print("- NTT ns/butterfly by shape (k, lanes) [M]: " + ", ".join("%d:%d=%.2f" % (k, l, v) for (k, l), v in sorted(NTT_NS.items())))

    print("\n## 1. Flock rows (fastest-run basis; 2^18 compressions, 1 thread) [M] and [N]\n")
    fr = flock_rows(); ftot = sum(r["sec"] for r in fr)
    print(fmt_rows(fr, ftot, "model of Flock"))
    print("\nFlock measured totals (fastest run / median): Secure %.3f / %.3f s, Fast %.3f / %.3f s. The model rows sum to %.3f s (components are from the fastest run of the pooled 28)." % (
        E1.flock_tot["Secure"]["cool"], E1.flock_tot["Secure"]["median"], E1.flock_tot["Fast"]["cool"], E1.flock_tot["Fast"]["median"], ftot))
    # counted subset of Flock recursive levels
    import tomllib
    cfg = tomllib.load(open("/private/tmp/flock_cmp/zlock/crates/flock-core/configs/ligerito/m32_secure.toml", "rb"))
    bf = 0; bl = 0
    for i, lv in enumerate(cfg["levels"]):
        if i == 0: continue
        k = lv["log_msg_cols"] + lv["log_inv_rate"]; lanes = 2 ** lv["log_num_interleaved"]
        bf += lanes * 2 ** (k - 1) * lv["log_msg_cols"] * 1.4e-9
        bl += (2 ** k) * ((lanes * 16 + 63) // 64) * BLOCK_NS * 1e-9
    print("\nCounted subset of Flock's recursive opening (encode of levels 1-5 at 1.4 ns/butterfly + Merkle of levels 1-5): %.3f s of the measured %.3f s (the rest: folds, induced sumchecks, grinding, queries; not modelled)." % (bf + bl, E1.cool["recursive"]))

    print("\n## 2. Packed Bizook rows, base profile A (SPEC v3.4 rule: 16 columns, level 0 rate 1/4, mu_s = 4, salted tuned kernel, salts from XOF), fastest-run basis [E]\n")
    PfA, PcA, lamA = prof(4, 4, 4)
    rowsA, totA = bizook_time(PfA)
    print(fmt_rows(rowsA, totA, "Bizook A"))
    print("\nprofile A: " + budget_str(PfA, PcA, lamA) + "; proof bytes [E] %d" % bytes_of(PfA))

    print("\n## 3. Counted mask work in B^pk's front end (mul-adds)\n")
    mc = mask_counts()
    for d, v in mc: print("- %s: **%d**" % (d, v))
    nma = sum(v for _, v in mc)
    print("- **total %d mul-adds = %.1f microseconds** at %.3f ns [N x M]; stage 1 had scaled by zlock's 97.1/71.2 and 13.0/5.8 ratios = %.2f s. The zlock masks are a different, heavier design (full-length Boolean-bit tensor pads, 32,768 committed cells, masked-over-the-bits transform)." % (nma, nma * MULADD_NS * 1e-3, MULADD_NS, E1.cool["zerocheck"] * (97.1 / 71.2 - 1) + E1.cool["lincheck"] * (13.0 / 5.8 - 1)))

    # ---------------- verdicts helper
    def verdict(total_cool, total_med_basis):
        o = []
        for prof_ in ("Secure", "Fast"):
            rc = total_cool / E1.flock_tot[prof_]["cool"]; rm = total_med_basis / E1.flock_tot[prof_]["median"]
            v = lambda r: "FASTER" if r <= 0.9 else ("SIMILAR" if r < 1.1 else "SLOWER")
            o.append("%s %.2f %s / %.2f %s" % (prof_, rc, v(rc), rm, v(rm)))
        return "; ".join(o)
    # median basis: Flock-derived rows at median, others x drift (as in stage 1)
    def total_median(Pf, **kw):
        rows, _ = bizook_time(Pf, cost_basis="median", **kw)
        t = 0
        for r in rows:
            fd = r["rel"].startswith("identical") or r["name"].startswith("sigma1") and False
            t += r["sec"] if (r["rel"].startswith("identical")) else r["sec"] * E1.drift
        return t
    print("\nBase A verdicts (fastest-run basis / median basis, ratio Bizook/Flock) [E]: " + verdict(totA, total_median(PfA)))

    # ---------------- knobs
    print("\n## 4. Knobs and what-ifs (each a full re-evaluation of the model; budgets from the SPEC generator)\n")
    base = totA
    rowsK = []
    def run(label, mu0, ml, rinv, **kw):
        Pt = prof(mu0, ml, rinv, kw.pop("Tmax", 512)) if "Pf" not in kw else None
        Pf, Pc, lam = Pt
        if Pf is None:
            rowsK.append((label, None, None, None, "NO SHAPE under column union")); return
        pair = kw.get("pair_leaf", False)
        status = "extension [C]" if (mu0 != 4 or ml != 4 or rinv != 4) else ("SPEC rule, implementation choice" if label != "base A: m0=16, rate 1/4, mu_s=4" else "SPEC v3.4 rule")
        STATUS[label] = status; INFO[label] = (mu0, ml, rinv)
        rows, tot = bizook_time(Pf, **kw)
        ALLROWS[label] = rows
        rowsK.append((label, tot, bytes_of(Pf, pair), budget_str(Pf, Pc, lam), tot_med(Pf, kw)))
    def tot_med(Pf, kw):
        return total_median(Pf, **kw)
    run("base A: m0=16, rate 1/4, mu_s=4", 4, 4, 4)
    run("level-0 rate 1/2 (m0=16)", 4, 4, 2)
    run("m0=32, rate 1/4", 5, 4, 4)
    run("m0=32, rate 1/2", 5, 4, 2)
    run("m0=64, rate 1/4", 6, 4, 4)
    run("m0=64, rate 1/2 (= Flock's level-0 shape: 64 lanes, rate 1/2)", 6, 4, 2)
    run("m0=16 rate 1/2, later fold width mu_s=3 (6 levels)", 4, 3, 2)
    run("m0=16 rate 1/2, later fold width mu_s=5 (4 levels)", 4, 5, 2)
    run("m0=32 rate 1/2, mu_s=5 (4 levels)", 5, 5, 2)
    run("m0=64 rate 1/2, mu_s=5", 6, 5, 2)
    run("m0=16 rate 1/4, mu_s=5", 4, 5, 4)
    run("A with unbatched salted kernel (as measured through Flock's tree code)", 4, 4, 4, tuned=False)
    run("A with /dev/urandom salts instead of XOF", 4, 4, 4, salt_src="urandom")
    run("A unsalted leaves (OUTSIDE SPEC section 17 requirement)", 4, 4, 4, salted=False)
    run("A with pair-leaf layout (2 positions per leaf, level 0)", 4, 4, 4, pair_leaf=True)
    run("B (rate 1/2) with pair-leaf layout", 4, 4, 2, pair_leaf=True)
    run("m0=64 rate 1/2, mu_s=5, pair-leaf layout", 6, 5, 2, pair_leaf=True)
    run("m0=32 rate 1/2, mu_s=5, pair-leaf layout", 5, 5, 2, pair_leaf=True)
    run("m0=64 rate 1/2, mu_s=5, /dev/urandom salts", 6, 5, 2, salt_src="urandom")
    run("A with stage-1 scaled masks (zlock ratios)", 4, 4, 4, mask_model="scaled")
    run("A with stage-1 sigma1 (Flock combine + 1 pass)", 4, 4, 4, sigma_model="stage1")
    # measured later levels vs 0.5 s allowance
    levels_ge1 = {}
    for r in rowsA:
        if r["name"].startswith("levels >= 1") or r["name"].startswith("masked folds") or r["name"].startswith("kernel updates"):
            levels_ge1[r["name"]] = r["sec"]
    print("| knob (all else as base A unless stated) | design status | prover s (fastest-run) | saved vs base A (s) | vs Flock Secure / Fast (fastest-run) | proof bytes [E] | profile and error budget [C] | median-basis total |")
    print("|---|---|---:|---:|---|---:|---|---:|")
    ordered = [r for r in rowsK if r[1] is not None]
    ordered.sort(key=lambda r: r[1])
    for label, tot, byts, bud, med_t in ordered:
        print("| %s | %s | %.2f | %+.2f | %.2f / %.2f | %d | %s | %.2f |" % (label, STATUS[label], tot, base - tot, tot / E1.flock_tot["Secure"]["cool"], tot / E1.flock_tot["Fast"]["cool"], byts, bud, med_t))
    for r in rowsK:
        if r[1] is None: print("| %s | - | - | - | - | %s | - |" % (r[0], r[4]))
    rowsA2, _ = bizook_time(PfA)
    print("\nLater levels (s >= 1) measured/counted instead of stage-1's 0.50 s allowance, profile A: encode %.3f + Merkle and salts %.3f + folds %.3f + kernel updates %.3f = **%.3f s** [E]." % (LAST["enc"], LAST["mer"], LAST["fold_ge1"], LAST["ker_ge1"], LAST["enc"] + LAST["mer"] + LAST["fold_ge1"] + LAST["ker_ge1"]))

    # ---------------- floor
    print("\n## 5. What bounds the result\n")
    c = E1.cool
    shared = c["witness"] + c["zerocheck"] + c["lincheck"]
    print("- Shared components (witness %.2f + zero-check %.2f + lincheck %.2f) = **%.2f s** [M, fastest run]; Flock Fast total %.2f s, Secure %.2f s: shared share %.0f%% / %.0f%%." % (
        c["witness"], c["zerocheck"], c["lincheck"], shared, E1.flock_tot["Fast"]["cool"], E1.flock_tot["Secure"]["cool"], 100 * shared / E1.flock_tot["Fast"]["cool"], 100 * shared / E1.flock_tot["Secure"]["cool"]))
    excl = ("OUTSIDE SPEC", "stage-1", "unbatched", "urandom")
    for tier, pred in (("(1) SPEC v3.4 rule (16 columns, rate 1/4, mu_s <= 4), best implementation choices", lambda l: STATUS[l].startswith("SPEC")),
                       ("(2) + level-0 rate 1/2 extension (16 columns)", lambda l: INFO[l][0] == 4 and INFO[l][1] == 4),
                       ("(3) + wider level 0 / wider folds (generator-only extensions)", lambda l: True)):
        cand = [r for r in ordered if not any(x in r[0] for x in excl) and pred(r[0])]
        best = cand[0]
        print("- Tier %s: best = **%s**: %.2f s (fastest-run), Bizook-specific rows %.2f s over the shared %.2f s; ratio to Flock Secure %.2f, Fast %.2f; median basis %.2f s (ratios %.2f / %.2f); proof bytes [E] %d." % (
            tier, best[0], best[1], best[1] - shared, shared, best[1] / E1.flock_tot["Secure"]["cool"], best[1] / E1.flock_tot["Fast"]["cool"], best[4], best[4] / E1.flock_tot["Secure"]["median"], best[4] / E1.flock_tot["Fast"]["median"], best[2]))
    names = [r["name"] for r in ALLROWS["base A: m0=16, rate 1/4, mu_s=4"]]
    ok_labels = [l for l in ALLROWS if not any(x in l for x in ("OUTSIDE SPEC", "stage-1", "unbatched", "urandom"))]
    env = 0.0; parts = []
    for n in names:
        v = min(next(r["sec"] for r in ALLROWS[l] if r["name"] == n) for l in ok_labels)
        env += v; parts.append("%s %.3f" % (n.split(' (')[0], v))
    print("- Lower envelope (each row at its own best knob among the %d evaluated configurations (SPEC rule and extensions); NOT jointly achievable): %.2f s: %s." % (len(ok_labels), env, "; ".join(parts)))
    lower = [r for r in ordered if "OUTSIDE SPEC" in r[0]]
    for r in lower: print("- (reference, outside the SPEC) %s: %.2f s" % (r[0], r[1]))

if __name__ == "__main__":
    main()
