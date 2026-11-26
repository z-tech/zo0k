"""H02 delta — independent extraction of the SPEC v3.4 profile data and exact ledger recomputation.

Usage:  python3 -I spec_extract.py <repo-root> <out-lean-file>

1. Parses evidence/G03/SPEC.md (v3.4) section 13.1 (shape table, exact-ledger table) and section 0
   (headline table) directly from the markdown text.
2. Checks the SPEC rows for internal consistency (K = B + kappa + C, m = 2^mu, rad = floor((n-K)/2),
   n0 = 2^ceil(log2 4 B0) (SM-R), levels >= 1 and W2 at n = 2^ceil(log2 4K), K2 = kappa2 + 4 + 2 sum mu,
   N1 = q + 3l + 1 <= m0 (B0 + C0), B0 = largest power of two <= ceil(N1/16), t = least t with
   (1 - rad/n)^t <= 2^-lambda_q and kappa >= t, terminal N_S <= 512, ...).
3. Recomputes Sigma kappa * 2^100 EXACTLY (fractions) from the SPEC section 8.3 profile-ledger column
   (front (4l+5)/|F|, fold (e_s(m_s/2^j) + 2)/|F|, switch (1-delta_s)^t_s + 1/|F|, gamma
   (e_{S-1}(1) + n2 + 1)/|F|, terminal max(...)), |F| = 2^128, both G-4 ledgers
   (factor 1: e = n; column union: e(w) = w n), and compares with the SPEC 10^-6 brackets.
4. Writes a Lean file with the SPEC data as literals and kernel `decide` checks against the Lean
   objects (V04All.allTable, V04.costRow, V04All.lamAll_table, V04All.bracketTable).
Stdlib only. This is a cross-check, not a proof.
"""
import re
import sys
from fractions import Fraction as Q

root, out_lean = sys.argv[1], sys.argv[2]
spec = open(root + "/evidence/G03/SPEC.md", encoding="utf-8").read()


def clog2(n):
    k = 0
    while (1 << k) < n:
        k += 1
    return k


def section(text, start_pat, end_pat):
    i = text.index(start_pat)
    j = text.index(end_pat, i + len(start_pat))
    return text[i:j]


def ints(s):
    return [int(x.replace(",", "")) for x in re.findall(r"\d[\d,]*", s)]


# ---------------------------------------------------------------- parse 13.1 shape table
s131 = section(spec, "### 13.1 Profile SM v3.4", "### 13.1b")
shape_rows = {}
for line in s131.splitlines():
    m = re.match(r"\|\s*2\^(\d+)\s*\|\s*(\d+)\s*\|(.*)\|(.*)\|\s*$", line)
    if not m:
        continue
    k, lam, levels_s, w2_s = int(m.group(1)), int(m.group(2)), m.group(3), m.group(4)
    levels_s = levels_s.replace("**", "")
    tuples = re.findall(r"\(([^()]*)\)", levels_s)
    levels = [tuple(int(v) for v in t.split(",")) for t in tuples]
    w2 = tuple(int(v) for v in re.findall(r"\(([^()]*)\)", w2_s)[0].split(","))
    if k in shape_rows:
        continue
    if all(len(l) == 9 for l in levels) and len(w2) == 5:
        shape_rows[k] = dict(lam=lam, levels=levels, w2=w2)

# ---------------------------------------------------------------- parse 13.1 exact-ledger table
ledger_rows = {}
for line in s131.splitlines():
    m = re.match(r"\|\s*2\^(\d+)\s*\|\s*\[([\d.]+),\s*([\d.]+)\]\s*\|\s*([\d.]+)\s*\|\s*\[([\d.]+),\s*([\d.]+)\]\s*\|"
                 r"\s*\**([\d.]+)\**\s*\|(.*)$", line)
    if not m:
        continue
    k = int(m.group(1))
    rest = [c.strip() for c in m.group(8).split("|") if c.strip()]
    reads, rounds, ua, oracle, proof, explicit, salts = [int(c.replace(",", "")) for c in rest[:7]]
    ledger_rows[k] = dict(f1=(m.group(2), m.group(3)), f1margin=m.group(4), cu=(m.group(5), m.group(6)),
                          cumargin=m.group(7), reads=reads, rounds=rounds, ua=ua, oracle=oracle,
                          proof=proof, explicit=explicit, salts=salts)

# ---------------------------------------------------------------- parse section 0 headline table
s0 = section(spec, "**Headline numbers: Profile SM v3.4**", "**Statement scope.**")
head_rows = {}
for line in s0.splitlines():
    m = re.match(r"\|\s*2\^(\d+)\s*\|(.*)$", line)
    if not m:
        continue
    cells = [c.strip() for c in m.group(2).split("|")]
    cells = [c for c in cells if c != ""]
    k = int(m.group(1))
    mus = [int(x) for x in cells[0].replace("*", "").split(",")]
    S, rounds, reads = int(cells[1]), int(cells[2]), int(cells[3].replace(",", ""))
    ua = int(re.findall(r"\d+", cells[4])[0])
    K2, oracle = int(cells[5]), int(cells[6].replace(",", ""))
    f1hi, cuhi = cells[7], cells[8]
    lam = int(cells[9].replace("*", ""))
    head_rows[k] = dict(mus=mus, S=S, rounds=rounds, reads=reads, ua=ua, K2=K2, oracle=oracle,
                        f1hi=f1hi, cuhi=cuhi, lam=lam)

ks = list(range(16, 25))
assert sorted(shape_rows) == ks, sorted(shape_rows)
assert sorted(ledger_rows) == ks, sorted(ledger_rows)
assert sorted(head_rows) == ks, sorted(head_rows)
print("parsed SPEC v3.4: 13.1 shape rows %s, 13.1 ledger rows %s, section-0 rows %s"
      % (sorted(shape_rows), sorted(ledger_rows), sorted(head_rows)))

FIELD = 2 ** 128


def min_t(n, rad, lam):
    if rad <= 0:
        return None
    t = 1
    while (Q(n - rad, n)) ** t > Q(1, 2 ** lam):
        t += 1
    return t


ok_all = True
results = {}
for k in ks:
    row, led, head = shape_rows[k], ledger_rows[k], head_rows[k]
    p, q = 64, 2 ** k - 64
    ell = clog2(p + q)
    N1 = q + 3 * ell + 1
    lam = row["lam"]
    errs = []
    lv = row["levels"]
    for s, (mu, m, B, kap, C, K, d, rad, t) in enumerate(lv):
        n = 2 ** d
        if m != 2 ** mu: errs.append("m != 2^mu at level %d" % s)
        if K != B + kap + C: errs.append("K != B+kappa+C at level %d" % s)
        if rad != (n - K) // 2: errs.append("rad != floor((n-K)/2) at level %d" % s)
        if not (0 < rad and 2 * rad + K <= n): errs.append("radius/domain at level %d" % s)
        if not (1 <= t <= kap <= B): errs.append("1 <= t <= kappa <= B fails at level %d" % s)
        if B & (B - 1): errs.append("B not a power of two at level %d" % s)
        if min_t(n, rad, lam) != t: errs.append("t != min_t at level %d (%s vs %s)" % (s, t, min_t(n, rad, lam)))
        if s == 0:
            if n != 2 ** clog2(4 * B): errs.append("level-0 SM-R domain")
            L = -(-N1 // 16)
            if B != 2 ** (L.bit_length() - 1): errs.append("B0 rule")
            if C != -(-max(0, N1 - 16 * B) // 16): errs.append("C0 rule")
            if mu != 4: errs.append("mu0 != 4")
            if N1 > m * (B + C): errs.append("level-0 capacity")
        else:
            pm, pB, pK = lv[s - 1][1], lv[s - 1][2], lv[s - 1][5]
            if m * B != pB: errs.append("exact body reshape at level %d" % s)
            if C != -(-(pK - pB) // m): errs.append("carried C at level %d" % s)
            if n != 2 ** clog2(4 * K): errs.append("rate-1/4 domain at level %d" % s)
            if pK <= 512: errs.append("switch although K_{s-1} <= 512 at level %d" % s)
    if lv[-1][5] > 512: errs.append("terminal N_S > 512")
    kap2, K2, d2, rad2, t2 = row["w2"]
    n2 = 2 ** d2
    sum_mu = sum(l[0] for l in lv)
    if K2 != kap2 + 4 + 2 * sum_mu: errs.append("K2 formula")
    if n2 != 2 ** clog2(4 * K2): errs.append("W2 domain")
    if rad2 != (n2 - K2) // 2: errs.append("rad2")
    if not (1 <= t2 <= kap2): errs.append("1 <= t2 <= kappa2")
    if min_t(n2, rad2, lam) != t2: errs.append("t2 != min_t")
    # section-0 agreement
    if [l[0] for l in lv] != head["mus"]: errs.append("mu_s vs section 0")
    if len(lv) != head["S"]: errs.append("S vs section 0")
    if head["K2"] != K2: errs.append("K2 vs section 0")
    if head["ua"] != lv[-1][5] or led["ua"] != lv[-1][5]: errs.append("u_a = N_S vs tables")
    if head["lam"] != lam: errs.append("lambda_q vs section 0")
    if head["rounds"] != led["rounds"] or head["reads"] != led["reads"] or head["oracle"] != led["oracle"]:
        errs.append("section 0 vs 13.1 ledger table (rounds/reads/oracle)")
    # interface counters recomputed from the SPEC shape (InterfacesRev2 formulas, written out here)
    S = len(lv)
    rounds = ell + 5 + sum_mu + S
    NS = lv[-1][5]
    reads = 3 * ell + 3 + 2 * sum_mu + sum(l[1] * l[8] for l in lv) + 1 + NS + K2 + lv[-1][8] + 2 * t2
    oracle = lv[0][1] * 2 ** lv[0][6] + n2 + sum(2 ** l[6] * l[1] for l in lv[1:]) + 2 ** lv[-1][6] + n2
    explicit = 3 * ell + 3 + 2 * sum_mu + 1 + NS + K2
    if rounds != led["rounds"]: errs.append("rounds recomputed %d vs SPEC %d" % (rounds, led["rounds"]))
    if reads != led["reads"]: errs.append("reads recomputed %d vs SPEC %d" % (reads, led["reads"]))
    if oracle != led["oracle"]: errs.append("oracle recomputed %d vs SPEC %d" % (oracle, led["oracle"]))
    if explicit != led["explicit"]: errs.append("explicit recomputed %d vs SPEC %d" % (explicit, led["explicit"]))
    if oracle + explicit != led["proof"]: errs.append("proof cells = oracle + explicit")
    # exact ledger from SPEC 8.3 profile column
    def total(colunion):
        tot = Q(4 * ell + 5, FIELD)
        for s, (mu, m, B, kap, C, K, d, rad, t) in enumerate(lv):
            n = 2 ** d
            for j in range(1, mu + 1):
                e = (m // 2 ** j) * n if colunion else n
                tot += Q(e + 2, FIELD)
            if s < S - 1:
                tot += Q(n - rad, n) ** t + Q(1, FIELD)
        nl, radl, tl = 2 ** lv[-1][6], lv[-1][7], lv[-1][8]
        tot += Q(nl + n2 + 1, FIELD)        # gamma: e_{S-1}(1) = n_{S-1} in both modes (width 1)
        tot += max(Q(nl - radl, nl) ** tl, Q(n2 - rad2, n2) ** t2)
        return tot
    f1, cu = total(False) * 2 ** 100, total(True) * 2 ** 100

    def bracket(x):
        lo = (x * 10 ** 6).numerator // (x * 10 ** 6).denominator
        return lo
    f1lo, culo = bracket(f1), bracket(cu)
    spec_f1lo = int(round(float(led["f1"][0]) * 10 ** 6))
    spec_culo = int(round(float(led["cu"][0]) * 10 ** 6))
    if f1lo != spec_f1lo: errs.append("factor-1 bracket %d vs SPEC %d" % (f1lo, spec_f1lo))
    if culo != spec_culo: errs.append("column-union bracket %d vs SPEC %d" % (culo, spec_culo))
    if not (f1 < 1 and cu < 1): errs.append("budget 2^-100 fails")
    if not f1 <= cu: errs.append("column union below factor 1")
    import math
    m1 = -math.log2(f1)
    m2 = -math.log2(cu)
    results[k] = dict(f1lo=f1lo, culo=culo, rounds=rounds, reads=reads, oracle=oracle, explicit=explicit)
    print("k=%d lam=%d S=%d mus=%s rounds=%d reads=%d oracle=%d explicit=%d N_S=%d K2=%d | sum*2^100: f1 %.6f "
          "(margin %.3f bits) cu %.6f (margin %.3f bits) | SPEC f1 [%s,%s] cu [%s,%s] | %s"
          % (k, lam, S, [l[0] for l in lv], rounds, reads, oracle, explicit, NS, K2, float(f1), m1, float(cu), m2,
             led["f1"][0], led["f1"][1], led["cu"][0], led["cu"][1], "OK" if not errs else "ERRORS: %s" % errs))
    ok_all &= not errs

print("ALL SPEC v3.4 ROWS INTERNALLY CONSISTENT AND LEDGERS REPRODUCED: %s" % ok_all)

# ---------------------------------------------------------------- Lean file with SPEC literals
def lean_level(l):
    return "[%s]" % ", ".join(str(v) for v in l)


rows_lean = ",\n   ".join(
    "(%d, [%s], [%s])" % (k, ", ".join(lean_level(l) for l in shape_rows[k]["levels"]),
                          ", ".join(str(v) for v in shape_rows[k]["w2"])) for k in ks)
cost_lean = ",\n   ".join(
    "[%d, %d, %d, %d, %d, %d, %d]" % (head_rows[k]["S"], ledger_rows[k]["rounds"], ledger_rows[k]["reads"],
                                      ledger_rows[k]["oracle"], ledger_rows[k]["proof"], ledger_rows[k]["ua"],
                                      head_rows[k]["K2"]) for k in ks)
lam_lean = ", ".join("some %d" % shape_rows[k]["lam"] for k in ks)
br_lean = ", ".join("(%d, %d, %d)" % (k, int(round(float(ledger_rows[k]["f1"][0]) * 10 ** 6)),
                                      int(round(float(ledger_rows[k]["cu"][0]) * 10 ** 6))) for k in ks)
term_lean = ", ".join("(%d, %d, %d)" % (k, shape_rows[k]["levels"][-1][5],
                                        shape_rows[k]["levels"][-1][2]) for k in ks)

lean = '''import Bizook

/-!
# H02 delta — the Lean profile data against the SPEC v3.4 TEXT (generated by `spec_extract.py`)

Every literal below was parsed mechanically from `evidence/G03/SPEC.md` (v3.4) §13.1 / §0 by
`evidence/H02/delta/spec_extract.py`, NOT copied from the worker's Lean. The checks are kernel
`decide` evaluations against the Lean objects the headline uses.
Run: `lake env lean <repo>/evidence/H02/delta/SpecCheck.lean`
-/

open Bizook.Bsm2 G06R2

namespace H02DeltaSpec
open Bizook.Capstone

/-- SPEC v3.4 §13.1 rows: `(k, [levels (μ, m, B, κ, C, K, d, rad, t)], W2 (κ2, K2, d2, rad2, t2))` -/
def specShapes : List (ℕ × List (List ℕ) × List ℕ) :=
  [%(rows)s]

/-- the same tuple read off a Lean `LevelShape` (`d = log₂ n`) -/
def lvTuple (l : LevelShape) : List ℕ :=
  [l.μ, l.m, l.body, l.κ, l.carried, l.K, Nat.log 2 l.n, l.rad, l.t]

/-- the `W2` tuple of a Lean `Shape` -/
def auxTuple (sh : Shape) : List ℕ := [sh.aux.κ2, sh.K2, Nat.log 2 sh.aux.n2, sh.aux.rad2, sh.aux.t2]

/-- every block length is exactly `2^d` (so `d = log₂ n` loses nothing) -/
def pow2OK (sh : Shape) : Bool :=
  sh.levels.all (fun l => (l.n : ℕ) == 2 ^ Nat.log 2 l.n) && ((sh.aux.n2 : ℕ) == 2 ^ Nat.log 2 sh.aux.n2)

/-- **the nine Lean shapes ARE the SPEC v3.4 §13.1 rows** (all 9 entries per level, W2) -/
theorem allTable_eq_spec :
    V04All.allExps.map (fun k => (k, (V04All.allTable k).levels.map lvTuple, auxTuple (V04All.allTable k))) =
      specShapes := by decide +kernel

theorem allTable_pow2 : V04All.allExps.all (fun k => pow2OK (V04All.allTable k)) = true := by decide +kernel

attribute [local instance] Bizook.Capstone.V04All.instDecidableEqField128

/-- … and the headline bundle's shape is that table entry, for every k in [16, 24] and both modes -/
theorem rsParamsAll_shape_spec (mode : G4Mode) (k : ℕ) (h16 : 16 ≤ k) (h24 : k ≤ 24) :
    (V04All.rsParamsAll mode k h16 h24).shape = V04All.allTable k := rfl

/-- SPEC §0 / §13.1 cost rows `[S, rounds, reads, oracle cells, proof cells, N_S, K2]` -/
def specCosts : List (List ℕ) :=
  [%(costs)s]

/-- **the interface cost counters at the nine Lean shapes equal the SPEC v3.4 rows** -/
theorem costs_eq_spec :
    V04All.allExps.map (fun k => V04.costRow k (V04All.allTable k)) = specCosts := by decide +kernel

/-- SPEC §13.1 `λ_q` column -/
def specLams : List (Option ℕ) := [%(lams)s]

/-- the rule's selected `λ_q` (kernel theorem `V04All.lamAll_table`) equals the SPEC column -/
theorem lams_eq_spec : V04All.allExps.map (fun k => V04All.lamAll 64 (2 ^ k - 64)) = specLams := by
  rw [V04All.lamAll_table]; rfl

/-- SPEC §13.1 lower ends of the exact `10^-6` brackets `(k, factor 1, column union)` -/
def specBrackets : List (ℕ × ℕ × ℕ) := [%(br)s]

/-- the worker's `bracketTable` (whose brackets `ledger_bracketsAll` proves in the kernel) IS the
SPEC column -/
theorem brackets_eq_spec : V04All.bracketTable = specBrackets := rfl

/-- terminal accounting per size: `(k, N_S = u_a, last body)` from the SPEC rows -/
def specTerminal : List (ℕ × ℕ × ℕ) := [%(term)s]

theorem terminal_eq_spec :
    V04All.allExps.map (fun k => (k, (V04All.allTable k).NS, (V04All.allTable k).last.body)) = specTerminal := by
  decide +kernel

end H02DeltaSpec

#print axioms H02DeltaSpec.allTable_eq_spec
#print axioms H02DeltaSpec.allTable_pow2
#print axioms H02DeltaSpec.costs_eq_spec
#print axioms H02DeltaSpec.lams_eq_spec
#print axioms H02DeltaSpec.brackets_eq_spec
#print axioms H02DeltaSpec.terminal_eq_spec
''' % dict(rows=rows_lean, costs=cost_lean, lams=lam_lean, br=br_lean, term=term_lean)
open(out_lean, "w", encoding="utf-8").write(lean)
print("wrote", out_lean)
