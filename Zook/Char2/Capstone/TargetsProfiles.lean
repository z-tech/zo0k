import Zook.Char2.Capstone.TargetsRev2
import Zook.Char2.Capstone.Field

/-!
# G06 DRAFT — profile data (V04 / H04 premises) against Interfaces rev 2

Profiles are DATA (`Shape` values); the domain-size rule is NOT hard-coded. Included:
* `smr*`  — SPEC v3.3 / user decision SM-R (level-0 domain sized by the UNPADDED body `B_0`),
  stage tables copied from `the design notes` PART SM (factor-1 rows, and the
  2^24 fallback row, which differs);
* `v32_20` — the archived v3.2 rule (rate ≤ 1/4 including pads) at 2^20, for comparison.
Radii are `rad = ⌊(n − K)/2⌋` (relUDR, Q2). `κ2 = K2 − 4 − 2Σμ − S` (one `µ̃` cell per level, spec
§3.3); the `W2` parameters
`(κ2, rad2, t2)` are the V04 SM-R rule's output for it.

Checked here by `decide` (kernel): code-free `ShapeAdm`, RS clauses `RSLevel 128`/`RSAux 128`,
Q4 readings (A) pass and (C) fail (Q4 stays a PARAMETER), round counts and read counts equal to
SPEC/g03_params. The budget `closedForm ≤ 2^-100` is EVALUATED (`#eval`, exact rationals; not a
kernel proof — that is V04's task). An `RSParams Field128` inhabitant shows the GF(2^128)
corollary's premises are non-vacuous.

Rev 3 (REVIEW D4): the SM-R rule has admissible shapes at `p = 64` ONLY for `N = 2^16, 2^19, 2^20,
2^23, 2^24` (`the design notes`); `smr19`/`smr23` are added (from the
SPEC generator `g03_params.sm_budgeted`, identical in both G-4 modes) and the exhibited tables
`smrProfile`/`smrProfileFb` feed the V04 card `RS.V04profile`. -/

open Zook.Char2.Bsm2 G06R2

namespace G06R2.Profiles

def lv (μ B κ C : ℕ) (n : ℕ+) (rad t : ℕ) : LevelShape :=
  { μ := μ, body := B, κ := κ, carried := C, n := n, rad := rad, t := t }

/-- SM-R, N = 2^16, factor 1 -/
def smr16 : Shape where
  levels := [lv 4 4096 152 0 16384 6068 152, lv 4 256 137 10 2048 822 137]
  aux := { κ2 := 135, n2 := 1024, rad2 := 433, t2 := 128 }
/-- SM-R, N = 2^20, factor 1 (identical under the fallback) -/
def smr20 : Shape where
  levels := [lv 4 65536 151 0 262144 98228 151, lv 4 4096 124 10 32768 14269 124,
             lv 4 256 138 9 2048 822 138]
  aux := { κ2 := 151, n2 := 1024, rad2 := 421, t2 := 134 }
/-- SM-R, N = 2^24, factor 1 -/
def smr24 : Shape where
  levels := [lv 4 1048576 151 1 4194304 1572788 151, lv 4 65536 123 10 524288 229309 123,
             lv 4 4096 124 9 32768 14269 124, lv 4 256 138 9 2048 822 138]
  aux := { κ2 := 132, n2 := 1024, rad2 := 426, t2 := 132 }
/-- SM-R, N = 2^24, column-factor FALLBACK (different shape: the profile depends on G-4) -/
def smr24fb : Shape where
  levels := [lv 4 1048576 152 1 4194304 1572787 152, lv 4 65536 125 10 524288 229308 125,
             lv 4 4096 125 9 32768 14269 125, lv 4 256 140 9 2048 821 140]
  aux := { κ2 := 134, n2 := 1024, rad2 := 425, t2 := 134 }
/-- SM-R, N = 2^19, factor 1 and fallback (rev 3: `sm_budgeted`, λ_q = 102; D4 exhibited size) -/
def smr19 : Shape where
  levels := [lv 4 32768 151 0 131072 49076 151, lv 4 2048 125 10 16384 7100 125,
             lv 4 128 125 9 2048 893 124]
  aux := { κ2 := 151, n2 := 1024, rad2 := 421, t2 := 134 }
/-- SM-R, N = 2^23, factor 1 and fallback (rev 3: `sm_budgeted`, λ_q = 102; D4 exhibited size) -/
def smr23 : Shape where
  levels := [lv 4 524288 151 1 2097152 786356 151, lv 4 32768 123 10 262144 114621 123,
             lv 4 2048 125 9 16384 7101 125, lv 4 128 125 9 2048 893 124]
  aux := { κ2 := 132, n2 := 1024, rad2 := 426, t2 := 132 }
/-- archived v3.2 rule (rate ≤ 1/4 including pads at level 0), N = 2^20 -/
def v32_20 : Shape where
  levels := [lv 4 65536 123 0 524288 229314 123, lv 4 4096 124 8 32768 14270 124,
             lv 4 256 138 9 2048 822 138]
  aux := { κ2 := 147, n2 := 1024, rad2 := 423, t2 := 133 }

/-! ### code-free admissibility (`N1 = q + 3ℓ + 1`, `p = 64`) and RS clauses -/
theorem smr16_adm : ShapeAdm 65521 smr16 := by decide
theorem smr20_adm : ShapeAdm 1048573 smr20 := by decide
theorem smr24_adm : ShapeAdm 16777225 smr24 := by decide
theorem smr24fb_adm : ShapeAdm 16777225 smr24fb := by decide
theorem v32_20_adm : ShapeAdm 1048573 v32_20 := by decide

theorem smr16_rs : (∀ l ∈ smr16.levels, RSLevel 128 l) ∧ RSAux 128 smr16 := by decide
theorem smr20_rs : (∀ l ∈ smr20.levels, RSLevel 128 l) ∧ RSAux 128 smr20 := by decide
theorem smr24_rs : (∀ l ∈ smr24.levels, RSLevel 128 l) ∧ RSAux 128 smr24 := by decide
theorem smr24fb_rs : (∀ l ∈ smr24fb.levels, RSLevel 128 l) ∧ RSAux 128 smr24fb := by decide
theorem v32_20_rs : (∀ l ∈ v32_20.levels, RSLevel 128 l) ∧ RSAux 128 v32_20 := by decide

/-! ### rev 3 (REVIEW D4): the two further exhibited SM-R sizes 2^19, 2^23 and the profile tables
consumed by `RS.V04profile` (indexed by the exponent `k`, `N = 2^k`, `p = 64`) -/
example : ShapeAdm 524282 smr19 := by decide
example : ShapeAdm 8388614 smr23 := by decide
example : (∀ l ∈ smr19.levels, RSLevel 128 l) ∧ RSAux 128 smr19 := by decide
example : (∀ l ∈ smr23.levels, RSLevel 128 l) ∧ RSAux 128 smr23 := by decide
example : TerminalOK {} smr19 := by decide
example : TerminalOK {} smr23 := by decide

/-- exhibited SM-R profile table, factor 1 (`k ∈ RS.smrExps`; `smr16` elsewhere as filler) -/
def smrProfile : ℕ → Shape
  | 19 => smr19
  | 20 => smr20
  | 23 => smr23
  | 24 => smr24
  | _ => smr16
/-- exhibited SM-R profile table, column-union FALLBACK (differs from factor 1 only at 2^24) -/
def smrProfileFb : ℕ → Shape
  | 24 => smr24fb
  | k => smrProfile k

/-! ### Q4 stays a parameter: reading (A) passes 512, reading (C) `u_a + u2` fails 512 -/
theorem smr20_termA : TerminalOK {} smr20 := by decide
theorem smr20_termC_fails : ¬ TerminalOK { reading := .uaPlusU2 } smr20 := by decide
theorem smr24_termA : TerminalOK {} smr24 := by decide

/-! ### rounds `ℓ + 5 + Σμ + 2S` and distinct reads equal SPEC / g03_params -/
theorem smr16_rounds : (schedule 16 smr16).length = 33 := by decide
theorem smr20_rounds : (schedule 20 smr20).length = 43 := by decide
theorem smr24_rounds : (schedule 24 smr24).length = 53 := by decide
theorem smr16_reads : readBound 16 smr16 = 5647 := by decide
theorem smr20_reads : readBound 20 smr20 = 7690 := by decide
theorem smr24_reads : readBound 24 smr24 = 9665 := by decide
theorem smr24fb_reads : readBound 24 smr24fb = 9771 := by decide
theorem v32_20_reads : readBound 20 v32_20 = 7236 := by decide
/-- the G06 index formulas land on the frozen kinds at a real profile -/
example : roundKind 20 smr20 (foldIdx 20 smr20 2 4) = .fold 2 4 := by decide
example : roundKind 20 smr20 (switchIdx 20 smr20 1) = .switch 1 (2048 * 16) 124 32768 := by decide
example : roundKind 20 smr20 (termIdx 20 smr20) = .terminal (403 + 182) 138 2048 134 1024 := by decide

/-! ### `ℓ` at the profile sizes -/
theorem ell_16 : ell 64 (2 ^ 16 - 64) = 16 := by
  unfold ell; rw [show 64 + (2 ^ 16 - 64) = 2 ^ 16 by norm_num]; exact Nat.clog_pow 2 16 (by norm_num)
theorem ell_20 : ell 64 (2 ^ 20 - 64) = 20 := by
  unfold ell; rw [show 64 + (2 ^ 20 - 64) = 2 ^ 20 by norm_num]; exact Nat.clog_pow 2 20 (by norm_num)
theorem ell_24 : ell 64 (2 ^ 24 - 64) = 24 := by
  unfold ell; rw [show 64 + (2 ^ 24 - 64) = 2 ^ 24 by norm_num]; exact Nat.clog_pow 2 24 (by norm_num)
theorem N1_20 : N1 64 (2 ^ 20 - 64) = 1048573 := by rw [N1, ell_20]; norm_num

/-! ### budget: exact closed form (EVALUATED, not kernel-proved; V04 owns the proof) -/
/-- `log₂` of a huge natural, via its top 53 bits (display only) -/
def log2Nat (n : ℕ) : Float :=
  let k := Nat.log2 n
  if k < 60 then Float.log2 n.toFloat else (k - 52 : ℕ).toFloat + Float.log2 (n >>> (k - 52)).toFloat
def log2Q (x : ℚ) : Float := log2Nat x.num.natAbs - log2Nat x.den
def cf1 (sh : Shape) (ℓ : ℕ) : ℚ := V03.closedForm (caOf .factor1) sh.aux.n2 sh ℓ (2 ^ 128)
def cfb (sh : Shape) (ℓ : ℕ) : ℚ := V03.closedForm (caOf .columnUnion) sh.aux.n2 sh ℓ (2 ^ 128)

#eval (decide (cf1 smr16 16 ≤ 1 / 2 ^ 100), decide (cf1 smr20 20 ≤ 1 / 2 ^ 100),
  decide (cf1 smr24 24 ≤ 1 / 2 ^ 100), decide (cfb smr24fb 24 ≤ 1 / 2 ^ 100),
  decide (cf1 v32_20 20 ≤ 1 / 2 ^ 100))
#eval (log2Q (cf1 smr16 16), log2Q (cf1 smr20 20), log2Q (cf1 smr24 24), log2Q (cfb smr24fb 24),
  log2Q (cf1 v32_20 20), log2Q (cfb smr24 24), log2Q (cfb smr16 16), log2Q (cfb smr20 20))
-- rev 3: the budget at every exhibited size, both G-4 modes (EVALUATED; V04profile proves it)
#eval RS.smrExps.map fun k =>
  (k, decide (cf1 (smrProfile k) (ell 64 (2 ^ k - 64)) ≤ 1 / 2 ^ 100),
    decide (cfb (smrProfileFb k) (ell 64 (2 ^ k - 64)) ≤ 1 / 2 ^ 100),
    log2Q (cf1 (smrProfile k) (ell 64 (2 ^ k - 64))), log2Q (cfb (smrProfileFb k) (ell 64 (2 ^ k - 64))))

/-! ### the GF(2^128) corollary's premises are inhabited (RS parameters at SM-R 2^20) -/
open Zook.Char2.Capstone

noncomputable local instance : DecidableEq Field128 := Classical.decEq _

noncomputable def gf128Basis : Module.Basis (Fin 128) (ZMod 2) Field128 :=
  Module.finBasisOfFinrankEq (ZMod 2) Field128 field128_finrank

noncomputable def gf128Field : FieldShape Field128 where
  e := 128
  card_eq := field128_fintype_card
  β := fun i => if h : i < 128 then gf128Basis ⟨i, h⟩ else 0

theorem gf128_betaIndependent : BetaIndependent gf128Field.e gf128Field.β := by
  show ∀ s : Finset (Fin 128), s.Nonempty → ∑ i ∈ s, gf128Field.β i ≠ 0
  intro s hs hsum
  have hli := (linearIndependent_iff'.mp gf128Basis.linearIndependent) s (fun _ => (1 : ZMod 2))
  obtain ⟨i, hi⟩ := hs
  have hβ : ∀ j : Fin 128, gf128Field.β (j : ℕ) = gf128Basis j := fun j => by simp [gf128Field]
  have key : ∑ j ∈ s, (1 : ZMod 2) • gf128Basis j = 0 := by
    simp only [one_smul]
    rw [← hsum]
    exact Finset.sum_congr rfl (fun j _ => (hβ j).symm)
  exact one_ne_zero (hli key i hi)

noncomputable def rsParams20 : RSParams Field128 64 (2 ^ 20 - 64) where
  field := gf128Field
  shape := smr20
  adm := ⟨by norm_num, by rw [N1_20]; exact smr20_adm⟩
  rsLevels := smr20_rs.1
  rsAux := smr20_rs.2
  basisIndep := gf128_betaIndependent
  terminalOK := smr20_termA
  knowledgeBudget := 1 / 2 ^ 100

/-- the H04 premise bundle at SM-R 2^20: `RSParams`, `N ≤ 2^24`, budget `2^-100` -/
example : 64 + (2 ^ 20 - 64) ≤ 2 ^ 24 ∧ rsParams20.knowledgeBudget = 1 / 2 ^ 100 :=
  ⟨by norm_num, rfl⟩
example : Prop := RS.V04shape .factor1 {} 64 (2 ^ 20 - 64) smr20
/-- rev 3: the V04 card at the exhibited sizes (factor 1 and fallback tables) -/
example : Prop := RS.V04profile .factor1 {} smrProfile
example : Prop := RS.V04profile .columnUnion {} smrProfileFb
/-- type check only: the `rule` slot of `admissibleN` is the Lean encoding of the SPEC SM-R rule
(producer V04); the table lookup below is a placeholder, NOT that rule -/
example : Prop := RS.admissibleN (fun _ q => smrProfile (Nat.log 2 (64 + q))) RS.smrExps
/-- rev 3 (D1): H04 takes slot FAMILIES over `RSParams` (placeholder slots here), no free model -/
example : Prop := H04.Target .factor1 (fun _ _ _ _ _ _ _ _ => 0) (fun _ _ _ _ => .done true)
  (fun _ _ => none) (fun _ _ _ _ _ _ => true) (fun _ _ _ _ _ => fun _ _ => 0) (fun _ _ _ y => y)

end G06R2.Profiles

#print axioms G06R2.Profiles.smr24_adm
#print axioms G06R2.Profiles.smr24_rs
#print axioms G06R2.Profiles.smr24fb_reads
#print axioms G06R2.Profiles.rsParams20
