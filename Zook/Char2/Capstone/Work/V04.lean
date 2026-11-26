import Zook.Char2.Capstone.Work.V03
import Zook.Char2.Capstone.Work.V01

/-!
# V04 — useful parameter profiles over GF(2^128) and their costs

Task V04 ("Instantiate useful parameter profiles and report costs"), against the FROZEN
`Zook.Char2/Capstone/TargetsRev2.lean` rev 7 (namespace `G06R2.RS`) and the frozen profile data
`Zook.Char2/Capstone/TargetsProfiles.lean` (namespace `G06R2.Profiles`):

```
def V04shape mode acct p q sh := ShapeAdm (N1 p q) sh ∧ (∀ l ∈ sh.levels, RSLevel 128 l) ∧ RSAux 128 sh ∧
  TerminalOK acct sh ∧ V03.closedForm (caOf mode) sh.aux.n2 sh (ell p q) (2^128) ≤ 1/2^100
def smrExps : List ℕ := [16, 19, 20, 23, 24]
def RSAdmissible p q sh := ShapeAdm (N1 p q) sh ∧ (∀ l ∈ sh.levels, RSLevel 128 l) ∧ RSAux 128 sh
def admissibleN rule exps := ∀ k, 6 ≤ k → k ≤ 24 →
  (RSAdmissible 64 (2^k − 64) (rule 64 (2^k − 64)) ↔ k ∈ exps)
def V04profile mode acct prof := ∀ k ∈ smrExps, V04shape mode acct 64 (2^k − 64) (prof k)
```

`RS.V04general` is NOT a released card (REVIEW D4: refuted for the SM-R rule) and is not claimed;
its NEGATION for the Lean SM-R rule is proved here (`not_v04general`, both modes, every accounting).

Delivered (namespace `Zook.Char2.Capstone.V04`):

1. **The SPEC v3.3 §2.2 Q4/SM-R rule as a Lean function** (§1–§2; the `rule` slot of
   `RS.admissibleN`, whose producer is V04): `smrAt λ p q` is the LAY-DP + SM-R generator at a fixed
   query parameter `λ_q` (a line-by-line transcription of `g03_params.sm_profile(rule="dp",
   smr=True, mu=4, Tmax=512, rate_inv=4)`), and `smrRule mode p q` selects, as SPEC §13 does, the
   least `λ_q ∈ [101, 129]` whose shape is RS-admissible with `Σκ ≤ 2^-100` under the ledger of the
   G-4 mode `mode` (default `λ_q = 101` when there is none). The query count
   `t = min {t ≥ 1 : (1 − rad/n)^t ≤ 2^-λ}` is computed by an exponential + binary search whose
   output is PROVED to be that least `t` (`minT_spec`, `TOK_iff`); it is not a fuel artefact
   anywhere in the evaluated range (`MarkerFree`).
2. **The exhibited tables ARE the rule's output** (§3): `smrRule .factor1 64 (2^k − 64) =
   smrProfile k` and `smrRule .columnUnion 64 (2^k − 64) = smrProfileFb k` for every
   `k ∈ smrExps` (kernel), with `λ_q` = 101/102/102/102/102 (factor 1) and 101/102/102/102/103
   (fallback).
3. **`RS.admissibleN (smrRule mode) RS.smrExps` for both G-4 modes** (§4). Stronger, the whole
   grid `6 ≤ k ≤ 24` × `λ_q ∈ [101, 129]` (`grid`): at every other `N = 2^k` NO `λ_q` gives an
   RS-admissible SM-R shape (`noShape`); the fixed-`λ_q` form of the REVIEW D4 sweep
   `RS.admissibleN (smrAt λ) RS.smrExps` holds exactly for `λ_q ∈ [101, 104]`
   (`admissibleN_smrAt`), while for `λ_q ∈ [105, 129]` the set is `{2^16, 2^20, 2^24}`
   (`admissibleN_smrAt_high`, `not_admissibleN_smrAt_high`).
4. **`RS.V04profile` at the exhibited profiles, both modes** (§5): `v04profile_factor1 :
   RS.V04profile .factor1 {} Profiles.smrProfile`, `v04profile_columnUnion :
   RS.V04profile .columnUnion {} Profiles.smrProfileFb` (default Q4 reading (A), bound 512); the
   characterisation `v04profile_iff_terminal` for EVERY accounting `acct`; reading (B) passes,
   reading (C) FAILS (at 2^16, 2^20, 2^24; it passes at 2^19, 2^23). Cross-mode facts: the fallback
   table also passes the factor-1 ledger; the factor-1 table fails the fallback ledger (2^24).
5. **No unresolved numeric premise at the exhibited profiles** (§6): `Adm`, `RSAdmissible`, RS
   parameter bundles `rsParams mode k : RSParams Field128 64 (2^k − 64)` (shape = the table,
   budget `2^-100`, default Q4) and H04's numeric premise `V03.budgetHyp (caOf mode) n2 P.toParams`
   for them and for EVERY `RSParams` with that shape over a field with `|F| ≥ 2^128`.
6. **Cost table from the interface counters** (§7): rounds `roundsOf`, field-cell reads
   `readBound` (= the actual verifier's distinct-read total bound, V01), oracle cells
   `oracleCells`, total proof cells `Σ_r len r`, terminal `N_S`, `K2`, and the exact ledger
   `Σκ · 2^100` bracketed to 10^-3; all equal SPEC v3.3 §0/§13 and B01 §0/§4.

NOT claimed: any `N` other than `2^k`, `k ∈ smrExps`, at `p = 64` for `V04profile`; any `p ≠ 64`
or non-power-of-two `N` for `admissibleN` (only `N = 2^k`, `6 ≤ k ≤ 24`, `p = 64` as frozen);
`RS.V04general`; any other profile rule; Q4 reading (C); compiled (Merkle/Fiat–Shamir) security,
bytes or measured time; prover/verifier operation counts (B01 paper / E01–E04).

No `sorry`, no `axiom`, no `native_decide` (`decide +kernel` over exact naturals/rationals only).
-/

set_option linter.unusedSectionVars false

open IOPContract
open Zook.Char2.Bsm2
open G06R2
open scoped BigOperators

namespace Zook.Char2.Capstone.V04

/-! ## 1. The query-count search `t = min {t ≥ 1 : (1 − rad/n)^t ≤ 2^-λ}` (proved correct) -/

section Search

/-- the SPEC query-count predicate in ℕ form: `(n − rad)^t · 2^λ ≤ n^t`, i.e.
`(1 − rad/n)^t ≤ 2^-λ` (`TOK_iff`); `g03_params.min_t` loops while it FAILS -/
def TOK (n rad lam t : ℕ) : Prop := (n - rad) ^ t * 2 ^ lam ≤ n ^ t

instance (n rad lam t : ℕ) : Decidable (TOK n rad lam t) := Nat.decLe _ _

/-- binary phase on `(lo, hi]` -/
def binSearch (n rad lam : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, hi => hi
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      if TOK n rad lam ((lo + hi) / 2) then binSearch n rad lam f lo ((lo + hi) / 2)
      else binSearch n rad lam f ((lo + hi) / 2) hi
    else hi

/-- exponential phase `hi = 1, 2, 4, …` (`0` = not found within the fuel) -/
def expSearch (n rad lam : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | f + 1, lo, hi =>
    if TOK n rad lam hi then binSearch n rad lam 64 lo hi else expSearch n rad lam f hi (2 * hi)

/-- **the query count** `t(n, rad, λ)`: the least `t ≥ 1` with `(1 − rad/n)^t ≤ 2^-λ`
(`minT_spec`). `0` is the "no such `t`" value: `rad = 0` (`δ = 0`, where `g03_params.min_t` does
not terminate) or not found below `2^64`. -/
def minT (n rad lam : ℕ) : ℕ := if rad = 0 then 0 else expSearch n rad lam 64 0 1

theorem TOK_succ {n rad lam t : ℕ} (h : TOK n rad lam t) : TOK n rad lam (t + 1) := by
  unfold TOK at *
  calc (n - rad) ^ (t + 1) * 2 ^ lam = (n - rad) * ((n - rad) ^ t * 2 ^ lam) := by ring
    _ ≤ (n - rad) * n ^ t := Nat.mul_le_mul_left _ h
    _ ≤ n * n ^ t := Nat.mul_le_mul_right _ (Nat.sub_le n rad)
    _ = n ^ (t + 1) := by ring

/-- `TOK` is monotone in `t` -/
theorem TOK_mono {n rad lam t t' : ℕ} (h : TOK n rad lam t) (ht : t ≤ t') : TOK n rad lam t' := by
  induction ht with
  | refl => exact h
  | step _ ih => exact TOK_succ ih

/-- `TOK` is the SPEC's rational condition `(1 − δ)^t ≤ 2^-λ`, `δ = rad/n` -/
theorem TOK_iff {n rad lam t : ℕ} (hn : 0 < n) (hr : rad ≤ n) :
    TOK n rad lam t ↔ (1 - (rad : ℚ) / n) ^ t ≤ 1 / 2 ^ lam := by
  rw [V03.one_sub_div_eq n rad hn hr, div_pow, div_le_div_iff₀ (by positivity) (by positivity),
    one_mul]
  unfold TOK
  exact_mod_cast Iff.rfl

theorem binSearch_spec (n rad lam : ℕ) : ∀ (f lo hi : ℕ),
    (∀ t, 1 ≤ t → t ≤ lo → ¬ TOK n rad lam t) → TOK n rad lam hi → lo < hi → hi - lo ≤ 2 ^ f →
    lo < binSearch n rad lam f lo hi ∧ TOK n rad lam (binSearch n rad lam f lo hi) ∧
      ∀ t, 1 ≤ t → t < binSearch n rad lam f lo hi → ¬ TOK n rad lam t
  | 0, lo, hi, hlo, hhi, hlt, hf => by
    simp only [binSearch]
    rw [pow_zero] at hf
    exact ⟨hlt, hhi, fun t h1 ht => hlo t h1 (by omega)⟩
  | f + 1, lo, hi, hlo, hhi, hlt, hf => by
    rw [pow_succ] at hf
    simp only [binSearch]
    split_ifs with h1 h2
    · exact binSearch_spec n rad lam f lo ((lo + hi) / 2) hlo h2 (by omega) (by omega)
    · obtain ⟨a, b, c⟩ := binSearch_spec n rad lam f ((lo + hi) / 2) hi
        (fun t ht1 ht2 hT => h2 (TOK_mono hT ht2)) hhi (by omega) (by omega)
      exact ⟨by omega, b, c⟩
    · exact ⟨hlt, hhi, fun t ht1 ht2 => hlo t ht1 (by omega)⟩

theorem expSearch_spec (n rad lam : ℕ) : ∀ (f lo hi : ℕ),
    (∀ t, 1 ≤ t → t ≤ lo → ¬ TOK n rad lam t) → lo < hi → hi * 2 ^ f ≤ 2 ^ 64 →
    expSearch n rad lam f lo hi ≠ 0 →
    1 ≤ expSearch n rad lam f lo hi ∧ TOK n rad lam (expSearch n rad lam f lo hi) ∧
      ∀ t, 1 ≤ t → t < expSearch n rad lam f lo hi → ¬ TOK n rad lam t
  | 0, _, _, _, _, _, hne => by simp [expSearch] at hne
  | f + 1, lo, hi, hlo, hlt, hb, hne => by
    simp only [expSearch] at hne ⊢
    split_ifs at hne ⊢ with h
    · have hhi : hi ≤ 2 ^ 64 :=
        le_trans (Nat.le_mul_of_pos_right hi (Nat.two_pow_pos _)) hb
      obtain ⟨a, b, c⟩ := binSearch_spec n rad lam 64 lo hi hlo h hlt (by omega)
      exact ⟨by omega, b, c⟩
    · have hb' : 2 * hi * 2 ^ f ≤ 2 ^ 64 := by
        calc 2 * hi * 2 ^ f = hi * 2 ^ (f + 1) := by ring
          _ ≤ 2 ^ 64 := hb
      refine expSearch_spec n rad lam f hi (2 * hi) ?_ (by omega) hb' hne
      intro t ht1 ht2 hT
      exact h (TOK_mono hT ht2)

/-- **`minT` is the least `t ≥ 1` with `(1 − rad/n)^t ≤ 2^-λ`** whenever it is not `0` -/
theorem minT_spec {n rad lam : ℕ} (h : minT n rad lam ≠ 0) :
    1 ≤ minT n rad lam ∧ TOK n rad lam (minT n rad lam) ∧
      ∀ t, 1 ≤ t → t < minT n rad lam → ¬ TOK n rad lam t := by
  unfold minT at h ⊢
  split_ifs at h ⊢ with hr
  · exact absurd rfl h
  · exact expSearch_spec n rad lam 64 0 1 (fun t h1 h2 => absurd h2 (by omega)) (by omega)
      (by norm_num) h

end Search

/-! ## 2. The SPEC v3.3 §2.2 Q4 rule (LAY-DP, SM-R at level 0) as a Lean function

Transcription of SPEC v3.3 §2.2 "Q4 rule for LAY-DP" + §13 ("least `λ_q ≥ 101` with
`Σκ ≤ 2^-100` under the row's ledger, stop at `K_s ≤ 512`") and of its generator
`evidence/G03/checks/g03_params.py` `sm_profile(p, q, 4, 512, λ, rule="dp", smr=True)` /
`sm_budgeted`:
* `μ_s = 4` (`m_s = 16`) at every level; `N1 = q + 3ℓ + 1`, `ℓ = ⌈log₂(p+q)⌉` (interface `N1`, `ell`);
* `B_0 :=` the largest power of two `≤ ⌈N1/16⌉`; `C_0 := ⌈max(0, N1 − 16 B_0)/16⌉`;
* level 0 (SM-R): `n_0 := 2^⌈log₂ 4B_0⌉`; levels `s ≥ 1` and `W2`: `n := 2^⌈log₂ 4K⌉`;
* `s ≥ 1`: `B_s := B_{s−1}/16`, `C_s := ⌈(K_{s−1} − B_{s−1})/16⌉`, `K_s = B_s + κ_s + C_s`;
* relUDR radius `rad = ⌊(n − K)/2⌋`; `t = minT n rad λ`; `κ := t` monotone fixed point from 1;
* stop at the first level with `K_s ≤ 512`; `W2`: `K2 = κ2 + 4 + 2Σμ`, same fixed point.
The generator returns `None` (no shape) when `n ≤ K`, `κ_s > B_s` or `16 ∤ B_{s−1}`; this function
instead returns the shape the recipe computes, which is then NOT RS-admissible (`n ≤ K` gives
`rad = 0`, `κ_s > B_s` violates `RSLevel`, `16 ∤ B_{s−1}` violates `StepAdm`). Fuel exhaustion
(never reached in the evaluated range, `MarkerFree`) yields `κ = 0` / `t = 0` / a `default` level,
also never admissible. At `(k, λ_q) = (12, 106)` the level-0 fixed point reaches `K_0 = n_0 − 1`,
so `rad = 0` (`δ = 0`): the SPEC generator's `min_t` loops forever there; mathematically there is
no relUDR radius and no shape, and `minT … 0 … = 0` records exactly that. -/

section Rule

/-- domain size `2^⌈log₂ (4x)⌉` (rate ≤ 1/4) -/
def dom4 (x : ℕ) : ℕ+ := RS.pow2 (Nat.clog 2 (4 * x))

/-- the `κ = t` fixed point of one level with `msg = B + C` non-pad cells; the domain is sized by
`nsize` when given (SM-R level 0: `B_0`), else by `K = msg + κ`. Returns `(κ, n, rad, t)`;
`n ≤ K` returns `(κ, n, 0, 0)` (the generator's `None`). -/
def levelFix (lam msg : ℕ) (nsize : Option ℕ) : ℕ → ℕ → ℕ × ℕ+ × ℕ × ℕ
  | 0, _ => (0, 1, 0, 0)
  | f + 1, kap =>
    let K := msg + kap
    let n := dom4 (nsize.getD K)
    if (n : ℕ) ≤ K then (kap, n, 0, 0)
    else
      let rad := ((n : ℕ) - K) / 2
      let t := minT n rad lam
      if t ≤ kap then (kap, n, rad, t) else levelFix lam msg nsize f t

/-- one LAY-DP level `(μ = 4, body B, κ, carried C, n, rad, t)` -/
def mkLevel (lam B C : ℕ) (nsize : Option ℕ) : LevelShape :=
  let r := levelFix lam (B + C) nsize 1024 1
  { μ := 4, body := B, κ := r.1, carried := C, n := r.2.1, rad := r.2.2.1, t := r.2.2.2 }

/-- levels `s ≥ 1`, from the previous level, until `K_s ≤ 512` -/
def stagesFrom (lam : ℕ) : ℕ → LevelShape → List LevelShape
  | 0, _ => [default]
  | f + 1, prev =>
    if prev.K ≤ 512 then []
    else
      let L := mkLevel lam (prev.body / 16) ((prev.K - prev.body + 15) / 16) none
      L :: stagesFrom lam f L

/-- the `W2` fixed point (`K2 = κ2 + 4 + 2Σμ`, rate ≤ 1/4 including pads) -/
def auxFix (lam sumMu : ℕ) : ℕ → ℕ → AuxShape
  | 0, _ => { κ2 := 0, n2 := 1, rad2 := 0, t2 := 0 }
  | f + 1, kap =>
    let K2 := kap + 4 + 2 * sumMu
    let n2 := dom4 K2
    let rad2 := ((n2 : ℕ) - K2) / 2
    let t2 := minT n2 rad2 lam
    if t2 ≤ kap then { κ2 := kap, n2 := n2, rad2 := rad2, t2 := t2 } else auxFix lam sumMu f t2

/-- `B_0`: the largest power of two `≤ ⌈N1/16⌉` -/
def smrB0 (p q : ℕ) : ℕ := 2 ^ Nat.log 2 ((N1 p q + 15) / 16)

/-- `C_0 = ⌈max(0, N1 − 16 B_0)/16⌉` (level-0 message overflow) -/
def smrC0 (p q : ℕ) : ℕ := (N1 p q - 16 * smrB0 p q + 15) / 16

/-- SM-R level 0: domain `n_0 = 2^⌈log₂ 4B_0⌉` -/
def smrLevel0 (lam p q : ℕ) : LevelShape := mkLevel lam (smrB0 p q) (smrC0 p q) (some (smrB0 p q))

/-- **the SPEC v3.3 Q4/SM-R rule at a fixed query parameter `λ_q`** -/
def smrAt (lam p q : ℕ) : Shape :=
  let levels := smrLevel0 lam p q :: stagesFrom lam 64 (smrLevel0 lam p q)
  { levels := levels, aux := auxFix lam (levels.map LevelShape.μ).sum 1024 1 }

instance (p q : ℕ) (sh : Shape) : Decidable (RS.RSAdmissible p q sh) := by
  unfold RS.RSAdmissible; infer_instance

/-- the searched range `λ_q ∈ [101, 129]` (`g03_params.sm_budgeted`, `bits = 100`) -/
def lamGrid : List ℕ := (List.range 29).map (· + 101)

/-- `λ_q` is acceptable: RS-admissible shape and `Σκ ≤ 2^-100` over GF(2^128) under `mode`'s ledger -/
def lamOK (mode : G4Mode) (p q lam : ℕ) : Bool :=
  decide (RS.RSAdmissible p q (smrAt lam p q)) &&
    decide (V03.closedForm (caOf mode) (smrAt lam p q).aux.n2 (smrAt lam p q) (ell p q) (2 ^ 128) ≤
      1 / 2 ^ 100)

/-- `λ_q`: the least acceptable value in `[101, 129]`; `101` if there is none -/
def lamOf (mode : G4Mode) (p q : ℕ) : ℕ := (lamGrid.find? (lamOK mode p q)).getD 101

/-- **the SPEC v3.3 Q4/SM-R profile rule** (budgeted `λ_q` under the G-4 `mode` ledger): the
`rule` slot of `RS.admissibleN` -/
def smrRule (mode : G4Mode) (p q : ℕ) : Shape := smrAt (lamOf mode p q) p q

/-- no fuel-exhaustion value anywhere: every level has `κ ≥ 1`; a level with `t = 0` is a genuine
stop of the rule (`n ≤ K`, or `rad = 0`: `δ = 0`, no relUDR radius, where `g03_params.min_t` does
not terminate); `t2 ≥ 1`. Every `t ≥ 1` is the exact SPEC query count (`smrAt_t_spec`). -/
def MarkerFree (sh : Shape) : Prop :=
  (∀ l ∈ sh.levels, 1 ≤ l.κ ∧ (l.t = 0 → (l.n : ℕ) ≤ l.K ∨ l.rad = 0)) ∧ 1 ≤ sh.aux.t2

instance (sh : Shape) : Decidable (MarkerFree sh) := by unfold MarkerFree; infer_instance

/-- if no `λ_q` in range gives an RS-admissible shape, the rule falls back to `λ_q = 101` -/
theorem lamOf_of_noShape (mode : G4Mode) (p q : ℕ)
    (h : ∀ i < 29, ¬ RS.RSAdmissible p q (smrAt (101 + i) p q)) : lamOf mode p q = 101 := by
  unfold lamOf
  rw [List.find?_eq_none.mpr]
  · rfl
  · intro x hx
    simp only [lamGrid, List.mem_map, List.mem_range] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    simp only [lamOK, Bool.and_eq_true, decide_eq_true_eq, not_and]
    intro hA
    exact absurd hA (by rw [Nat.add_comm]; exact h i hi)

/-- `lamOf` is one of the searched values `101 + i`, `i < 29` -/
theorem lamOf_mem (mode : G4Mode) (p q : ℕ) : ∃ i < 29, lamOf mode p q = 101 + i := by
  unfold lamOf
  cases h : lamGrid.find? (lamOK mode p q) with
  | none => exact ⟨0, by norm_num, rfl⟩
  | some x =>
    have hx := List.mem_of_find?_eq_some h
    simp only [lamGrid, List.mem_map, List.mem_range] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    exact ⟨i, hi, by simp [Nat.add_comm]⟩

/-! ### Faithfulness: every query count the rule outputs is the SPEC's least `t` (all inputs) -/

theorem levelFix_t (lam msg : ℕ) (nsize : Option ℕ) : ∀ f kap,
    (levelFix lam msg nsize f kap).2.2.2 = 0 ∨
      (levelFix lam msg nsize f kap).2.2.2 =
        minT (levelFix lam msg nsize f kap).2.1 (levelFix lam msg nsize f kap).2.2.1 lam
  | 0, _ => Or.inl rfl
  | f + 1, kap => by
    simp only [levelFix]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact levelFix_t lam msg nsize f _

theorem auxFix_t (lam sumMu : ℕ) : ∀ f kap,
    (auxFix lam sumMu f kap).t2 = 0 ∨
      (auxFix lam sumMu f kap).t2 = minT (auxFix lam sumMu f kap).n2 (auxFix lam sumMu f kap).rad2 lam
  | 0, _ => Or.inl rfl
  | f + 1, kap => by
    simp only [auxFix]
    split_ifs
    · exact Or.inr rfl
    · exact auxFix_t lam sumMu f _

theorem mkLevel_t (lam B C : ℕ) (nsize : Option ℕ) :
    (mkLevel lam B C nsize).t = 0 ∨
      (mkLevel lam B C nsize).t = minT (mkLevel lam B C nsize).n (mkLevel lam B C nsize).rad lam :=
  levelFix_t lam (B + C) nsize 1024 1

theorem stagesFrom_t (lam : ℕ) : ∀ f prev, ∀ l ∈ stagesFrom lam f prev,
    l.t = 0 ∨ l.t = minT l.n l.rad lam
  | 0, _, l, hl => by
    simp only [stagesFrom, List.mem_singleton] at hl
    subst hl; exact Or.inl rfl
  | f + 1, prev, l, hl => by
    simp only [stagesFrom] at hl
    split_ifs at hl
    · simp at hl
    · rcases List.mem_cons.mp hl with rfl | hl
      · exact mkLevel_t _ _ _ _
      · exact stagesFrom_t lam f _ l hl

/-- **faithfulness of the query counts** (every `λ`, `p`, `q`): every level of `smrAt λ p q` has
`t = 0` (a stop/marker, never admissible) or `t = minT n rad λ`, which is then the least `t ≥ 1`
with `(1 − rad/n)^t ≤ 2^-λ` (`minT_spec`, `TOK_iff`); the same for `W2` -/
theorem smrAt_t_spec (lam p q : ℕ) :
    (∀ l ∈ (smrAt lam p q).levels, l.t ≠ 0 →
      1 ≤ l.t ∧ TOK l.n l.rad lam l.t ∧ ∀ t, 1 ≤ t → t < l.t → ¬ TOK l.n l.rad lam t) ∧
    ((smrAt lam p q).aux.t2 ≠ 0 →
      1 ≤ (smrAt lam p q).aux.t2 ∧ TOK (smrAt lam p q).aux.n2 (smrAt lam p q).aux.rad2 lam (smrAt lam p q).aux.t2 ∧
        ∀ t, 1 ≤ t → t < (smrAt lam p q).aux.t2 →
          ¬ TOK (smrAt lam p q).aux.n2 (smrAt lam p q).aux.rad2 lam t) := by
  have key : ∀ (n rad t : ℕ), (t = 0 ∨ t = minT n rad lam) → t ≠ 0 →
      1 ≤ t ∧ TOK n rad lam t ∧ ∀ t', 1 ≤ t' → t' < t → ¬ TOK n rad lam t' := by
    rintro n rad t (h | rfl) hne
    · exact absurd h hne
    · exact minT_spec hne
  refine ⟨fun l hl hne => key _ _ _ ?_ hne, fun hne => key _ _ _ (auxFix_t _ _ _ _) hne⟩
  rcases List.mem_cons.mp hl with rfl | hl
  · exact mkLevel_t _ _ _ _
  · exact stagesFrom_t lam 64 _ l hl

end Rule

/-! ## 3. The exhibited profile tables are the rule's output -/

section Exhibited
open G06R2.Profiles

/-- the exhibited profile table of the G-4 mode: `smrProfile` (factor 1), `smrProfileFb` (fallback) -/
def table : G4Mode → ℕ → Shape
  | .factor1 => smrProfile
  | .columnUnion => smrProfileFb

theorem table_factor1 : table .factor1 = smrProfile := rfl
theorem table_columnUnion : table .columnUnion = smrProfileFb := rfl

theorem mem_smrExps {k : ℕ} : k ∈ RS.smrExps ↔ k = 16 ∨ k = 19 ∨ k = 20 ∨ k = 23 ∨ k = 24 := by
  simp [RS.smrExps]

/-- **the frozen exhibited tables ARE the SM-R rule's output** (both G-4 modes, every `k ∈ smrExps`) -/
theorem rule_eq_table (mode : G4Mode) :
    ∀ k ∈ RS.smrExps, smrRule mode 64 (2 ^ k - 64) = table mode k := by
  intro k hk
  rcases mem_smrExps.mp hk with rfl | rfl | rfl | rfl | rfl <;> cases mode <;> decide +kernel

theorem rule_eq_smrProfile : ∀ k ∈ RS.smrExps, smrRule .factor1 64 (2 ^ k - 64) = smrProfile k :=
  rule_eq_table .factor1

theorem rule_eq_smrProfileFb :
    ∀ k ∈ RS.smrExps, smrRule .columnUnion 64 (2 ^ k - 64) = smrProfileFb k :=
  rule_eq_table .columnUnion

/-- the selected `λ_q` (SPEC §13.1: 101 / 102 / 102 at 2^16 / 2^20 / 2^24; fallback 2^24: 103) -/
theorem lamOf_factor1 :
    RS.smrExps.map (fun k => lamOf .factor1 64 (2 ^ k - 64)) = [101, 102, 102, 102, 102] := by
  decide +kernel

theorem lamOf_columnUnion :
    RS.smrExps.map (fun k => lamOf .columnUnion 64 (2 ^ k - 64)) = [101, 102, 102, 102, 103] := by
  decide +kernel

end Exhibited

/-! ## 4. The exact admissible-`N` statement `RS.admissibleN` -/

section AdmissibleN

/-- the admissible pattern on the whole grid `6 ≤ k ≤ 24`, `λ_q ∈ [101, 129]` -/
def expectedAdm (k lam : ℕ) : Bool :=
  (k == 16 || k == 20 || k == 24) || ((k == 19 || k == 23) && decide (lam ≤ 104))

/-- **the whole grid** (kernel): at `p = 64`, `N = 2^k`, `6 ≤ k ≤ 24`, and every `λ_q ∈ [101, 129]`,
the SM-R shape is marker-free (so every quantity is the SPEC's), and it is RS-admissible iff
`k ∈ {16, 20, 24}`, or `k ∈ {19, 23}` and `λ_q ≤ 104` -/
theorem grid : ∀ k, 6 ≤ k → k ≤ 24 → ∀ i < 29,
    MarkerFree (smrAt (101 + i) 64 (2 ^ k - 64)) ∧
      (RS.RSAdmissible 64 (2 ^ k - 64) (smrAt (101 + i) 64 (2 ^ k - 64)) ↔
        expectedAdm k (101 + i) = true) := by
  intro k h6 h24
  interval_cases k <;> decide +kernel

/-- **no SM-R shape at any other `N = 2^k`** (`6 ≤ k ≤ 24`, `p = 64`), at ANY `λ_q ∈ [101, 129]` -/
theorem noShape {k : ℕ} (h6 : 6 ≤ k) (h24 : k ≤ 24) (hk : k ∉ RS.smrExps) :
    ∀ i < 29, ¬ RS.RSAdmissible 64 (2 ^ k - 64) (smrAt (101 + i) 64 (2 ^ k - 64)) := by
  intro i hi hA
  have h := ((grid k h6 h24 i hi).2.mp hA)
  simp only [mem_smrExps, not_or] at hk
  obtain ⟨h1, h2, h3, h4, h5⟩ := hk
  simp [expectedAdm, h1, h2, h3, h4, h5] at h

theorem lamOf_of_not_mem (mode : G4Mode) {k : ℕ} (h6 : 6 ≤ k) (h24 : k ≤ 24) (hk : k ∉ RS.smrExps) :
    lamOf mode 64 (2 ^ k - 64) = 101 :=
  lamOf_of_noShape mode _ _ (noShape h6 h24 hk)

/-- the rule's output is marker-free on the whole range (both modes) -/
theorem markerFree_rule (mode : G4Mode) {k : ℕ} (h6 : 6 ≤ k) (h24 : k ≤ 24) :
    MarkerFree (smrRule mode 64 (2 ^ k - 64)) := by
  obtain ⟨i, hi, he⟩ := lamOf_mem mode 64 (2 ^ k - 64)
  unfold smrRule; rw [he]
  exact (grid k h6 h24 i hi).1

theorem rsAdmissible_table (mode : G4Mode) {k : ℕ} (hk : k ∈ RS.smrExps) :
    RS.RSAdmissible 64 (2 ^ k - 64) (table mode k) := by
  rcases mem_smrExps.mp hk with rfl | rfl | rfl | rfl | rfl <;> cases mode <;> decide +kernel

/-- **`RS.admissibleN` for the SM-R rule, both G-4 modes** (the frozen statement, `exps := smrExps`) -/
theorem admissibleN_rule (mode : G4Mode) : RS.admissibleN (smrRule mode) RS.smrExps := by
  intro k h6 h24
  constructor
  · intro hA
    by_contra hk
    apply noShape h6 h24 hk 0 (by norm_num)
    have he := lamOf_of_not_mem mode h6 h24 hk
    unfold smrRule at hA; rw [he] at hA
    exact hA
  · intro hk
    rw [rule_eq_table mode k hk]
    exact rsAdmissible_table mode hk

theorem admissibleN_factor1 : RS.admissibleN (smrRule .factor1) RS.smrExps := admissibleN_rule .factor1
theorem admissibleN_columnUnion : RS.admissibleN (smrRule .columnUnion) RS.smrExps :=
  admissibleN_rule .columnUnion

/-- the REVIEW D4 sweep form (fixed `λ_q`): `RS.admissibleN (smrAt λ) smrExps` for `λ_q ∈ [101, 104]` -/
theorem admissibleN_smrAt {lam : ℕ} (h1 : 101 ≤ lam) (h2 : lam ≤ 104) :
    RS.admissibleN (smrAt lam) RS.smrExps := by
  intro k h6 h24
  obtain ⟨i, rfl⟩ : ∃ i, lam = 101 + i := ⟨lam - 101, by omega⟩
  rw [(grid k h6 h24 i (by omega)).2, mem_smrExps]
  simp only [expectedAdm, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem admissibleN_smrAt101 : RS.admissibleN (smrAt 101) RS.smrExps :=
  admissibleN_smrAt (by norm_num) (by norm_num)

/-- for `λ_q ∈ [105, 129]` the fixed-`λ` set shrinks to `{2^16, 2^20, 2^24}` (2^19, 2^23 drop out:
`κ > B = 128` at the last level), so `smrExps` is NOT the fixed-`λ` set there -/
theorem admissibleN_smrAt_high {lam : ℕ} (h1 : 105 ≤ lam) (h2 : lam ≤ 129) :
    RS.admissibleN (smrAt lam) [16, 20, 24] := by
  intro k h6 h24
  obtain ⟨i, rfl⟩ : ∃ i, lam = 101 + i := ⟨lam - 101, by omega⟩
  rw [(grid k h6 h24 i (by omega)).2]
  simp only [expectedAdm, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq,
    List.mem_cons, List.not_mem_nil, or_false]
  omega

theorem not_admissibleN_smrAt_high {lam : ℕ} (h1 : 105 ≤ lam) (h2 : lam ≤ 129) :
    ¬ RS.admissibleN (smrAt lam) RS.smrExps := by
  intro h
  have h19 := (h 19 (by norm_num) (by norm_num)).mpr (by decide)
  have h19' := (admissibleN_smrAt_high h1 h2 19 (by norm_num) (by norm_num)).mp h19
  simp at h19'

/-- **`RS.V04general` is FALSE for the SM-R rule** (both modes, every Q4 accounting): REVIEW D4's
refutation, kernel-checked here at `p = 64`, `N = 2^17` (no RS-admissible shape) -/
theorem not_v04general (mode : G4Mode) (acct : TerminalAcct) :
    ¬ RS.V04general mode acct (smrRule mode) := by
  intro h
  obtain ⟨h1, h2, h3, -⟩ := h 64 (2 ^ 17 - 64) (by norm_num) (by norm_num)
  have hk : (17 : ℕ) ∉ RS.smrExps := by decide
  have he := lamOf_of_not_mem mode (k := 17) (by norm_num) (by norm_num) hk
  apply noShape (k := 17) (by norm_num) (by norm_num) hk 0 (by norm_num)
  unfold smrRule at h1 h2 h3
  rw [he] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

end AdmissibleN

/-! ## 5. The V04 card `RS.V04profile`, both G-4 modes; Q4 readings -/

section Profile
open G06R2.Profiles

/-- **`RS.V04shape` at every exhibited profile, both modes, default Q4 reading (A), bound 512** -/
theorem v04shape_table (mode : G4Mode) :
    ∀ k ∈ RS.smrExps, RS.V04shape mode {} 64 (2 ^ k - 64) (table mode k) := by
  intro k hk
  rcases mem_smrExps.mp hk with rfl | rfl | rfl | rfl | rfl <;> cases mode <;>
    (unfold RS.V04shape; decide +kernel)

/-- **THE V04 CARD**, both G-4 modes -/
theorem v04profile (mode : G4Mode) : RS.V04profile mode {} (table mode) := v04shape_table mode

/-- **`RS.V04profile .factor1 {} smrProfile`** (factor-1 table, reading (A)) -/
theorem v04profile_factor1 : RS.V04profile .factor1 {} Profiles.smrProfile := v04profile .factor1

/-- **`RS.V04profile .columnUnion {} smrProfileFb`** (fallback table, 2^24 → `smr24fb`, reading (A)) -/
theorem v04profile_columnUnion : RS.V04profile .columnUnion {} Profiles.smrProfileFb :=
  v04profile .columnUnion

/-- the same card for the rule's own output (`prof k := smrRule mode 64 (2^k − 64)`) -/
theorem v04profile_rule (mode : G4Mode) :
    RS.V04profile mode {} (fun k => smrRule mode 64 (2 ^ k - 64)) := by
  intro k hk
  show RS.V04shape mode {} 64 (2 ^ k - 64) (smrRule mode 64 (2 ^ k - 64))
  rw [rule_eq_table mode k hk]
  exact v04shape_table mode k hk

/-- **Q4 is a parameter**: for EVERY terminal accounting `acct`, the card holds iff the terminal
clause does (all other conjuncts are `acct`-free) -/
theorem v04profile_iff_terminal (mode : G4Mode) (acct : TerminalAcct) :
    RS.V04profile mode acct (table mode) ↔ ∀ k ∈ RS.smrExps, TerminalOK acct (table mode k) := by
  constructor
  · intro h k hk; exact (h k hk).2.2.2.1
  · intro h k hk
    obtain ⟨a, b, c, -, e⟩ := v04shape_table mode k hk
    exact ⟨a, b, c, h k hk, e⟩

/-- terminal cells per reading at `k = 16, 19, 20, 23, 24`: (A) `u_a = N_S`, (B) body, (C) `N_S + K2` -/
theorem terminal_factor1 :
    RS.smrExps.map (fun k => (terminalCells .ua (smrProfile k), terminalCells .body (smrProfile k),
      terminalCells .uaPlusU2 (smrProfile k))) =
    [(403, 256, 554), (262, 128, 437), (403, 256, 578), (262, 128, 429), (403, 256, 570)] := by
  decide +kernel

theorem terminal_columnUnion :
    RS.smrExps.map (fun k => (terminalCells .ua (smrProfileFb k), terminalCells .body (smrProfileFb k),
      terminalCells .uaPlusU2 (smrProfileFb k))) =
    [(403, 256, 554), (262, 128, 437), (403, 256, 578), (262, 128, 429), (405, 256, 573)] := by
  decide +kernel

/-- reading (A) `u_a` incl. pad images, bound 512 (the default `{}`) — explicit form -/
theorem v04profile_readingA (mode : G4Mode) :
    RS.V04profile mode { reading := .ua, bound := 512 } (table mode) := v04profile mode

/-- **reading (B)** (body only), bound 512: PASSES -/
theorem v04profile_readingB (mode : G4Mode) :
    RS.V04profile mode { reading := .body, bound := 512 } (table mode) := by
  rw [v04profile_iff_terminal]
  intro k hk
  rcases mem_smrExps.mp hk with rfl | rfl | rfl | rfl | rfl <;> cases mode <;> decide +kernel

/-- **reading (C)** (`u_a + u2`), bound 512: FAILS (554 at 2^16; also 578 at 2^20, 570/573 at 2^24) -/
theorem not_v04profile_readingC (mode : G4Mode) :
    ¬ RS.V04profile mode { reading := .uaPlusU2, bound := 512 } (table mode) := by
  rw [v04profile_iff_terminal]
  intro h
  have h16 := h 16 (by decide)
  cases mode <;> revert h16 <;> decide +kernel

/-- reading (C) does pass at the two sizes with a 128-cell terminal body (437 at 2^19, 429 at 2^23) -/
theorem v04shape_readingC_19_23 (mode : G4Mode) :
    RS.V04shape mode { reading := .uaPlusU2, bound := 512 } 64 (2 ^ 19 - 64) (table mode 19) ∧
      RS.V04shape mode { reading := .uaPlusU2, bound := 512 } 64 (2 ^ 23 - 64) (table mode 23) := by
  cases mode <;> (unfold RS.V04shape; decide +kernel)

/-- reading (C) fails at 2^16, 2^20, 2^24 in both modes -/
theorem not_v04shape_readingC (mode : G4Mode) :
    ∀ k ∈ [16, 20, 24],
      ¬ RS.V04shape mode { reading := .uaPlusU2, bound := 512 } 64 (2 ^ k - 64) (table mode k) := by
  intro k hk h
  have := h.2.2.2.1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl <;> cases mode <;> revert this <;> decide +kernel

/-- cross-mode: the FALLBACK table also meets the factor-1 ledger (smr24fb: 2^-100.994) -/
theorem v04profile_factor1_fb : RS.V04profile .factor1 {} Profiles.smrProfileFb := by
  intro k hk
  rcases mem_smrExps.mp hk with rfl | rfl | rfl | rfl | rfl <;> (unfold RS.V04shape; decide +kernel)

/-- cross-mode: the FACTOR-1 table FAILS the fallback ledger (smr24: 2^-99.827 > 2^-100), for every
accounting -/
theorem not_v04profile_columnUnion_smrProfile (acct : TerminalAcct) :
    ¬ RS.V04profile .columnUnion acct Profiles.smrProfile := by
  intro h
  have := (h 24 (by decide)).2.2.2.2
  revert this; decide +kernel

end Profile

/-! ## 6. No unresolved numeric premise at the exhibited profiles (`Adm`, `RSParams`, `budgetHyp`) -/

section Premises

theorem adm_table (mode : G4Mode) {k : ℕ} (hk : k ∈ RS.smrExps) : Adm 64 (2 ^ k - 64) (table mode k) :=
  ⟨by omega, (v04shape_table mode k hk).1⟩

/-- the numeric premise of H00/H04 (`V03.budgetHyp`) for EVERY RS bundle over a field with
`|F| ≥ 2^128` whose shape is an exhibited profile of its mode, with budget `2^-100` -/
theorem budgetHyp_of_table {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    (mode : G4Mode) {k : ℕ} (hk : k ∈ RS.smrExps) (P : RSParams F 64 (2 ^ k - 64))
    (hsh : P.shape = table mode k) (hcard : 2 ^ 128 ≤ Fintype.card F)
    (hB : P.knowledgeBudget = 1 / 2 ^ 100) :
    V03.budgetHyp (caOf mode) P.shape.aux.n2 P.toParams :=
  V03.budgetHyp_of_V04profile mode {} (table mode) (v04profile mode) hk P hsh hcard hB

open Zook.Char2.Capstone

noncomputable local instance : DecidableEq Field128 := Classical.decEq _

/-- H04's numeric premise over GF(2^128) at every exhibited profile -/
theorem budgetHyp128 (mode : G4Mode) {k : ℕ} (hk : k ∈ RS.smrExps)
    (P : RSParams Field128 64 (2 ^ k - 64)) (hsh : P.shape = table mode k)
    (hB : P.knowledgeBudget = 1 / 2 ^ 100) :
    V03.budgetHyp (caOf mode) P.shape.aux.n2 P.toParams :=
  budgetHyp_of_table mode hk P hsh field128_fintype_card.ge hB

/-- **the GF(2^128) RS parameter bundle at an exhibited profile** (shape = the mode's table,
normalised GF(2^128) basis, default Q4 reading (A), budget `2^-100`) -/
noncomputable def rsParams (mode : G4Mode) (k : ℕ) (hk : k ∈ RS.smrExps) :
    RSParams Field128 64 (2 ^ k - 64) where
  field := Profiles.gf128Field
  shape := table mode k
  adm := adm_table mode hk
  rsLevels := (v04shape_table mode k hk).2.1
  rsAux := (v04shape_table mode k hk).2.2.1
  basisIndep := Profiles.gf128_betaIndependent
  terminalOK := (v04shape_table mode k hk).2.2.2.1
  knowledgeBudget := 1 / 2 ^ 100

/-- **H04's premises hold at every exhibited profile, both modes**: `N ≤ 2^24`, budget `2^-100`
and the numeric `V03.budgetHyp` — nothing numeric is left open there -/
theorem h04_premises (mode : G4Mode) (k : ℕ) (hk : k ∈ RS.smrExps) :
    64 + (2 ^ k - 64) ≤ 2 ^ 24 ∧ (rsParams mode k hk).knowledgeBudget = 1 / 2 ^ 100 ∧
      V03.budgetHyp (caOf mode) (rsParams mode k hk).shape.aux.n2 (rsParams mode k hk).toParams := by
  refine ⟨?_, rfl, budgetHyp128 mode hk _ rfl rfl⟩
  rcases mem_smrExps.mp hk with rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- the frozen V03 budget conclusion (`budgetsFor`) at the GF(2^128) named model, exhibited profiles -/
theorem budgets_rsParams (mode : G4Mode) (k : ℕ) (hk : k ∈ RS.smrExps)
    (idx : SparseIndex Field128 64 (2 ^ k - 64)) :
    Zook.Char2.Capstone.Generic.Targets.budgetsFor
      (mkModel (rsParams mode k hk).toParams idx (P05.bizookProver (rsParams mode k hk).toParams idx)
        (P05.bizookVerifier (rsParams mode k hk).toParams idx)
        (declaredLedger (caOf mode) (rsParams mode k hk).shape.aux.n2 (2 ^ k - 64)
          (rsParams mode k hk).shape)) :=
  V03.budgets128 (rsParams mode k hk) idx mode {} (v04shape_table mode k hk) rfl

end Premises

/-! ## 7. Cost table from the interface counters (SPEC v3.3 §0/§13, B01 §0/§4) -/

section Costs
open G06R2.Profiles

/-- total proof cells (oracle + explicit) `Σ_{r=1}^{k} len r` as a list sum over the schedule -/
theorem sum_len_eq (p q : ℕ) (sh : Shape) :
    ∑ j : Fin (roundsOf p q sh), len p q sh (j.val + 1) =
      ((schedule (ell p q) sh).map RoundKind.cells).sum :=
  V01.sum_getD_eq RoundKind.cells .barrier (schedule (ell p q) sh)

/-- the exact knowledge-error ledger `Σκ · 2^100` over GF(2^128) (V03 closed form = Σ of the
declared per-round ledger, `V03.sum_declared_eq`) -/
def ledger (mode : G4Mode) (sh : Shape) (k : ℕ) : ℚ :=
  V03.closedForm (caOf mode) sh.aux.n2 sh (ell 64 (2 ^ k - 64)) (2 ^ 128) * 2 ^ 100

/-- the cost row of one profile: `[S, rounds, reads, oracle cells, proof cells, N_S, K2]` -/
def costRow (k : ℕ) (sh : Shape) : List ℕ :=
  [sh.S, roundsOf 64 (2 ^ k - 64) sh, readBound (ell 64 (2 ^ k - 64)) sh, oracleCells sh,
    ((schedule (ell 64 (2 ^ k - 64)) sh).map RoundKind.cells).sum, sh.NS, sh.K2]

/-- **the cost table** (kernel): SPEC v3.3 §0 table and B01 §0/§4 (`smr16`, `smr19`, `smr20`,
`smr23`, `smr24`, `smr24fb`) -/
theorem cost_table :
    costRow 16 smr16 = [2, 31, 5637, 299008, 299630, 403, 151] ∧
    costRow 19 smr19 = [3, 39, 7312, 2396160, 2396682, 262, 175] ∧
    costRow 20 smr20 = [3, 40, 7678, 4755456, 4756122, 403, 175] ∧
    costRow 23 smr23 = [4, 48, 9288, 38047744, 38048278, 262, 167] ∧
    costRow 24 smr24 = [4, 49, 9654, 76058624, 76059302, 403, 167] ∧
    costRow 24 smr24fb = [4, 49, 9757, 76058624, 76059305, 405, 168] := by
  decide +kernel

/-- **the ledger, bracketed to 10^-3** (kernel, exact ℚ): `Σκ · 2^100 ∈ [lo, hi]`, factor 1 then
fallback; e.g. 2^16: 0.742.. (2^-100.430) / 0.743.. (2^-100.428); 2^24 fallback shape `smr24fb`:
0.502.. (2^-100.994) / 0.696.. (2^-100.521); factor-1 `smr24` under the fallback ledger 1.127.. (FAILS) -/
theorem ledger_brackets :
    (742 / 1000 ≤ ledger .factor1 smr16 16 ∧ ledger .factor1 smr16 16 ≤ 743 / 1000) ∧
    (743 / 1000 ≤ ledger .columnUnion smr16 16 ∧ ledger .columnUnion smr16 16 ≤ 744 / 1000) ∧
    (588 / 1000 ≤ ledger .factor1 smr19 19 ∧ ledger .factor1 smr19 19 ≤ 589 / 1000) ∧
    (594 / 1000 ≤ ledger .columnUnion smr19 19 ∧ ledger .columnUnion smr19 19 ≤ 595 / 1000) ∧
    (639 / 1000 ≤ ledger .factor1 smr20 20 ∧ ledger .factor1 smr20 20 ≤ 640 / 1000) ∧
    (651 / 1000 ≤ ledger .columnUnion smr20 20 ∧ ledger .columnUnion smr20 20 ≤ 652 / 1000) ∧
    (862 / 1000 ≤ ledger .factor1 smr23 23 ∧ ledger .factor1 smr23 23 ≤ 863 / 1000) ∧
    (959 / 1000 ≤ ledger .columnUnion smr23 23 ∧ ledger .columnUnion smr23 23 ≤ 960 / 1000) ∧
    (932 / 1000 ≤ ledger .factor1 smr24 24 ∧ ledger .factor1 smr24 24 ≤ 933 / 1000) ∧
    (1127 / 1000 ≤ ledger .columnUnion smr24 24 ∧ ledger .columnUnion smr24 24 ≤ 1128 / 1000) ∧
    (502 / 1000 ≤ ledger .factor1 smr24fb 24 ∧ ledger .factor1 smr24fb 24 ≤ 503 / 1000) ∧
    (696 / 1000 ≤ ledger .columnUnion smr24fb 24 ∧ ledger .columnUnion smr24fb 24 ≤ 697 / 1000) := by
  unfold ledger; decide +kernel

/-- the table's read bound is the actual named verifier's total distinct reads bound (V01), every
path, at every exhibited profile and mode -/
theorem named_reads {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (mode : G4Mode)
    {k : ℕ} (hk : k ∈ RS.smrExps) (P : Params F 64 (2 ^ k - 64)) (hP : P.shape = table mode k)
    (idx : SparseIndex F 64 (2 ^ k - 64)) (x : Fin 64 → F) (ρ : Chals F 64 (2 ^ k - 64) P.shape)
    (pf : Proofs F 64 (2 ^ k - 64) P.shape) :
    ∑ j, (V00.readSet pf (P05.bizookVerifier P idx x ρ) j).card ≤ readBound k (table mode k) := by
  have h6 : 6 ≤ k := by rcases mem_smrExps.mp hk with rfl | rfl | rfl | rfl | rfl <;> norm_num
  calc _ ≤ readBound (ell 64 (2 ^ k - 64)) P.shape := V01.total_reads_named P idx x ρ pf
    _ = readBound k (table mode k) := by rw [hP, V03.ell_two_pow k h6]

theorem readBound_table :
    RS.smrExps.map (fun k => readBound k (table .factor1 k)) = [5637, 7312, 7678, 9288, 9654] ∧
    RS.smrExps.map (fun k => readBound k (table .columnUnion k)) = [5637, 7312, 7678, 9288, 9757] := by
  decide +kernel

end Costs

end Zook.Char2.Capstone.V04
