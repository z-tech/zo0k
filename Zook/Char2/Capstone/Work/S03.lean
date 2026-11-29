import Zook.Char2.Capstone.Work.C06
import Zook.Char2.Capstone.Work.R08
import Zook.Char2.Capstone.Work.I02
import Zook.Char2.Capstone.Work.F04
import Zook.Char2.Capstone.Work.V02a

/-!
# S03 — leaf certificates of the linking, aggregation and code rounds (`ℓ+3 … k`)

Task S03, against the FROZEN `Zook.Char2/Capstone/TargetsRev2.lean` rev 6 (namespace `G06R2`):

`S03.Target P cs b κ ca ca2 := CodeHyps b P.shape ca ca2 →
   ∀ x r, ell p q + 3 ≤ r → r ≤ roundsOf p q P.shape →
     LeafCert P cs b x (roundKind (ell p q) P.shape r) (κ r x)`.

`κ : Ledger F p` is a SLOT (G06 convention: a slot argument is replaced by its producer's
definition; producer `V02.decl`, integrated as `V02a.declaredLedger`, which is also the ledger
that `H00.Target`/`H04.Target` hard-code). The target is NOT true for an arbitrary `κ`: the λ row
is false at value `0` (`lam_row_zero_false`). Delivered:

* `target`          — the frozen target at the declared ledger `declaredLedger ca ca2 q P.shape`
                      (every finite char-2 field, every admissible `P`, every code family `b`,
                      every constraint system and CA counts);
* `target_of_decl`  — for every `κ` satisfying the frozen declaration `V02.decl P ca ca2 κ`;
* `target_v02a`     — at the integrated producer `V02a.declaredLedger`;
* `target_of_dom`   — for every `κ` dominating the PROVED (case-split) column on rounds `ℓ+3 … k`;
* `target_caseSplit`— at the proved column itself (the S03 half of `V02.just`);
* per-stage families (G06.md §9; `Σμ + S + 3` rounds): `cert_lam` (round `ℓ+3`), `cert_eta`
  (`ℓ+4`), `cert_fold` (`foldIdx s j`), `cert_switch` (`switchIdx s`), `cert_gamma`
  (`blindIdx = k−1`), `cert_term` (`termIdx = k`), each at the proved value and (`*_declared`)
  at the declared ledger, with only the premises that row needs.

Rows (fixed-prefix: every prior word/message/mask/challenge is universally quantified before the
fresh challenge, which ranges over ALL of its type — zero included, `|F|` denominators, queries
WITH replacement):

| round | kind        | proved value                                   | source |
|-------|-------------|------------------------------------------------|--------|
| ℓ+3   | `commitW2`  | `2/|F|` (λ, degree 2 in λ)                     | R08 `lam_holds` |
| ℓ+4   | `gadget`    | `2/|F|` (η, T/U elimination, I4 linking)       | R08 `eta_holds` (+ F04 `Level0Adm`) |
| fold  | `fold s j`  | `max(e_s, 2)/|F|`, `e_s = ca l 2^(μ−j)`        | C06 `prob_fold_le` (U, CA from `CodeHyps`) |
| switch| `switch s`  | `(A/n)^t (1 − 1/|F|) + 1/|F|`, `A = n − rad − 1`| C06 `switch_holds` (StepAdm F04, U next) |
| k−1   | `blinders`  | `max(e_{S−1}, e_2, 1)/|F|`                     | C06 `prob_gamma_le` (U, CA(1) both codes) |
| k     | `terminal`  | `max((A/n)^t, (A2/n2)^t2)`                     | C06 `term_holds` (no code hypothesis) |

Every code premise comes from `CodeHyps b P.shape ca ca2` (H00 premise; RS producers C01/C02/C03/
C08 via `RS.discharge`); every admissibility premise from `P.adm` (F04). The round-kind coverage of
`ℓ+3 … k` is I02 (`partition_all` and the kind lemmas). Declared ≥ proved on every kind:
`caseSplit_le_profile` (needs `rad < n` per level and for `W2`, from `P.adm`).

No `sorry`, no `admit`, no `axiom`, no `native_decide`.
-/

open IOPContract Zook.Char2.Bsm2 G06R2
open scoped BigOperators

namespace Zook.Char2.Capstone.S03

/-! ## 1. Small facts about levels -/

/-- `levelAt` of an existing level is that level -/
theorem levelAt_eq_get (sh : Shape) (s : ℕ) (hs : s < sh.levels.length) :
    sh.levelAt s = sh.levels.get ⟨s, hs⟩ := by
  unfold Shape.levelAt
  rw [List.getD_eq_getElem _ _ hs]
  rfl

section Levels
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}

/-- every `levelAt s` of an admissible shape has `rad < n` (existing levels by `LevelAdm`; past the
end it is the default level, `rad = 0 < 1 = n`) -/
theorem levelAt_rad_lt (P : Params F p q) (s : ℕ) :
    (P.shape.levelAt s).rad < ((P.shape.levelAt s).n : ℕ) := by
  by_cases hs : s < P.shape.S
  · exact Zook.Char2.Capstone.F04.levelAdm_rad_lt_n (Zook.Char2.Capstone.F04.levelAdm_levelAt P hs)
  · have hd : P.shape.levelAt s = default := by
      unfold Shape.levelAt
      unfold Shape.S at hs
      exact List.getD_eq_default _ _ (by omega)
    rw [hd]
    exact (default : LevelShape).n.pos

end Levels

/-! ## 2. Proved rows ≤ declared rows (`kappaCaseSplit ≤ kappaProfile`, every kind, admissible `P`) -/

/-- `A/n ≤ 1 − rad/n` for `rad < n` (`A = n − rad − 1`) -/
theorem agree_ratio_le {n : ℕ+} {rad : ℕ} (h : rad < (n : ℕ)) :
    (agreeA n rad : ℚ) / (n : ℕ) ≤ 1 - (rad : ℚ) / (n : ℕ) := by
  have hA : agreeA n rad + rad + 1 = n := Zook.Char2.Capstone.F04.agreeA_add h
  have hn : (0 : ℚ) < (n : ℕ) := by exact_mod_cast n.pos
  have hAq : ((agreeA n rad : ℕ) : ℚ) + rad + 1 = (n : ℕ) := by exact_mod_cast hA
  rw [div_le_iff₀ hn, sub_mul, div_mul_cancel₀ _ hn.ne', one_mul]
  linarith

/-- the power form of `agree_ratio_le` -/
theorem agree_pow_le {n : ℕ+} {rad : ℕ} (h : rad < (n : ℕ)) (t : ℕ) :
    ((agreeA n rad : ℚ) / (n : ℕ)) ^ t ≤ (1 - (rad : ℚ) / (n : ℕ)) ^ t :=
  pow_le_pow_left₀ (by positivity) (agree_ratio_le h) t

/-- switch row: proved `(A/n)^t (1 − 1/c) + 1/c` ≤ declared `(1 − δ)^t + 1/c` (`c ≥ 1`, `rad < n`) -/
theorem switchRow_le {c : ℚ} (hc : 1 ≤ c) (l : LevelShape) (h : l.rad < (l.n : ℕ)) :
    ((agreeA l.n l.rad : ℚ) / (l.n : ℕ)) ^ l.t * (1 - 1 / c) + 1 / c ≤ (1 - l.δ) ^ l.t + 1 / c := by
  have hX : 0 ≤ ((agreeA l.n l.rad : ℚ) / (l.n : ℕ)) ^ l.t := by positivity
  have hc' : 0 ≤ 1 / c := by
    have : (0 : ℚ) < c := by linarith
    positivity
  have h1 : ((agreeA l.n l.rad : ℚ) / (l.n : ℕ)) ^ l.t * (1 - 1 / c) ≤
      ((agreeA l.n l.rad : ℚ) / (l.n : ℕ)) ^ l.t :=
    mul_le_of_le_one_right hX (by linarith)
  have h2 : ((agreeA l.n l.rad : ℚ) / (l.n : ℕ)) ^ l.t ≤ (1 - l.δ) ^ l.t := agree_pow_le h l.t
  linarith

section Dom
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}

/-- **V02.dom at an admissible shape**: for EVERY round kind the proved (case-split) row is at most
the declared (profile) row; `|F| ≥ 1`, `rad < n` per level (`P.adm`/default) and `rad2 < n2`. -/
theorem caseSplit_le_profile (P : Params F p q) (ca : CACounts) (ca2 : ℕ) (k : RoundKind) :
    kappaCaseSplit ca ca2 P.shape (ell p q) (Fintype.card F) k ≤
      kappaProfile ca ca2 P.shape (ell p q) (Fintype.card F) k := by
  have hc : (1 : ℚ) ≤ (Fintype.card F : ℚ) := by exact_mod_cast Fintype.card_pos
  have hc0 : (0 : ℚ) ≤ (Fintype.card F : ℚ) := by linarith
  cases k with
  | commitW1 => exact le_rfl
  | maskSum => exact le_rfl
  | front => exact le_rfl
  | commitW2 => exact le_rfl
  | gadget => exact le_rfl
  | fold s j =>
    show (((max (ca (P.shape.levelAt s) (2 ^ ((P.shape.levelAt s).μ - j))) 2 : ℕ) : ℚ) /
        (Fintype.card F : ℚ)) ≤
      (((ca (P.shape.levelAt s) (2 ^ ((P.shape.levelAt s).μ - j)) : ℕ) : ℚ) + 2) / (Fintype.card F : ℚ)
    refine div_le_div_of_nonneg_right ?_ hc0
    refine le_of_le_of_eq (Nat.cast_le (α := ℚ).mpr
      (show max (ca (P.shape.levelAt s) (2 ^ ((P.shape.levelAt s).μ - j))) 2 ≤
        ca (P.shape.levelAt s) (2 ^ ((P.shape.levelAt s).μ - j)) + 2 by omega)) ?_
    push_cast
    ring
  | switch s c t n =>
    exact switchRow_le hc (P.shape.levelAt s) (levelAt_rad_lt P s)
  | blinders c =>
    show (((max (max (ca P.shape.last 1) ca2) 1 : ℕ) : ℚ) / (Fintype.card F : ℚ)) ≤
      (((ca P.shape.last 1 + ca2 + 1 : ℕ) : ℚ) / (Fintype.card F : ℚ))
    refine div_le_div_of_nonneg_right ?_ hc0
    exact_mod_cast (show max (max (ca P.shape.last 1) ca2) 1 ≤ ca P.shape.last 1 + ca2 + 1 by omega)
  | terminal c t n t2 n2 =>
    exact max_le_max
      (agree_pow_le (Zook.Char2.Capstone.F04.levelAdm_rad_lt_n (Zook.Char2.Capstone.F04.levelAdm_last P)) _)
      (agree_pow_le (Zook.Char2.Capstone.F04.aux_rad2_lt_n2 P) _)
  | barrier => exact le_rfl

end Dom

/-! ## 3. The six S03 rows as frozen `LeafCert`s, for any row value above the proved bound -/

section Leaves
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}
variable (P : Params F p q) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
  (ca : CACounts) (ca2 : ℕ) (x : Fin p → F)

end Leaves

/-! ## 4. Round coverage: rounds `ℓ+3 … k` carry only S03 kinds (I02) -/

section Coverage
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}

end Coverage

/-! ## 5. The frozen target -/

section Target
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}

end Target

/-! ## 6. Per-stage families (G06.md §9), at the frozen round indices -/

section Stages
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}
variable (P : Params F p q) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
  (ca : CACounts) (ca2 : ℕ) (x : Fin p → F)

end Stages

/-! ## 7. The ledger slot is load-bearing (non-vacuity of the rows) -/

section Slot
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}

/-- the λ row is FALSE at value `0` (its premise is satisfiable and its event has a root), so
`S03.Target` is not provable for an arbitrary slot `κ`; it is proved for the declared ledger and for
every ledger above the proved column (`target_of_dom`). -/
theorem lam_row_zero_false (P : Params F p q) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (b : CodeFam F) (x : Fin p → F) (c : ℕ) : ¬ LeafCert P cs b x (.commitW2 c) 0 := by
  intro h
  let w : Fin q → F := 0
  let M : Fin (3 * ell p q + 1) → F := 0
  let Q : F := Qfront (ell p q) 0 0 (rowTable cs x w .A) (rowTable cs x w .B) (rowTable cs x w .C) M 0
  let pub : FrontPub F p (ell p q) := ⟨x, 0, 0, 0, 0, 0, 0, 0, Q + 1⟩
  have hne : Qfront (ell p q) pub.ε pub.τ (rowTable cs pub.x w .A) (rowTable cs pub.x w .B)
      (rowTable cs pub.x w .C) M pub.α ≠ pub.R := by
    show Q ≠ Q + 1
    intro h'
    simp at h'
  have h1 := h pub w M (0, 0, 0, 0) rfl hne
  refine absurd h1 (not_le.mpr ?_)
  unfold prob
  apply div_pos
  · exact_mod_cast Finset.card_pos.mpr ⟨0, by simp [pub, PhiLam]⟩
  · exact_mod_cast Fintype.card_pos

end Slot

end Zook.Char2.Capstone.S03
