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

open IOPContract
open Zook.Char2.Bsm2
open G06R2
open scoped BigOperators

namespace Zook.Char2.Capstone.S03

/-- the round kinds of the S02 prefix (rounds `1 … ℓ+2`: τ, ε, α_j); S03 never meets them -/
def IsFrontKind : RoundKind → Prop
  | .commitW1 _ _ => True
  | .maskSum => True
  | .front _ => True
  | _ => False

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

/-- **λ row** (round `ℓ+3`, kind `commitW2`). If the claim before λ is false (`Q'(α) ≠ R`, for
ARBITRARY decoded `w', M', aux'`), `Pr_λ[Φ'(λ) = 0] ≤ 2/|F|` (R08.1, characteristic two). -/
theorem leaf_lam (c : ℕ) {κr : ℚ} (hκ : 2 / (Fintype.card F : ℚ) ≤ κr) :
    LeafCert P cs b x (.commitW2 c) κr := by
  intro pub w M aux _ hne
  exact (Zook.Char2.Capstone.R08.lam_holds cs pub w M aux hne).trans hκ

/-- **η row** (round `ℓ+4`, kind `gadget`). If `Φ'(λ) ≠ 0` for the decoded `(W1, W2)` messages
(arbitrary `f1, f2`, adaptive `(T, U)` inside `pub`), the batched linking claim (R07 I4) holds for
`≤ 2` values of η: `≤ 2/|F|` (R08.2; `Level0Adm` from `P.adm`). -/
theorem leaf_eta {κr : ℚ} (hκ : 2 / (Fintype.card F : ℚ) ≤ κr) :
    LeafCert P cs b x .gadget κr := by
  intro pub f1 f2 _ hne
  exact (Zook.Char2.Capstone.R08.eta_holds cs P.shape (Zook.Char2.Capstone.F04.level0Adm P) pub f1 f2
    hne).trans hκ

/-- **fold row** `(s, j)` (Theorem F^sm). U and CA at width `2^(μ−j)` of level `s` from `CodeHyps`;
bound `max(ca l 2^(μ−j), 2)/|F|` (C06). Vacuous outside `s < S`, `1 ≤ j ≤ μ_s`. -/
theorem leaf_fold (hC : CodeHyps b P.shape ca ca2) (s j : ℕ) {κr : ℚ}
    (hκ : ((max (ca (P.shape.levelAt s) (2 ^ ((P.shape.levelAt s).μ - j))) 2 : ℕ) : ℚ) /
      (Fintype.card F : ℚ) ≤ κr) :
    LeafCert P cs b x (.fold s j) κr := by
  intro hs
  rw [levelAt_eq_get P.shape s hs] at hκ
  cases j with
  | zero =>
    intro _ hj1
    exact absurd hj1 (by omega)
  | succ j' =>
    intro l _ hjμ O k M θs c' run msg hlen hnot
    obtain ⟨-, hU, -, hCA⟩ := hC.1 l (List.get_mem P.shape.levels ⟨s, hs⟩)
    have hlen' : θs.length = j' := by simpa using hlen
    have hnot' : ¬ DClaim b l j' (l.μ - (j' + 1) + 1) O k M θs c' run := by simpa using hnot
    exact (Zook.Char2.Capstone.C06.prob_fold_le b l j' (l.μ - (j' + 1)) _ (by omega) hU
      (hCA j' (by omega)) O k M θs c' run msg hlen' hnot').trans hκ

/-- **switch row** `s → s+1` (Theorem SW with pads). `StepAdm` from `P.adm` (F04), U of level `s+1`
from `CodeHyps`; bound `(A/n)^t (1 − 1/|F|) + 1/|F|` over `(Q, ζ)` with replacement (C06).
Vacuous unless `s + 1 < S`. -/
theorem leaf_switch (hC : CodeHyps b P.shape ca ca2) (s c t : ℕ) (n : ℕ+) {κr : ℚ}
    (hκ : ((agreeA (P.shape.levelAt s).n (P.shape.levelAt s).rad : ℚ) / ((P.shape.levelAt s).n : ℕ)) ^
        (P.shape.levelAt s).t * (1 - 1 / (Fintype.card F : ℚ)) + 1 / (Fintype.card F : ℚ) ≤ κr) :
    LeafCert P cs b x (.switch s c t n) κr := by
  intro h
  rw [levelAt_eq_get P.shape s (Nat.lt_of_succ_lt h)] at hκ
  intro l l' Onext Fs k' c0 run hnot
  have hU' : (levelCode b l').U := (hC.1 l' (List.get_mem P.shape.levels ⟨s + 1, h⟩)).2.1
  have hstep : StepAdm l l' := Zook.Char2.Capstone.F04.stepAdm P ⟨s, Nat.lt_of_succ_lt h⟩ h
  exact (Zook.Char2.Capstone.C06.switch_holds b l l' hstep hU' Onext Fs k' c0 run hnot).trans hκ

/-- **γ row** (round `k−1`, kind `blinders`; Lemma N6′). U and CA(width 1) of the last level code
and of the `W2` code from `CodeHyps` (`auxCode` = `codeAt` for U/CA, C06); bound
`max(ca last 1, ca2, 1)/|F|`. -/
theorem leaf_gamma (hC : CodeHyps b P.shape ca ca2) (c : ℕ) {κr : ℚ}
    (hκ : ((max (max (ca P.shape.last 1) ca2) 1 : ℕ) : ℚ) / (Fintype.card F : ℚ) ≤ κr) :
    LeafCert P cs b x (.blinders c) κr := by
  intro Ga Fw G2 W2 k' σ2 μ' run hpre
  exact (Zook.Char2.Capstone.C06.prob_gamma_le b P.shape.last P.shape.aux.n2 P.shape.K2 P.shape.aux.rad2
    (ca P.shape.last 1) ca2 (hC.1 _ (Zook.Char2.Capstone.F04.last_mem P)).2.1 hC.2.2.2.1 hC.2.1
    hC.2.2.2.2.2 Ga Fw G2 W2 k' σ2 μ' run hpre).trans hκ

/-- **terminal row** (round `k`; TERM). No code hypothesis; bound `max((A/n)^t, (A2/n2)^t2)` over the
two spot-check tuples with replacement (C06). -/
theorem leaf_term (c t : ℕ) (n : ℕ+) (t2 : ℕ) (n2 : ℕ+) {κr : ℚ}
    (hκ : max (((agreeA P.shape.last.n P.shape.last.rad : ℚ) / (P.shape.last.n : ℕ)) ^ P.shape.last.t)
      (((agreeA P.shape.aux.n2 P.shape.aux.rad2 : ℚ) / (P.shape.aux.n2 : ℕ)) ^ P.shape.aux.t2) ≤ κr) :
    LeafCert P cs b x (.terminal c t n t2 n2) κr := by
  intro Ga Fw G2 W2 k' σ2 μ' γ run ua u2 hnot
  exact (Zook.Char2.Capstone.C06.term_holds b P.shape.last P.shape.aux.n2 P.shape.K2 P.shape.aux.rad2
    P.shape.aux.t2 Ga Fw G2 W2 k' σ2 μ' γ run ua u2 hnot).trans hκ

/-- **every non-front kind**: `LeafCert` at any row value `≥` the proved (case-split) row -/
theorem leafCert_of_caseSplit (hC : CodeHyps b P.shape ca ca2) (k : RoundKind) (hk : ¬ IsFrontKind k)
    {κr : ℚ} (hκ : kappaCaseSplit ca ca2 P.shape (ell p q) (Fintype.card F) k ≤ κr) :
    LeafCert P cs b x k κr := by
  cases k with
  | commitW1 => exact absurd trivial hk
  | maskSum => exact absurd trivial hk
  | front => exact absurd trivial hk
  | commitW2 c => exact leaf_lam P cs b x c hκ
  | gadget => exact leaf_eta P cs b x hκ
  | fold s j => exact leaf_fold P cs b ca ca2 x hC s j hκ
  | switch s c t n => exact leaf_switch P cs b ca ca2 x hC s c t n hκ
  | blinders c => exact leaf_gamma P cs b ca ca2 x hC c hκ
  | terminal c t n t2 n2 => exact leaf_term P cs b x c t n t2 n2 hκ
  | barrier => trivial

end Leaves

/-! ## 4. Round coverage: rounds `ℓ+3 … k` carry only S03 kinds (I02) -/

section Coverage
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}

/-- every actual round `ℓ+3 ≤ r ≤ k` is λ, η, a fold, a switch, γ or terminal (I02 `partition_all`
+ kind lemmas; `levels ≠ []` from `P.adm`) -/
theorem roundKind_not_front (P : Params F p q) {r : ℕ} (h1 : ell p q + 3 ≤ r)
    (h2 : r ≤ roundsOf p q P.shape) : ¬ IsFrontKind (roundKind (ell p q) P.shape r) := by
  rcases Zook.Char2.Capstone.I02.partition_all (ell p q) P.shape (Zook.Char2.Capstone.F04.levels_ne_nil P) r
      (by omega) h2 with h | ⟨s, j, hs, hj1, hj2, rfl⟩ | ⟨s, hs, rfl⟩ | rfl | rfl
  · rcases (show r = ell p q + 3 ∨ r = ell p q + 4 by omega) with rfl | rfl
    · rw [Zook.Char2.Capstone.I02.roundKind_commitW2]; exact id
    · rw [Zook.Char2.Capstone.I02.roundKind_gadget]; exact id
  · rw [Zook.Char2.Capstone.I02.roundKind_fold _ _ hs hj1 hj2]; exact id
  · rw [Zook.Char2.Capstone.I02.roundKind_switch _ _ hs]; exact id
  · rw [Zook.Char2.Capstone.I02.roundKind_blind]; exact id
  · rw [Zook.Char2.Capstone.I02.roundKind_term]; exact id

end Coverage

/-! ## 5. The frozen target -/

section Target
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}

/-- **S03 for every dominating ledger**: if `κ r x` is at least the proved (case-split) row on every
round `ℓ+3 … k`, the frozen `S03.Target` holds. -/
theorem target_of_dom (P : Params F p q) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (b : CodeFam F) (κ : Ledger F p) (ca : CACounts) (ca2 : ℕ)
    (hdom : ∀ x r, ell p q + 3 ≤ r → r ≤ roundsOf p q P.shape →
      kappaCaseSplit ca ca2 P.shape (ell p q) (Fintype.card F) (roundKind (ell p q) P.shape r) ≤ κ r x) :
    G06R2.S03.Target P cs b κ ca ca2 :=
  fun hC x r h1 h2 =>
    leafCert_of_caseSplit P cs b ca ca2 x hC _ (roundKind_not_front P h1 h2) (hdom x r h1 h2)

/-- **the frozen target at the DECLARED ledger** (slot `κ := declaredLedger ca ca2 q P.shape`,
producer V02.decl / V02a; the ledger `H00`/`H04` hard-code). -/
theorem target (P : Params F p q) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (b : CodeFam F) (ca : CACounts) (ca2 : ℕ) :
    G06R2.S03.Target P cs b (declaredLedger ca ca2 q P.shape) ca ca2 :=
  target_of_dom P cs b _ ca ca2 fun _ _ _ _ => caseSplit_le_profile P ca ca2 _

/-- the frozen target for every ledger satisfying the frozen declaration `V02.decl` -/
theorem target_of_decl (P : Params F p q) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (b : CodeFam F) (κ : Ledger F p) (ca : CACounts) (ca2 : ℕ) (hdecl : V02.decl P ca ca2 κ) :
    G06R2.S03.Target P cs b κ ca ca2 := by
  have h : κ = declaredLedger ca ca2 q P.shape := hdecl
  subst h
  exact target P cs b ca ca2

/-- the frozen target at the integrated producer `V02a.declaredLedger` (defeq to the frozen one) -/
theorem target_v02a (P : Params F p q) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (b : CodeFam F) (ca : CACounts) (ca2 : ℕ) :
    G06R2.S03.Target P cs b (V02a.declaredLedger ca ca2 q P.shape) ca ca2 :=
  target P cs b ca ca2

/-- the frozen target at the PROVED (case-split) column: the S03 rounds of `V02.just` -/
theorem target_caseSplit (P : Params F p q) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (b : CodeFam F) (ca : CACounts) (ca2 : ℕ) :
    G06R2.S03.Target P cs b
      (fun r _ => kappaCaseSplit ca ca2 P.shape (ell p q) (Fintype.card F) (roundKind (ell p q) P.shape r))
      ca ca2 :=
  target_of_dom P cs b _ ca ca2 fun _ _ _ _ => le_rfl

end Target

/-- concrete instance: GF(2^128), declared ledger -/
theorem target_field128 [DecidableEq Zook.Char2.Capstone.Field128] {p q : ℕ}
    (P : Params Zook.Char2.Capstone.Field128 p q)
    (cs : Zook.Char2.Capstone.Generic.ConstraintSystem Zook.Char2.Capstone.Field128 p q)
    (b : CodeFam Zook.Char2.Capstone.Field128) (ca : CACounts) (ca2 : ℕ) :
    G06R2.S03.Target P cs b (declaredLedger ca ca2 q P.shape) ca ca2 :=
  target P cs b ca ca2

/-! ## 6. Per-stage families (G06.md §9), at the frozen round indices -/

section Stages
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}
variable (P : Params F p q) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
  (ca : CACounts) (ca2 : ℕ) (x : Fin p → F)

/-- λ, round `ℓ+3`, proved value `2/|F|` (no code hypothesis) -/
theorem cert_lam :
    LeafCert P cs b x (roundKind (ell p q) P.shape (ell p q + 3)) (2 / (Fintype.card F : ℚ)) := by
  rw [Zook.Char2.Capstone.I02.roundKind_commitW2]
  exact leaf_lam P cs b x _ le_rfl

/-- η, round `ℓ+4`, proved value `2/|F|` (no code hypothesis) -/
theorem cert_eta :
    LeafCert P cs b x (roundKind (ell p q) P.shape (ell p q + 4)) (2 / (Fintype.card F : ℚ)) := by
  rw [Zook.Char2.Capstone.I02.roundKind_gadget]
  exact leaf_eta P cs b x le_rfl

/-- fold `(s, j)`, round `foldIdx s j`, proved value `max(ca l 2^(μ−j), 2)/|F|` -/
theorem cert_fold (hC : CodeHyps b P.shape ca ca2) (s j : ℕ) (hs : s < P.shape.S) (h1 : 1 ≤ j)
    (h2 : j ≤ (P.shape.levelAt s).μ) :
    LeafCert P cs b x (roundKind (ell p q) P.shape (foldIdx (ell p q) P.shape s j))
      (((max (ca (P.shape.levelAt s) (2 ^ ((P.shape.levelAt s).μ - j))) 2 : ℕ) : ℚ) /
        (Fintype.card F : ℚ)) := by
  rw [Zook.Char2.Capstone.I02.roundKind_fold _ _ hs h1 h2]
  exact leaf_fold P cs b ca ca2 x hC s j le_rfl

/-- switch `s → s+1`, round `switchIdx s`, proved value `(A/n)^t (1 − 1/|F|) + 1/|F|` -/
theorem cert_switch (hC : CodeHyps b P.shape ca ca2) (s : ℕ) (hs : s + 1 < P.shape.S) :
    LeafCert P cs b x (roundKind (ell p q) P.shape (switchIdx (ell p q) P.shape s))
      (((agreeA (P.shape.levelAt s).n (P.shape.levelAt s).rad : ℚ) / ((P.shape.levelAt s).n : ℕ)) ^
        (P.shape.levelAt s).t * (1 - 1 / (Fintype.card F : ℚ)) + 1 / (Fintype.card F : ℚ)) := by
  rw [Zook.Char2.Capstone.I02.roundKind_switch _ _ hs]
  exact leaf_switch P cs b ca ca2 x hC s _ _ _ le_rfl

/-- γ, round `blindIdx = k − 1`, proved value `max(ca last 1, ca2, 1)/|F|` -/
theorem cert_gamma (hC : CodeHyps b P.shape ca ca2) :
    LeafCert P cs b x (roundKind (ell p q) P.shape (blindIdx (ell p q) P.shape))
      (((max (max (ca P.shape.last 1) ca2) 1 : ℕ) : ℚ) / (Fintype.card F : ℚ)) := by
  rw [Zook.Char2.Capstone.I02.roundKind_blind]
  exact leaf_gamma P cs b ca ca2 x hC _ le_rfl

/-- terminal, round `termIdx = k`, proved value `max((A/n)^t, (A2/n2)^t2)` (no code hypothesis) -/
theorem cert_term :
    LeafCert P cs b x (roundKind (ell p q) P.shape (termIdx (ell p q) P.shape))
      (max (((agreeA P.shape.last.n P.shape.last.rad : ℚ) / (P.shape.last.n : ℕ)) ^ P.shape.last.t)
        (((agreeA P.shape.aux.n2 P.shape.aux.rad2 : ℚ) / (P.shape.aux.n2 : ℕ)) ^ P.shape.aux.t2)) := by
  rw [Zook.Char2.Capstone.I02.roundKind_term]
  exact leaf_term P cs b x _ _ _ _ _ le_rfl

/-- λ at the declared ledger -/
theorem cert_lam_declared :
    LeafCert P cs b x (roundKind (ell p q) P.shape (ell p q + 3))
      (declaredLedger ca ca2 q P.shape (ell p q + 3) x) := by
  show LeafCert P cs b x _ (kappaProfile ca ca2 P.shape (ell p q) (Fintype.card F)
    (roundKind (ell p q) P.shape (ell p q + 3)))
  rw [Zook.Char2.Capstone.I02.roundKind_commitW2]
  exact leaf_lam P cs b x _ le_rfl

/-- η at the declared ledger -/
theorem cert_eta_declared :
    LeafCert P cs b x (roundKind (ell p q) P.shape (ell p q + 4))
      (declaredLedger ca ca2 q P.shape (ell p q + 4) x) := by
  show LeafCert P cs b x _ (kappaProfile ca ca2 P.shape (ell p q) (Fintype.card F)
    (roundKind (ell p q) P.shape (ell p q + 4)))
  rw [Zook.Char2.Capstone.I02.roundKind_gadget]
  exact leaf_eta P cs b x le_rfl

/-- fold `(s, j)` at the declared ledger -/
theorem cert_fold_declared (hC : CodeHyps b P.shape ca ca2) (s j : ℕ) (hs : s < P.shape.S)
    (h1 : 1 ≤ j) (h2 : j ≤ (P.shape.levelAt s).μ) :
    LeafCert P cs b x (roundKind (ell p q) P.shape (foldIdx (ell p q) P.shape s j))
      (declaredLedger ca ca2 q P.shape (foldIdx (ell p q) P.shape s j) x) := by
  show LeafCert P cs b x _ (kappaProfile ca ca2 P.shape (ell p q) (Fintype.card F)
    (roundKind (ell p q) P.shape (foldIdx (ell p q) P.shape s j)))
  rw [Zook.Char2.Capstone.I02.roundKind_fold _ _ hs h1 h2]
  exact leaf_fold P cs b ca ca2 x hC s j (caseSplit_le_profile P ca ca2 (.fold s j))

/-- switch `s → s+1` at the declared ledger -/
theorem cert_switch_declared (hC : CodeHyps b P.shape ca ca2) (s : ℕ) (hs : s + 1 < P.shape.S) :
    LeafCert P cs b x (roundKind (ell p q) P.shape (switchIdx (ell p q) P.shape s))
      (declaredLedger ca ca2 q P.shape (switchIdx (ell p q) P.shape s) x) := by
  show LeafCert P cs b x _ (kappaProfile ca ca2 P.shape (ell p q) (Fintype.card F)
    (roundKind (ell p q) P.shape (switchIdx (ell p q) P.shape s)))
  rw [Zook.Char2.Capstone.I02.roundKind_switch _ _ hs]
  exact leaf_switch P cs b ca ca2 x hC s _ _ _ (caseSplit_le_profile P ca ca2 (.switch s _ _ _))

/-- γ at the declared ledger -/
theorem cert_gamma_declared (hC : CodeHyps b P.shape ca ca2) :
    LeafCert P cs b x (roundKind (ell p q) P.shape (blindIdx (ell p q) P.shape))
      (declaredLedger ca ca2 q P.shape (blindIdx (ell p q) P.shape) x) := by
  show LeafCert P cs b x _ (kappaProfile ca ca2 P.shape (ell p q) (Fintype.card F)
    (roundKind (ell p q) P.shape (blindIdx (ell p q) P.shape)))
  rw [Zook.Char2.Capstone.I02.roundKind_blind]
  exact leaf_gamma P cs b ca ca2 x hC _ (caseSplit_le_profile P ca ca2 (.blinders _))

/-- terminal at the declared ledger -/
theorem cert_term_declared :
    LeafCert P cs b x (roundKind (ell p q) P.shape (termIdx (ell p q) P.shape))
      (declaredLedger ca ca2 q P.shape (termIdx (ell p q) P.shape) x) := by
  show LeafCert P cs b x _ (kappaProfile ca ca2 P.shape (ell p q) (Fintype.card F)
    (roundKind (ell p q) P.shape (termIdx (ell p q) P.shape)))
  rw [Zook.Char2.Capstone.I02.roundKind_term]
  exact leaf_term P cs b x _ _ _ _ _ (caseSplit_le_profile P ca ca2 (.terminal _ _ _ _ _))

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
