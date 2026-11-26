import Zook.Char2.Capstone.Work.S02
import Zook.Char2.Capstone.Work.S03

/-!
# S04 — the composed knowledge-certificate family (every round `1 … k`)

Task S04 ("Compose named knowledge certificates"), against the FROZEN
`Zook.Char2/Capstone/TargetsRev2.lean` rev 6 (namespace `G06R2`):

```
def S04.Target (P : Params F p q) (cs) (b : CodeFam F) (κ : Ledger F p) (ca : CACounts) (ca2 : ℕ) :=
  CodeHyps b P.shape ca ca2 →
    ∀ x r, 1 ≤ r → r ≤ roundsOf p q P.shape → LeafCert P cs b x (roundKind (ell p q) P.shape r) (κ r x)
```

`κ : Ledger F p` is the G06 SLOT "producer V02.decl" (G06.md §"Rule observed": a slot is a
definition to be substituted), i.e. `declaredLedger ca ca2 q P.shape` (integrated V02a; the ledger
`H00`/`H04` hard-code). **The target is NOT true for an arbitrary `κ`**: `not_target_zero` proves
`¬ S04.Target P cs b (fun _ _ => 0) ca ca2` whenever `CodeHyps b P.shape ca ca2` holds (the λ row at
round `ℓ+3` fails at value `0`, S03 `lam_row_zero_false`), and `CodeHyps` is inhabited for every RS
bundle (evidence/S04/FrozenCheck.lean). Delivered (namespace `Zook.Char2.Capstone.S04`):

* `round_cases`      — I02's round partition refined by the frozen kinds: every round
                       `1 ≤ r ≤ k` is exactly one of τ (1), ε (2), α_j (`j+2`), λ (`ℓ+3`), η (`ℓ+4`),
                       fold `(s,j)` (`foldIdx`), switch `s` (`switchIdx`), γ (`blindIdx`), terminal
                       (`termIdx`), with its kind;
* `leafCert_declared`— the per-round certificate at the declared row, each round closed by the
                       integrated lemma for its kind (S02 `cert_tau/eps/alpha`, S03
                       `cert_{lam,eta,fold,switch,gamma,term}_declared`);
* **`target`**       — the FROZEN target at the declared ledger (premises: `CodeHyps` — the frozen
                       premise — and the `Params` field `P.adm`, nothing else);
* `target_of_halves` / `target_iff_halves` — the glue along the partition, for ANY `κ`:
                       `S04 ↔ (CodeHyps → S02) ∧ S03`;
* `target_of_dom`    — every `κ` dominating the PROVED (case-split) column on rounds `1 … k`;
* `target_of_decl`, `target_v02a`, `target_caseSplit`, `just` (= frozen `V02.just`),
  `target_field128`;
* `not_target_zero`  — the slot is load-bearing (zero ledger refuted under `CodeHyps`).

No `sorry`, no `axiom`, no `native_decide`; no new hypothesis.
-/

set_option linter.unusedSectionVars false

open IOPContract
open Zook.Char2.Bsm2
open G06R2
open scoped BigOperators

namespace Zook.Char2.Capstone.S04

/-! ## 1. The round partition with kinds (I02 `partition_all` + kind lemmas) -/

section Partition
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}

/-- **every actual round `1 ≤ r ≤ k` is exactly one phase, with its frozen kind**: rounds `1 … ℓ+2`
by S02 `s02_rounds`; rounds `ℓ+3 … k` by I02 `partition_all` (`levels ≠ []` from `P.adm`) and the
I02 kind lemmas. -/
theorem round_cases (P : Params F p q) {r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ roundsOf p q P.shape) :
    (r = 1 ∧ roundKind (ell p q) P.shape r =
        .commitW1 (P.shape.level0.n * P.shape.level0.m) (ell p q)) ∨
    (r = 2 ∧ roundKind (ell p q) P.shape r = .maskSum) ∨
    (∃ j, 1 ≤ j ∧ j ≤ ell p q ∧ r = j + 2 ∧ roundKind (ell p q) P.shape r = .front j) ∨
    (r = ell p q + 3 ∧ roundKind (ell p q) P.shape r = .commitW2 P.shape.n2) ∨
    (r = ell p q + 4 ∧ roundKind (ell p q) P.shape r = .gadget) ∨
    (∃ s j, s < P.shape.S ∧ 1 ≤ j ∧ j ≤ (P.shape.levelAt s).μ ∧ r = foldIdx (ell p q) P.shape s j ∧
        roundKind (ell p q) P.shape r = .fold s j) ∨
    (∃ s, s + 1 < P.shape.S ∧ r = switchIdx (ell p q) P.shape s ∧
        roundKind (ell p q) P.shape r =
          .switch s ((P.shape.levelAt (s + 1)).n * (P.shape.levelAt (s + 1)).m)
            (P.shape.levelAt s).t (P.shape.levelAt s).n) ∨
    (r = blindIdx (ell p q) P.shape ∧
        roundKind (ell p q) P.shape r = .blinders (P.shape.last.n + P.shape.n2 + 1)) ∨
    (r = termIdx (ell p q) P.shape ∧
        roundKind (ell p q) P.shape r =
          .terminal (P.shape.NS + P.shape.K2) P.shape.last.t P.shape.last.n P.shape.aux.t2
            P.shape.aux.n2) := by
  rcases Nat.lt_or_ge (ell p q + 2) r with hr | hr
  · rcases Zook.Char2.Capstone.I02.partition_all (ell p q) P.shape (Zook.Char2.Capstone.F04.levels_ne_nil P) r
        h1 h2 with h | ⟨s, j, hs, hj1, hj2, rfl⟩ | ⟨s, hs, rfl⟩ | rfl | rfl
    · rcases (show r = ell p q + 3 ∨ r = ell p q + 4 by omega) with rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Zook.Char2.Capstone.I02.roundKind_commitW2 _ _⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Zook.Char2.Capstone.I02.roundKind_gadget _ _⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨s, j, hs, hj1, hj2, rfl, Zook.Char2.Capstone.I02.roundKind_fold _ _ hs hj1 hj2⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨s, hs, rfl, Zook.Char2.Capstone.I02.roundKind_switch _ _ hs⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨rfl, Zook.Char2.Capstone.I02.roundKind_blind _ _⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨rfl, Zook.Char2.Capstone.I02.roundKind_term _ _⟩)))))))
  · rcases Zook.Char2.Capstone.S02.s02_rounds (ell p q) P.shape r h1 hr with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))

/-- the S02 prefix `1 … ℓ+2` lies inside the actual rounds -/
theorem s02_le_roundsOf (P : Params F p q) {r : ℕ} (h : r ≤ ell p q + 2) : r ≤ roundsOf p q P.shape :=
  (Zook.Char2.Capstone.S02.lt_roundsOf p q P.shape r h).le

/-- the λ round `ℓ+3` is an actual round -/
theorem lam_le_roundsOf (P : Params F p q) : ell p q + 3 ≤ roundsOf p q P.shape := by
  have := Zook.Char2.Capstone.I02.length_schedule_eq (ell p q) P.shape
  simp only [roundsOf]
  omega

end Partition

/-! ## 2. Per-round certificates at the declared ledger, each from its kind's integrated lemma -/

section Rounds
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}
variable (P : Params F p q) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
  (ca : CACounts) (ca2 : ℕ)

/-- **round `r`'s leaf certificate at the declared row** `declaredLedger ca ca2 q P.shape r x`,
dispatched along `round_cases`: τ/ε/α_j by S02 (`cert_tau`, `cert_eps`, `cert_alpha`; no code
premise), λ/η/terminal by S03 (`cert_lam_declared`, `cert_eta_declared`, `cert_term_declared`; no
code premise), fold/switch/γ by S03 (`cert_fold_declared`, `cert_switch_declared`,
`cert_gamma_declared`) under `CodeHyps`. -/
theorem leafCert_declared (hC : CodeHyps b P.shape ca ca2) (x : Fin p → F) {r : ℕ} (h1 : 1 ≤ r)
    (h2 : r ≤ roundsOf p q P.shape) :
    LeafCert P cs b x (roundKind (ell p q) P.shape r) (declaredLedger ca ca2 q P.shape r x) := by
  rcases round_cases P h1 h2 with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨j, hj1, hj2, rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
      ⟨s, j, hs, hj1, hj2, rfl, -⟩ | ⟨s, hs, rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact Zook.Char2.Capstone.S02.cert_tau P cs b ca ca2 x
  · exact Zook.Char2.Capstone.S02.cert_eps P cs b ca ca2 x
  · exact Zook.Char2.Capstone.S02.cert_alpha P cs b ca ca2 x j hj1 hj2
  · exact Zook.Char2.Capstone.S03.cert_lam_declared P cs b ca ca2 x
  · exact Zook.Char2.Capstone.S03.cert_eta_declared P cs b ca ca2 x
  · exact Zook.Char2.Capstone.S03.cert_fold_declared P cs b ca ca2 x hC s j hs hj1 hj2
  · exact Zook.Char2.Capstone.S03.cert_switch_declared P cs b ca ca2 x hC s hs
  · exact Zook.Char2.Capstone.S03.cert_gamma_declared P cs b ca ca2 x hC
  · exact Zook.Char2.Capstone.S03.cert_term_declared P cs b ca ca2 x

/-- **FROZEN `G06R2.S04.Target` at the declared ledger** (slot `κ := declaredLedger ca ca2 q P.shape`,
producer V02.decl / V02a), for every finite char-2 field, every `P : Params` (its field `P.adm` is
used for `levels ≠ []`, `Level0Adm`, `StepAdm`, `rad < n`), every constraint system `cs`, every code
family `b` and every CA counts `ca, ca2`. The only premise is the frozen `CodeHyps`. -/
theorem target : G06R2.S04.Target P cs b (declaredLedger ca ca2 q P.shape) ca ca2 :=
  fun hC x _ h1 h2 => leafCert_declared P cs b ca ca2 hC x h1 h2

end Rounds

/-! ## 3. The glue along the partition, for an arbitrary ledger -/

section Glue
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}
variable (P : Params F p q) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
  (κ : Ledger F p) (ca : CACounts) (ca2 : ℕ)

/-- **composition along I02's partition** (any `κ`): the S02 rounds `1 … ℓ+2` and the S03 rounds
`ℓ+3 … k` together cover `1 … k` -/
theorem target_of_halves (h02 : CodeHyps b P.shape ca ca2 → G06R2.S02.Target P cs b κ)
    (h03 : G06R2.S03.Target P cs b κ ca ca2) : G06R2.S04.Target P cs b κ ca ca2 := by
  intro hC x r h1 h2
  rcases Nat.lt_or_ge (ell p q + 2) r with hr | hr
  · exact h03 hC x r (by omega) h2
  · exact h02 hC x r h1 hr

/-- `S04 ↔ (CodeHyps → S02) ∧ S03`, for every ledger (the converse restricts the round range) -/
theorem target_iff_halves :
    G06R2.S04.Target P cs b κ ca ca2 ↔
      ((CodeHyps b P.shape ca ca2 → G06R2.S02.Target P cs b κ) ∧ G06R2.S03.Target P cs b κ ca ca2) := by
  refine ⟨fun h => ⟨fun hC x r h1 h2 => h hC x r h1 (s02_le_roundsOf P h2),
    fun hC x r h1 h2 => h hC x r (by omega) h2⟩, fun h => target_of_halves P cs b κ ca ca2 h.1 h.2⟩

/-- **S04 for every ledger dominating the PROVED (case-split) column** on rounds `1 … k` -/
theorem target_of_dom
    (hdom : ∀ x r, 1 ≤ r → r ≤ roundsOf p q P.shape →
      kappaCaseSplit ca ca2 P.shape (ell p q) (Fintype.card F) (roundKind (ell p q) P.shape r) ≤ κ r x) :
    G06R2.S04.Target P cs b κ ca ca2 := by
  refine target_of_halves P cs b κ ca ca2 (fun _ => ?_)
    (Zook.Char2.Capstone.S03.target_of_dom P cs b κ ca ca2 fun x r h1 h2 => hdom x r (by omega) h2)
  refine Zook.Char2.Capstone.S02.target_of_rows P cs b κ (fun x => ?_) (fun x => ?_) (fun x j hj1 hj2 => ?_)
  · have h := hdom x 1 le_rfl (s02_le_roundsOf P (by omega))
    simpa only [roundKind_one, kappaCaseSplit] using h
  · have h := hdom x 2 (by omega) (s02_le_roundsOf P (by omega))
    simpa only [Zook.Char2.Capstone.I02.roundKind_two, kappaCaseSplit] using h
  · have h := hdom x (j + 2) (by omega) (s02_le_roundsOf P (by omega))
    rw [show roundKind (ell p q) P.shape (j + 2) = .front j by
      rw [show j + 2 = 2 + j by omega]; exact Zook.Char2.Capstone.I02.roundKind_front _ _ hj1 hj2] at h
    simpa only [kappaCaseSplit] using h

/-- the frozen target for every ledger satisfying the frozen declaration `V02.decl` -/
theorem target_of_decl (hdecl : V02.decl P ca ca2 κ) : G06R2.S04.Target P cs b κ ca ca2 := by
  have h : κ = declaredLedger ca ca2 q P.shape := hdecl
  subst h
  exact target P cs b ca ca2

end Glue

/-! ## 4. Instances of the slot -/

section Instances
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}
variable (P : Params F p q) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
  (ca : CACounts) (ca2 : ℕ)

/-- the frozen target at the integrated producer `V02a.declaredLedger` (defeq to the frozen one) -/
theorem target_v02a : G06R2.S04.Target P cs b (V02a.declaredLedger ca ca2 q P.shape) ca ca2 :=
  target P cs b ca ca2

/-- the frozen target at the PROVED (case-split) column, every round `1 … k` -/
theorem target_caseSplit :
    G06R2.S04.Target P cs b
      (fun r _ => kappaCaseSplit ca ca2 P.shape (ell p q) (Fintype.card F) (roundKind (ell p q) P.shape r))
      ca ca2 :=
  target_of_dom P cs b _ ca ca2 fun _ _ _ _ => le_rfl

/-- **the frozen `V02.just`** (every row justified at the proved value, code `P.code`) -/
theorem just : V02.just P cs ca ca2 :=
  target_caseSplit P cs P.code ca ca2

/-- **the ledger slot is load-bearing**: whenever the frozen premise `CodeHyps` holds, the zero
ledger FAILS the frozen target (round `ℓ+3`, kind `commitW2`, the λ row at value `0`). So
`S04.Target P cs b κ ca ca2` is not provable for an arbitrary `κ`; it is proved at the declared
ledger (`target`) and for every ledger dominating the proved column (`target_of_dom`). -/
theorem not_target_zero (hC : CodeHyps b P.shape ca ca2) :
    ¬ G06R2.S04.Target P cs b (fun _ _ => 0) ca ca2 := by
  intro h
  have h3 := h hC 0 (ell p q + 3) (by omega) (lam_le_roundsOf P)
  rw [Zook.Char2.Capstone.I02.roundKind_commitW2] at h3
  exact Zook.Char2.Capstone.S03.lam_row_zero_false P cs b 0 _ h3

end Instances

/-- concrete instance: GF(2^128), declared ledger -/
theorem target_field128 [DecidableEq Zook.Char2.Capstone.Field128] {p q : ℕ}
    (P : Params Zook.Char2.Capstone.Field128 p q)
    (cs : Zook.Char2.Capstone.Generic.ConstraintSystem Zook.Char2.Capstone.Field128 p q)
    (b : CodeFam Zook.Char2.Capstone.Field128) (ca : CACounts) (ca2 : ℕ) :
    G06R2.S04.Target P cs b (declaredLedger ca ca2 q P.shape) ca ca2 :=
  target P cs b ca ca2

end Zook.Char2.Capstone.S04
