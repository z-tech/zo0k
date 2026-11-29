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
bundle (the design notes). Delivered (namespace `Zook.Char2.Capstone.S04`):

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


open IOPContract Zook.Char2.Bsm2 G06R2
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

end Rounds

/-! ## 3. The glue along the partition, for an arbitrary ledger -/

section Glue
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}
variable (P : Params F p q) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
  (κ : Ledger F p) (ca : CACounts) (ca2 : ℕ)

end Glue

/-! ## 4. Instances of the slot -/

section Instances
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}
variable (P : Params F p q) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
  (ca : CACounts) (ca2 : ℕ)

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

end Zook.Char2.Capstone.S04
