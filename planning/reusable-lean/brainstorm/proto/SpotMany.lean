import SeqSteps
import ReadAll

/-! Zook-style switch on the composable path: the prover sends an oracle `f : Fin N → F`; the
challenge picks `t` positions `Q` and weights `ζ`; the next claim is the running value
`Σ_q ζ_q (f(Q_q) − x(Q_q))`. The verifier GATHERS the `t` cells `f(Q_q)` and recomputes the running
value. Tested: FinalLaw by `rfl` through `gather` with accumulation, and the query bound `t`.
The switch round's soundness error is left at the trivial 1: tightening it is not the test. -/
open IOPContract IOPKnowledge StageProgram ObservedVerifier

namespace SpotMany
variable (F : Type) [Field F] [Fintype F] [DecidableEq F] (N t : ℕ) [NeZero N]

def claim0 : Claim where
  State := Fin N → F
  valid _ := true

def claim1 : Claim where
  State := (Fin N → F) × (Fin N → F)
  valid s := decide (s.1 = s.2)

/-- the prover's oracle, paired with the statement -/
def row0 : Reduction (claim0 F N) (claim1 F N) where
  Msg := Fin N → F
  Rand := Unit
  finite := inferInstance
  advance x f _ := (f, x)
  error := 0
  nonneg := le_rfl
  sound s _ h := by simp [claim0] at h

def claimR : Claim where
  State := F
  valid r := decide (r = 0)

/-- the switch: `t` positions and weights; the running value of the differences at those rows -/
def sw : Reduction (claim1 F N) (claimR F) where
  Msg := Unit
  Rand := (Fin t → Fin N) × (Fin t → F)
  finite := inferInstance
  advance s _ c := show F from ∑ q, c.2 q * (s.1 (c.1 q) - s.2 (c.1 q))
  error := 1
  nonneg := zero_le_one
  sound _ _ _ := by
    unfold prob; exact div_le_one_of_le₀ (by exact_mod_cast Finset.card_le_univ _) (Nat.cast_nonneg _)

abbrev proto := Block.seq (.atom (row0 F N)) (.atom (sw F N t))

abbrev len : ℕ → ℕ
  | 1 => N
  | _ => 0
abbrev Rnd : ℕ → Type
  | 2 => (Fin t → Fin N) × (Fin t → F)
  | _ => Unit

instance instRndFintype : (j : ℕ) → Fintype (Rnd F N t j)
  | 0 => inferInstanceAs (Fintype Unit)
  | 1 => inferInstanceAs (Fintype Unit)
  | 2 => inferInstanceAs (Fintype ((Fin t → Fin N) × (Fin t → F)))
  | _+3 => inferInstanceAs (Fintype Unit)

instance instRndNonempty : (j : ℕ) → Nonempty (Rnd F N t j)
  | 0 => ⟨()⟩
  | 1 => ⟨()⟩
  | 2 => ⟨(fun _ => ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩, fun _ => 0)⟩
  | _+3 => ⟨()⟩

def layout : (proto F N t).Layout (ProofString (fun _ => F) (len N)) (Rnd F N t) where
  message
    | 0 => fun f => f
    | 1 => fun _ => ()
    | j+2 => fun _ => cast (by rw [Block.cursor_ge_length _ (by simp [Block.length])]; rfl) ()
  challenge
    | 0 => fun _ => ()
    | 1 => fun c => c
    | j+2 => fun _ => cast (by rw [Block.cursor_ge_length _ (by simp [Block.length])]; rfl) ()
  uniform j hj := by
    simp only [Block.length] at hj
    match j, hj with
    | 0, _ => exact ⟨Equiv.refl _, fun _ => rfl⟩
    | 1, _ => exact ⟨Equiv.refl _, fun _ => rfl⟩

/-- the switch challenge -/
abbrev chal (ρ : Seq (Rnd F N t) (proto F N t).length) : (Fin t → Fin N) × (Fin t → F) :=
  ρ ⟨1, by simp [Block.length]⟩

/-- **The sublinear final read**: gather the `t` queried rows, recompute the running value. -/
def finalRead (x : Fin N → F) (ρ : Seq (Rnd F N t) (proto F N t).length) :
    Expr (Cells (len N) (proto F N t).length) F Bool :=
  (Expr.gather fun q => (Expr.read (⟨0, (chal F N t ρ).1 q⟩ : Cells (len N) 2))).map
    fun a => decide (∑ q, (chal F N t ρ).2 q *
      (a q - x ((chal F N t ρ).1 q)) = 0)

def honest : Block.LocalProver (Fin N → F) (Fin N → F) Unit F (len N) (Rnd F N t) where
  Memory _ := Fin N → F
  initial _ w _ := w
  prepare j m := (match j with
    | 0 => m
    | _+1 => fun k => k.elim0, fun _ => m)

noncomputable abbrev author := (honest F N t).author (fun x => x) (layout F N t) (finalRead F N t)

theorem finalLaw : (author F N t).FinalLaw := fun _ _ _ => rfl

theorem queries : (author F N t).toIOP.QueryComplexity (fun _ _ => t) :=
  (author F N t).queries _ fun x ρ j =>
    (Finset.card_le_card_of_injOn (fun p => (⟨j, p⟩ : Cells (len N) (proto F N t).length))
      (fun p hp => (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2)
      (fun a _ b _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2)).trans
      (Finset.card_biUnion_le.trans
        ((Finset.sum_le_sum fun _ _ => (Finset.card_singleton _).le).trans (by simp)))

omit [NeZero N] in
theorem sw_honest (y : Fin N → F) (c : (Fin t → Fin N) × (Fin t → F)) :
    (show F from (sw F N t).advance (y, y) () c) = 0 :=
  show (∑ q, c.2 q * (y (c.1 q) - y (c.1 q)) : F) = 0 by simp

theorem complete : (author F N t).toIOP.Complete (fun x w => w = x) := by
  refine complete_of_steps (honest F N t) (proto F N t) (layout F N t) _ (finalRead F N t) _ (finalLaw F N t)
    (fun x w j s m => m = w ∧ w = x ∧ (j = 0 → HEq s x) ∧ (j = 1 → HEq s (x, x)) ∧ (j = 2 → HEq s (0 : F)))
    (fun x w c h => ⟨x, HEq.rfl, rfl, h, fun _ => HEq.rfl, nofun, nofun⟩) (fun x w => ?_) ?_
  · intro j hj s m r ⟨hm, hw, h0, h1, _⟩
    simp only [Block.length] at hj
    match j, hj, s with
    | 0, _, s => obtain rfl := eq_of_heq (h0 rfl); subst hm hw; exact ⟨rfl, rfl, nofun, fun _ => HEq.rfl, nofun⟩
    | 1, _, s => obtain rfl := eq_of_heq (h1 rfl); subst hm hw
                 exact ⟨rfl, rfl, nofun, nofun, fun _ => heq_of_eq (sw_honest F N t m _)⟩
  · intro x w s m ⟨s', hs, _, _, _, _, h2⟩
    obtain rfl := eq_of_heq hs; obtain rfl := eq_of_heq (h2 rfl); simp [claimR]

noncomputable def knowledge :=
  (author F N t).knowledge (fun x w => w = x) (fun _ m => m) (by simp [Block.length]) (finalLaw F N t)
    (fun x m h => by
      have : (claim1 F N).valid ((row0 F N).advance x m ()) = false := by simp [claim1, row0, h]
      exact IOPKnowledge.Conditioning.prob_le_of_false (fun _ => this) le_rfl)
end SpotMany
#print axioms SpotMany.finalLaw
#print axioms SpotMany.queries
#print axioms SpotMany.complete
#print axioms SpotMany.knowledge
