import Zook.Char2.Capstone.Work.M02

/-!
# M03 — the explicit, finite, witness-free simulator `S^sm` (Interfaces REVISION 2, rev 3)

Task M03 ("Define finite witness-free simulator"), against the FROZEN
`Zook.Char2/Capstone/TargetsRev2.lean` (namespace `G06R2.M03`: simulator form `simOf`, slot target
`Target`, rev 3 with explicit `[CharP F 2]`).

Delivered (namespace `Zook.Char2.Capstone.M03`).

1. **Simulator coins** `SimRand F p q sh := Chals F p q sh × SimCoins F (ell p q) sh`: finite and
   nonempty (instances), cardinality `|Chals| · |F|^simDim` (`card_simRand`). They are drawn
   uniformly by the contract's `prob`; the challenge half has exactly the verifier's challenge law
   (`prob_chals`). No rejection sampling: every coin value is used.
2. **The SPEC v3.3 §7.4 algorithm, step by step** (`simSteps`): canonicalize repeated query slots
   (`M02.canon`), build the witness-free virtual proof `Ψ` (`M02.psi b cs`: uniform core cells, the
   verifier's own recomputation `run, k', σ2, z_q`, derived cells `G_a, G2, µ'`), run the verifier's
   own read program on it and return `(x, ρ, answers)`.
3. **The simulator** `sim b cs verifier : (Fin p → F) → SimRand F p q sh → View …` (statement
   only; no witness argument, by type), and **`target`**: the frozen `G06R2.M03.Target` at the M02
   slots `Psi := M02.psi b cs`, `canon := M02.canon` (by `rfl`). `sim_eq_steps`: `sim` IS the §7.4
   algorithm.
4. **Structural facts**: statement/challenge components (`sim_stmt`, `sim_chals`), totality on every
   statement (satisfiable or not; `sim_total`), canonicalization invisible to the output
   (`sim_canon`, `sim_answers`), the virtual proof carries exactly the canonical uniform core vector
   in its core cells (`coreOf_virtual`), unread cells are not simulated (`virtual_hidden`), the
   output is the M02 history projection of the virtual proof (`sim_eq_projectView`, premise P01.reads).
5. **Reachable-prefix support**: `support x`, `chalPrefix`, `reachablePrefix x i`; every challenge
   prefix (indeed every full challenge sequence) is reachable for every statement
   (`reachablePrefix_eq_univ`, `sim_chals_surjective`): the simulator never conditions on, or
   rejects, a challenge value.

**Witness-freeness, precisely.** By type, `sim` receives only the public statement `x`, the public
code family `b`, the public constraint system `cs` and the verifier slot. That is ALL the type
gives: the contract has no efficiency clause, so the type alone would not stop an arbitrary `Psi`
from computing a witness from `(cs, x)` by search (G06 review, M03 CONCERN). Here `Psi` is NOT free:
it is M02's explicit SPEC §7.4/§9 algebra `M02.psi` (readY, frontRun/sigma1/muBatch/foldStep/
switchKernel/sigma2Next recomputation, `enc`), which performs no search; this is checked
syntactically in `evidence/M03/Audit.lean` (the transitive definition closure of `sim` mentions no
satisfiability predicate/decision procedure and no choice operator). The full efficiency claim is
the B01/H02 audit item and is not claimed here.

No `sorry`, no `axiom`, no `native_decide`.
-/

set_option linter.unusedSectionVars false

open IOPContract
open Zook.Char2.Bsm2
open G06R2

namespace Zook.Char2.Capstone.M03

open Zook.Char2.Capstone.M02 (psi canon coreOf readList history answersOfHistory projectView hidden)

/-! ## 1. Simulator coins -/

/-- the simulator's random bits: fresh verifier challenges and the uniform core vector `Y` -/
abbrev SimRand (F : Type) [Field F] [Fintype F] [DecidableEq F] (p q : ℕ) (sh : Shape) : Type :=
  Chals F p q sh × SimCoins F (ell p q) sh

/-- the simulator's output type (Review's `View` of the frozen IOP shape) -/
abbrev SimView (F : Type) [Field F] [Fintype F] [DecidableEq F] (p q : ℕ) (sh : Shape) : Type :=
  View (Fin p → F) (fun _ => F) (len p q sh) (Rand F p q sh) (roundsOf p q sh)

section Coins
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}

instance instFintypeSimRand : Fintype (SimRand F p q sh) := inferInstance

/-- the explicit all-zero core vector witnesses nonemptiness of `SimCoins` -/
instance instNonemptySimCoins : Nonempty (SimCoins F (ell p q) sh) :=
  ⟨(fun _ => 0, (0, 0), fun _ _ _ => 0, fun _ _ => (0, 0), fun _ => 0, fun _ => 0, fun _ => 0)⟩

/-- every round's challenge set is nonempty (`RoundKind.instNonemptyChal`) -/
instance instNonemptyChals : Nonempty (Chals F p q sh) :=
  ⟨fun j => Classical.arbitrary ((roundKind (ell p q) sh (j.val + 1)).Chal F)⟩

instance instNonemptySimRand : Nonempty (SimRand F p q sh) :=
  ⟨(Classical.arbitrary (Chals F p q sh), Classical.arbitrary (SimCoins F (ell p q) sh))⟩

theorem card_simRand_pos : 0 < Fintype.card (SimRand F p q sh) := Fintype.card_pos

/-- `|SimRand| = |Chals| · |F|^simDim` (finitely many fresh uniform coordinates) -/
theorem card_simRand :
    Fintype.card (SimRand F p q sh) =
      Fintype.card (Chals F p q sh) * Fintype.card F ^ M02.simDim (ell p q) sh := by
  rw [Fintype.card_prod, M02.card_simCoins]

/-- the challenge half of the simulator coins has exactly the verifier's (uniform) challenge law -/
theorem prob_chals (ev : Chals F p q sh → Bool) :
    prob (fun ρy : SimRand F p q sh => ev ρy.1) = prob ev := by
  unfold prob
  have hf : (Finset.univ.filter fun ρy : SimRand F p q sh => ev ρy.1 = true) =
      (Finset.univ.filter fun ρ => ev ρ = true) ×ˢ (Finset.univ : Finset (SimCoins F (ell p q) sh)) := by
    ext ⟨ρ, y⟩; simp
  have hB : (0 : ℚ) < Fintype.card (SimCoins F (ell p q) sh) := by exact_mod_cast Fintype.card_pos
  rw [hf, Finset.card_product, Finset.card_univ, Fintype.card_prod (Chals F p q sh)
    (SimCoins F (ell p q) sh), Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ (ne_of_gt hB)]

end Coins

/-! ## 2. The SPEC §7.4 algorithm and the simulator -/

section Sim
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}

/-- **SPEC v3.3 §7.4 `S^sm(x; ρ, Y)`, step by step.** Inputs: public code family `b`, public
constraint system `cs`, the verifier slot (P01), the statement `x` and the coins `(ρ, Y)`. -/
def simSteps (b : CodeFam F) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (verifier : QueryFn F p q sh) (x : Fin p → F) (ρy : SimRand F p q sh) : SimView F p q sh :=
  -- fresh challenges and the uniform core vector
  let ρ := ρy.1
  -- canonicalization of repeated query positions (first occurrence wins)
  let Y := canon ρ ρy.2
  -- the witness-free virtual proof: uniform core cells, verifier recomputation, G_a, G2, µ'
  let pf := psi b cs x ρ Y
  -- the verifier's own read program on the virtual proof
  let ans := ((verifier x ρ).run pf).2
  (x, ρ, ans)

/-- **The named simulator `S^sm`**: the frozen form `M03.simOf` at the M02 slots. Statement only,
no witness argument (by type); finite nonempty coins `SimRand`; total. -/
def sim (b : CodeFam F) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (verifier : QueryFn F p q sh) : (Fin p → F) → SimRand F p q sh → SimView F p q sh :=
  G06R2.M03.simOf verifier (psi b cs) canon

/-- **M03 (frozen `G06R2.M03.Target`, rev 3)** at the M02 slots `Psi := psi b cs`, `canon`. -/
theorem target [CharP F 2] (b : CodeFam F) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (verifier : QueryFn F p q sh) :
    G06R2.M03.Target (sim b cs verifier) verifier (psi b cs) canon :=
  rfl

/-- the simulator IS the SPEC §7.4 algorithm -/
theorem sim_eq_steps (b : CodeFam F) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (verifier : QueryFn F p q sh) : sim b cs verifier = simSteps b cs verifier :=
  rfl

variable (b : CodeFam F) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
  (verifier : QueryFn F p q sh)

/-- totality: an output for EVERY statement (satisfiable or not) and every coin value; no
rejection, no failure branch -/
theorem sim_total (x : Fin p → F) (ρy : SimRand F p q sh) : ∃ v, sim b cs verifier x ρy = v :=
  ⟨_, rfl⟩

theorem sim_stmt (x : Fin p → F) (ρy : SimRand F p q sh) : (sim b cs verifier x ρy).1 = x := rfl

theorem sim_chals (x : Fin p → F) (ρy : SimRand F p q sh) :
    (sim b cs verifier x ρy).2.1 = ρy.1 := rfl

/-- canonicalization is invisible to the output (`Ψ` reads first slots only, `M02.psi_canon`) -/
theorem sim_answers (x : Fin p → F) (ρ : Chals F p q sh) (y : SimCoins F (ell p q) sh) :
    (sim b cs verifier x (ρ, y)).2.2 = ((verifier x ρ).run (psi b cs x ρ y)).2 := by
  simp only [sim, G06R2.M03.simOf, M02.psi_canon]

theorem sim_canon (x : Fin p → F) (ρ : Chals F p q sh) (y : SimCoins F (ell p q) sh) :
    sim b cs verifier x (ρ, canon ρ y) = sim b cs verifier x (ρ, y) := by
  simp only [sim, G06R2.M03.simOf, M02.canon_idem]

/-- the virtual proof carries exactly the canonical uniform core vector in its core cells
(the `Y`-cells of SPEC §9 are uniform coordinates, not functions of a witness) -/
theorem coreOf_virtual (x : Fin p → F) (ρ : Chals F p q sh) (y : SimCoins F (ell p q) sh) :
    coreOf ρ (psi b cs x ρ (canon ρ y)) = canon ρ y := by
  rw [M02.coreOf_psi, M02.canon_idem]

/-- unread (never revealed) cells of the virtual proof are not simulated: they are `0` -/
theorem virtual_hidden (hne : sh.levels ≠ []) (x : Fin p → F) (ρ : Chals F p q sh)
    (y : SimCoins F (ell p q) sh) (j : Fin (roundsOf p q sh)) (pos : Fin (len p q sh (j.val + 1)))
    (hpos : pos.val ∈ hidden ρ (j.val + 1)) : psi b cs x ρ (canon ρ y) j pos = 0 :=
  M02.psi_hidden _ _ _ _ _ hne j pos ((M02.mem_hidden ρ j pos).1 hpos)

/-- the output is the M02 history projection of the virtual proof (premise: the verifier reads
within `M02.readList`, producer P01 `reads`) -/
theorem sim_eq_projectView [CharP F 2]
    (hreads : ∀ x ρ, ReadsWithin (readList ρ) (verifier x ρ)) (x : Fin p → F)
    (ρ : Chals F p q sh) (y : SimCoins F (ell p q) sh) :
    sim b cs verifier x (ρ, y) =
      projectView verifier x ρ (answersOfHistory (history ρ (psi b cs x ρ (canon ρ y)))) :=
  M02.simOf_eq_projectView verifier hreads (psi b cs) x ρ y

end Sim

/-! ## 3. Support and reachable prefixes -/

section Support
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}
variable (b : CodeFam F) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
  (verifier : QueryFn F p q sh)

/-- the support of the simulated view at statement `x` -/
def support (x : Fin p → F) : Set (SimView F p q sh) := Set.range (sim b cs verifier x)

/-- the challenge prefix `(ρ₁, …, ρᵢ)` of a view -/
def chalPrefix (v : SimView F p q sh) (i : ℕ) (h : i ≤ roundsOf p q sh) : Seq (Rand F p q sh) i :=
  Seq.take v.2.1 i h

/-- challenge prefixes reachable by the simulator at statement `x` -/
def reachablePrefix (x : Fin p → F) (i : ℕ) (h : i ≤ roundsOf p q sh) : Set (Seq (Rand F p q sh) i) :=
  {π | ∃ v ∈ support b cs verifier x, chalPrefix v i h = π}

theorem support_stmt (x : Fin p → F) {v : SimView F p q sh} (hv : v ∈ support b cs verifier x) :
    v.1 = x := by
  obtain ⟨ρy, rfl⟩ := hv; rfl

/-- every full challenge sequence occurs in the simulated view, at every statement -/
theorem sim_chals_surjective (x : Fin p → F) :
    Function.Surjective (fun ρy : SimRand F p q sh => (sim b cs verifier x ρy).2.1) :=
  fun ρ => ⟨(ρ, Classical.arbitrary _), rfl⟩

/-- **every challenge prefix is reachable** (fresh challenges; no conditioning, no rejection) -/
theorem reachablePrefix_eq_univ (x : Fin p → F) (i : ℕ) (h : i ≤ roundsOf p q sh) :
    reachablePrefix b cs verifier x i h = Set.univ := by
  refine Set.eq_univ_of_forall fun π => ?_
  let ρ : Chals F p q sh := Seq.glue π (fun _ _ => Classical.arbitrary _)
  refine ⟨sim b cs verifier x (ρ, Classical.arbitrary _), ⟨_, rfl⟩, ?_⟩
  funext j
  simp only [chalPrefix, Seq.take, sim, G06R2.M03.simOf, ρ, Seq.glue]
  exact dite_eq_left_of_eq_true (eq_true (show j.val < i from j.isLt))

end Support

end Zook.Char2.Capstone.M03
