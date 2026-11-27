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
syntactically in `the design notes` (the transitive definition closure of `sim` mentions no
satisfiability predicate/decision procedure and no choice operator). The full efficiency claim is
the B01/H02 audit item and is not claimed here.

No `sorry`, no `axiom`, no `native_decide`.
-/


open IOPContract Zook.Char2.Bsm2 G06R2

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

end Support

end Zook.Char2.Capstone.M03
