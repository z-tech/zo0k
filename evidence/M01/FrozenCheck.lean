import Bizook.Capstone.Work.M01

/-! M01 frozen check.

1. The FROZEN card target `G06R2.M01.Target` (Bizook/Capstone/TargetsRev2.lean, namespace
   `G06R2.M01`) is closed by `Bizook.Capstone.M01.target`, both with the minimal context
   `[Field F] [CharP F 2]` and with the capstone's full context.
2. Each conjunct is restated VERBATIM (body copied from TargetsRev2.lean lines 1246–1273) and
   closed by the delivered theorem, so no definition was altered or re-read.
3. Concrete instances: `Field128 = GaloisField 2 128` and `ZMod 2`.
4. Every prefix challenge including zero: SM2/SM3 at the all-zero prefix, A1 at `α = 0`.
5. Explicit inverses / equivalences are the frozen observation maps.
6. Negative control: `[CharP F 2]` is necessary — SM1 is FALSE over `ZMod 3` (μ = 1, all coins 1).
-/

open Bizook.Bsm2 G06R2
open scoped BigOperators

section Frozen
variable {F : Type} [Field F] [CharP F 2]

/-- the frozen target, minimal context -/
example : G06R2.M01.Target (F := F) := Bizook.Capstone.M01.target

/-- the frozen target, the capstone's full context (`TargetsRev2` section variables) -/
example {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] :
    G06R2.M01.Target (F := F) := Bizook.Capstone.M01.target

/-- `Target` is literally the seven-fold conjunction -/
example : G06R2.M01.Target (F := F) ↔
    (M01.sm1 (F := F) ∧ M01.stageStart (F := F) ∧ M01.maskCoeffEq (F := F) ∧ M01.sm23 (F := F) ∧
      M01.sm3Bij (F := F) ∧ M01.frontA1 (F := F) ∧ M01.frontBij (F := F)) := Iff.rfl

-- M01.1 (SM1), verbatim body
example : ∀ μ (M : Fin (2 * μ) → F), ∑ b : Fin (2 ^ μ), Mstage μ M (stageX μ 0 μ [] b) = 0 :=
  Bizook.Capstone.M01.sm1_holds

-- M01.2 (stage start), verbatim body
example : ∀ μ K (v k : Fin (2 ^ μ) → Fin K → F) (M : Fin (2 * μ) → F) (c' : F),
    PS μ 0 μ K v k M [] c' = (∑ b, ∑ i, v b i * k b i) + c' :=
  Bizook.Capstone.M01.stageStart_holds

-- M01.3 (σ2 update = maskCoeff), verbatim body
example : ∀ μ (M : Fin (2 * μ) → F) (θ : Fin μ → F),
    Mstage μ M θ = ∑ i, M i * maskCoeff μ θ i :=
  Bizook.Capstone.M01.maskCoeffEq_holds

-- M01.4 (SM2/SM3), verbatim body
example : ∀ μ j r (h : j + 1 + r = μ) (M : Fin (2 * μ) → F) (θs : List F), θs.length = j →
    ∃ c1 : F, ∀ Y,
      (∑ b : Fin (2 ^ r), Mstage μ M (stageX μ (j + 1) r (θs ++ [Y]) b)) =
        (stageObserve μ M ⟨j, by omega⟩).1 + c1 * Y + (stageObserve μ M ⟨j, by omega⟩).2 * Y ^ 2 :=
  Bizook.Capstone.M01.sm23_holds

-- M01.5 (SM3 bijection), verbatim body
example : ∀ μ, Function.Bijective (stageObserve (F := F) μ) :=
  Bizook.Capstone.M01.sm3Bij_holds

-- M01.6 (A1), verbatim body
example : ∀ ℓ (M : Fin (3 * ℓ + 1) → F) (α : Fin ℓ → F) (j : Fin ℓ), ∃ c1 : F, ∀ Y,
    frontSumAfter (frontMask ℓ M) (Function.update α j Y) (j.val + 1) =
      (frontObserve ℓ M j).1 + c1 * Y + (frontObserve ℓ M j).2.1 * Y ^ 2 +
        (frontObserve ℓ M j).2.2 * Y ^ 3 :=
  Bizook.Capstone.M01.frontA1_holds

-- M01.7 (front bijection), verbatim body
example : ∀ ℓ, 1 ≤ ℓ →
    Function.Bijective (fun M : Fin (3 * ℓ + 1) → F => (frontObsMu ℓ M, frontObserve ℓ M)) :=
  Bizook.Capstone.M01.frontBij_holds

/-- every prefix challenge INCLUDING ZERO: SM2/SM3 at the all-zero prefix `θs = 0^j` -/
example (μ j r : ℕ) (h : j + 1 + r = μ) (M : Fin (2 * μ) → F) :
    ∃ c1 : F, ∀ Y,
      (∑ b : Fin (2 ^ r), Mstage μ M (stageX μ (j + 1) r (List.replicate j 0 ++ [Y]) b)) =
        (stageObserve μ M ⟨j, by omega⟩).1 + c1 * Y + (stageObserve μ M ⟨j, by omega⟩).2 * Y ^ 2 :=
  Bizook.Capstone.M01.sm23_holds μ j r h M (List.replicate j 0) (List.length_replicate)

/-- A1 at `α = 0` (all-zero earlier challenges) -/
example (ℓ : ℕ) (M : Fin (3 * ℓ + 1) → F) (j : Fin ℓ) : ∃ c1 : F, ∀ Y,
    frontSumAfter (frontMask ℓ M) (Function.update (0 : Fin ℓ → F) j Y) (j.val + 1) =
      (frontObserve ℓ M j).1 + c1 * Y + (frontObserve ℓ M j).2.1 * Y ^ 2 +
        (frontObserve ℓ M j).2.2 * Y ^ 3 :=
  Bizook.Capstone.M01.frontA1_holds ℓ M 0 j

/-- the explicit partial-sum closed form behind SM1/SM2/SM3 (any prefix, any coins) -/
example (μ k r : ℕ) (h : k + r = μ) (M : Fin (2 * μ) → F) (θs : List F) :
    ∑ b : Fin (2 ^ r), Mstage μ M (stageX μ k r θs b) =
      (if k < μ then 0 else stageTail μ M) +
        ∑ jj : Fin μ, ((if jj.val < k then
            Bizook.Capstone.M01.Generic.prefixTerm k (fun i => θs.getD i.val 0)
              (fun j y => stageUni μ M (j.val + 1) y) jj
          else 0) + (if jj.val = k then stageUni μ M (jj.val + 1) 1 else 0)) :=
  Bizook.Capstone.M01.stage_partial μ k r h M θs

end Frozen

section Inverses
variable {F : Type} [Field F]

/-- characteristic-free bijections: no `CharP`, no `Fintype` -/
example : M01.sm3Bij (F := F) := Bizook.Capstone.M01.sm3Bij_holds
example : M01.frontBij (F := F) := Bizook.Capstone.M01.frontBij_holds
example : M01.maskCoeffEq (F := F) := Bizook.Capstone.M01.maskCoeffEq_holds

/-- the equivalences ARE the frozen observation maps, with explicit inverses -/
example (μ : ℕ) : ⇑(Bizook.Capstone.M01.stageObsEquiv (F := F) μ) = stageObserve μ := rfl
example (μ : ℕ) :
    ⇑(Bizook.Capstone.M01.stageObsEquiv (F := F) μ).symm = Bizook.Capstone.M01.stageObsInv μ := rfl
example (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    ⇑(Bizook.Capstone.M01.frontObsEquiv (F := F) ℓ hℓ) =
      fun M => (frontObsMu ℓ M, frontObserve ℓ M) := rfl
example (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    ⇑(Bizook.Capstone.M01.frontObsEquiv (F := F) ℓ hℓ).symm = Bizook.Capstone.M01.frontObsInv ℓ :=
  rfl

/-- inverse laws in both directions -/
example (μ : ℕ) (M : Fin (2 * μ) → F) :
    Bizook.Capstone.M01.stageObsInv μ (stageObserve μ M) = M :=
  Bizook.Capstone.M01.stageObsInv_stageObserve μ M
example (μ : ℕ) (o : Fin μ → F × F) :
    stageObserve μ (Bizook.Capstone.M01.stageObsInv μ o) = o :=
  Bizook.Capstone.M01.stageObserve_stageObsInv μ o
example (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (M : Fin (3 * ℓ + 1) → F) :
    Bizook.Capstone.M01.frontObsInv ℓ (frontObsMu ℓ M, frontObserve ℓ M) = M :=
  Bizook.Capstone.M01.frontObsInv_frontObs ℓ hℓ M
example (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (x : F × (Fin ℓ → F × F × F)) :
    (frontObsMu ℓ (Bizook.Capstone.M01.frontObsInv ℓ x),
      frontObserve ℓ (Bizook.Capstone.M01.frontObsInv ℓ x)) = x :=
  Bizook.Capstone.M01.frontObs_frontObsInv ℓ hℓ x

end Inverses

/-- concrete characteristic-two instances (GF(2^128) corollary layer and GF(2)) -/
example : G06R2.M01.Target (F := Bizook.Capstone.Field128) := Bizook.Capstone.M01.target
example : G06R2.M01.Target (F := ZMod 2) := Bizook.Capstone.M01.target

/-! Negative control: the frozen `Target` carries only `[Field F]`; characteristic two is
NECESSARY. Over `ZMod 3`, `μ = 1`, all coins `1`: the cube sum is `2·tail + 2·M₀ = 4 = 1 ≠ 0`. -/

instance fact_prime_three : Fact (Nat.Prime 3) := ⟨by norm_num⟩

-- rev 3: M01.sm1 / M01.Target now carry an explicit [CharP F 2], so they cannot be instantiated at ZMod 3;
-- the necessity of characteristic two is shown on the sm1 BODY (the statement without the CharP premise).
example : ¬ (∀ μ (M : Fin (2 * μ) → ZMod 3), ∑ b : Fin (2 ^ μ), Mstage μ M (stageX μ 0 μ [] b) = 0) := by
  intro h
  have h1 := h 1 (fun _ => 1)
  simp [Mstage, stageX, stageTail, stageUni, suffixProd, coin, Fin.sum_univ_two] at h1
  revert h1
  decide

-- (control on M01.Target itself removed in rev 3: the target now requires [CharP F 2])
