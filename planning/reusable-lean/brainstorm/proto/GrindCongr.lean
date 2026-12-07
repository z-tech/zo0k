import Zook.Char2.Capstone.Work.P02
/-! Prototype: can `grind` re-prove P02's prefix-congruence lemmas from the AgrC definition? -/
open IOPContract Zook.Char2.Bsm2 G06R2
open scoped BigOperators
namespace Proto
open Zook.Char2.Capstone Zook.Char2.Capstone.P02
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}

-- original: h.1 2 (by norm_num) hm
example {m : ℕ} {V V' : R00.TView F p q sh} (h : AgrC m V V') (hm : 2 ≤ m) :
    R00.eps V = R00.eps V' := by
  unfold AgrC at h; grind [R00.eps]

example {m : ℕ} {V V' : R00.TView F p q sh} (h : AgrC m V V') (i : Fin (ell p q))
    (hi : i.val + 3 ≤ m) : R00.alpha V i = R00.alpha V' i := by
  unfold AgrC at h; grind [R00.alpha]

example {m : ℕ} {V V' : R00.TView F p q sh} (h : AgrC m V V') (hm : ell p q + 2 ≤ m) :
    R00.alpha V = R00.alpha V' := by
  unfold AgrC at h; funext i; grind [R00.alpha]

example {m : ℕ} {V V' : R00.TView F p q sh} (h : AgrC m V V') (s j : ℕ)
    (hj : foldIdx (ell p q) sh s j ≤ m) : R00.theta V s j = R00.theta V' s j := by
  have := stageBase_ge (ell p q) sh s
  unfold AgrC at h; grind [R00.theta, foldIdx]

example {m : ℕ} {V V' : R00.TView F p q sh} (h : AgrC m V V') (s j : ℕ)
    (hj : foldIdx (ell p q) sh s j ≤ m) :
    ∀ i, 1 ≤ i → i ≤ j → R00.theta V s i = R00.theta V' s i := by
  have := stageBase_ge (ell p q) sh s
  unfold AgrC at h; grind [R00.theta, foldIdx]

example (ℓ : ℕ) (sh : Shape) {a b : ℕ} (h : a ≤ b) :
    stageBase ℓ sh a ≤ stageBase ℓ sh b := by
  have := I02.pre_mono sh.levels a b h
  grind [I02.stageBase_eq]

example (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (P P' : FrontPub F p (ell p q)) (hτ : P.τ = P'.τ) (hε : P.ε = P'.ε) (hα : P.α = P'.α)
    (hl : P.lam = P'.lam) (hη : P.η = P'.η) (l : LevelShape) :
    sigma1 cs P l = sigma1 cs P' l := by
  grind [sigma1, sigma1Msg]
end Proto
