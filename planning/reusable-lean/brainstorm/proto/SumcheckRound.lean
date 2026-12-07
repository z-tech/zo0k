import IOPKnowledge.Stages

/-! Toy client 2 on z-lean `StageProgram` (pin c5f0499): one sumcheck round with a prover message.
In: `(h, v)`, valid iff `h(0) + h(1) = v`, with `deg h ≤ d`.
Prover sends `g`; verifier checks `deg g ≤ d` and `g(0)+g(1) = v`, draws `r`.
Out: `(h, r, c)`, valid iff `h(r) = c`; on a failed check the output is a false claim. -/

open IOPContract StageProgram Polynomial

namespace SumcheckRound
variable (F : Type) [Field F] [Fintype F] [DecidableEq F] (d : ℕ)

-- ### glue: claims
abbrev Low := {h : F[X] // h.natDegree ≤ d}

def inClaim : Claim where
  State := Low F d × F
  valid s := decide (s.1.1.eval 0 + s.1.1.eval 1 = s.2)

def outClaim : Claim where
  State := Low F d × F × F
  valid s := decide (s.1.1.eval s.2.1 = s.2.2)

abbrev check (v : F) (g : F[X]) : Prop := g.natDegree ≤ d ∧ g.eval 0 + g.eval 1 = v

-- ### glue: verifier update (reject = an output claim that is false by construction)
def advance (s : Low F d × F) (g : F[X]) (r : F) : Low F d × F × F :=
  if check F d s.2 g then (s.1, r, g.eval r) else (s.1, r, s.1.1.eval r + 1)

-- ### math: the round's bad set has at most `d` points
theorem round_sound (s : Low F d × F) (g : F[X]) (hs : s.1.1.eval 0 + s.1.1.eval 1 ≠ s.2) :
    prob (fun r => (outClaim F d).valid (advance F d s g r)) ≤ d / Fintype.card F := by
  rw [IOPKnowledge.Conditioning.prob_fiber_eq]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  by_cases hc : check F d s.2 g
  · have hne : s.1.1 - g ≠ 0 := by
      intro h0; rw [sub_eq_zero] at h0; exact hs (h0 ▸ hc.2)
    have hdeg : (s.1.1 - g).natDegree ≤ d := (natDegree_sub_le _ _).trans (max_le s.1.2 hc.1)
    have := IOPKnowledge.Conditioning.FiberConditioning.card_fiber_le_natDegree id Function.injective_id
      (s.1.1 - g) hne (fun r => (outClaim F d).valid (advance F d s g r) = true)
      (fun r hr => by
        simp only [outClaim, advance, if_pos hc, decide_eq_true_eq] at hr
        simpa [sub_eq_zero] using hr)
    exact_mod_cast this.trans hdeg
  · have : (Finset.univ.filter fun r => (outClaim F d).valid (advance F d s g r) = true) = ∅ := by
      ext r; simp [outClaim, advance, if_neg hc]
    rw [this]; simp

-- ### glue: the Stages record
def round : Reduction (inClaim F d) (outClaim F d) where
  Msg := F[X]
  Rand := F
  finite := inferInstance
  advance := advance F d
  error := d / Fintype.card F
  nonneg := by positivity
  sound s g h := round_sound F d s g (by simpa [inClaim] using h)

theorem round_certified : (Block.atom (round F d)).Certified := Block.certified _

end SumcheckRound
