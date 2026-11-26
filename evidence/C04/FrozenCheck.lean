import Bizook.Capstone.Work.C04

/-! C04 frozen-type check: the delivered theorems against the EXACT frozen targets
`G06R2.C04.{queryLaw, zetaLaw, termCoord, Target}` (Bizook/Capstone/TargetsRev2.lean). -/

open IOPContract Bizook.Bsm2

example : G06R2.C04.queryLaw := Bizook.Capstone.C04.queryLaw
example (F : Type) [Field F] [Fintype F] [DecidableEq F] : G06R2.C04.zetaLaw F :=
  Bizook.Capstone.C04.zetaLaw F
example : G06R2.C04.termCoord := Bizook.Capstone.C04.termCoord
example (F : Type) [Field F] [Fintype F] [DecidableEq F] : G06R2.C04.Target F :=
  Bizook.Capstone.C04.target F

-- the frozen definitions unfold to the delivered statements (no restatement drift)
example : G06R2.C04.queryLaw ↔ ∀ (t : ℕ) (n : ℕ+) (D : Finset (Fin n)),
    prob (fun Q : QueryTuple t n => decide (∀ i, Q i ∈ D)) = ((D.card : ℚ) / (n : ℕ)) ^ t :=
  Iff.rfl

-- with replacement: 2 queries into a length-2 block give 4 ordered tuples (repeats counted);
-- without replacement there would be only 2
example : Fintype.card (QueryTuple 2 2) = 4 := by
  rw [Bizook.Capstone.C04.card_queryTuple]; rfl

-- the diagonal tuple (0,0) is a legal sample and lies in the all-in-{0} event
example : (fun _ => 0 : QueryTuple 2 2) ∈
    Finset.univ.filter (fun Q : QueryTuple 2 2 => ∀ i, Q i ∈ ({0} : Finset (Fin (2 : ℕ+)))) := by
  rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, fun _ => Finset.mem_singleton_self _⟩

-- non-vacuity: a concrete value (1/2)^2 = 1/4, and t = 0 gives probability 1 even for D = ∅
example : prob (fun Q : QueryTuple 2 2 => decide (∀ i, Q i ∈ ({0} : Finset (Fin (2 : ℕ+))))) =
    1 / 4 := by
  rw [Bizook.Capstone.C04.queryLaw]; norm_num
example (n : ℕ+) : prob (fun Q : QueryTuple 0 n => decide (∀ i, Q i ∈ (∅ : Finset (Fin n)))) = 1 := by
  rw [Bizook.Capstone.C04.queryLaw]; simp

-- zetaLaw is attained: a = 0 and r ≡ 0 (|Z| = n = A) gives probability exactly 1 = bound at A = n
example (F : Type) [Field F] [Fintype F] [DecidableEq F] (t : ℕ) (n : ℕ+) :
    prob (fun ω : QueryTuple t n × (Fin t → F) =>
      decide ((0 : F) + ∑ i, ω.2 i * (fun _ : Fin n => (0 : F)) (ω.1 i) = 0)) = 1 := by
  refine (Bizook.Capstone.C04.prob_zeta_eq t n (0 : F) (fun _ => 0)).trans ?_
  simp
