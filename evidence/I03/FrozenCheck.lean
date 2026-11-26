import Bizook.Capstone.Work.I03

/-! I03 frozen-type check: the delivered theorem against the EXACT frozen target
`G06R2.I03.Target` (Bizook/Capstone/TargetsRev2.lean), and each component. -/

open Bizook.Bsm2

example {F : Type} (p q : ℕ) (sh : Shape) : G06R2.I03.Target (F := F) p q sh :=
  Bizook.Capstone.I03.target p q sh

example (p q : ℕ) (sh : Shape) : G06R2.I03.lens p q sh := Bizook.Capstone.I03.lens_all p q sh
example {F : Type} (p q : ℕ) (sh : Shape) : G06R2.I03.wordBij (F := F) p q sh :=
  Bizook.Capstone.I03.wordBij_all

-- the G06 sanity instance
example : G06R2.I03.Target (F := GF8) 1 1 shapeN12 := Bizook.Capstone.I03.target 1 1 shapeN12

-- out-of-range totality
example (p q : ℕ) (sh : Shape) : len p q sh 0 = 0 := Bizook.Capstone.I03.len_zero p q sh
example (p q : ℕ) (sh : Shape) (r : ℕ) (h : (schedule (ell p q) sh).length < r) : len p q sh r = 0 :=
  Bizook.Capstone.I03.len_gt_length p q sh h
