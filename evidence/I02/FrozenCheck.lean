import Bizook.Capstone.Work.I02

/-! I02 frozen-type check: the delivered theorem against the EXACT frozen target
`G06R2.I02.Target` (Bizook/Capstone/TargetsRev2.lean), and each component at arbitrary `ℓ`. -/

open Bizook.Bsm2

example {F : Type} (p q : ℕ) (sh : Shape) : G06R2.I02.Target (F := F) p q sh :=
  Bizook.Capstone.I02.target p q sh

example (ℓ : ℕ) (sh : Shape) : G06R2.I02.frontKinds ℓ sh := Bizook.Capstone.I02.frontKinds_all ℓ sh
example (ℓ : ℕ) (sh : Shape) : G06R2.I02.foldKinds ℓ sh := Bizook.Capstone.I02.foldKinds_all ℓ sh
example (ℓ : ℕ) (sh : Shape) : G06R2.I02.switchKinds ℓ sh := Bizook.Capstone.I02.switchKinds_all ℓ sh
example (ℓ : ℕ) (sh : Shape) : G06R2.I02.endKinds ℓ sh := Bizook.Capstone.I02.endKinds_all ℓ sh
example (ℓ : ℕ) (sh : Shape) : G06R2.I02.partition ℓ sh := Bizook.Capstone.I02.partition_all ℓ sh
example (ℓ : ℕ) (sh : Shape) : G06R2.I02.order ℓ sh := Bizook.Capstone.I02.order_all ℓ sh
example {F : Type} (p q : ℕ) (sh : Shape) : G06R2.I02.chalLaws (F := F) p q sh :=
  Bizook.Capstone.I02.chalLaws_all p q sh

-- the G06 sanity instance
example : G06R2.I02.Target (F := GF8) 1 1 shapeN12 := Bizook.Capstone.I02.target 1 1 shapeN12

-- out-of-range totality
example (ℓ : ℕ) (sh : Shape) : roundKind ℓ sh 0 = .barrier := Bizook.Capstone.I02.roundKind_zero ℓ sh
example (ℓ : ℕ) (sh : Shape) (r : ℕ) (h : (schedule ℓ sh).length < r) : roundKind ℓ sh r = .barrier :=
  Bizook.Capstone.I02.roundKind_gt_length ℓ sh h
