import Bizook.Capstone.Work.S00

/-! S00 frozen-type check: the delivered theorem against the EXACT frozen target
`G06R2.S00.Target` (Bizook/Capstone/TargetsRev2.lean, rev 6), and each conjunct separately. -/

open Bizook.Bsm2

example {F : Type} [Field F] {p q : ℕ} (sh : Shape) : G06R2.S00.Target (F := F) (p := p) (q := q) sh :=
  Bizook.Capstone.S00.target sh

example {F : Type} [Field F] {p q : ℕ} : G06R2.S00.inv1 (F := F) (p := p) (q := q) :=
  Bizook.Capstone.S00.inv1_holds
example {F : Type} [Field F] : G06R2.S00.inv4 (F := F) := Bizook.Capstone.S00.inv4_holds
example {F : Type} [Field F] {p q : ℕ} : G06R2.S00.inv4σ1 (F := F) (p := p) (q := q) :=
  Bizook.Capstone.S00.inv4σ1_holds

-- the G06 sanity instance (GF8, p = q = 1, shapeN12)
example : G06R2.S00.Target (F := GF8) (p := 1) (q := 1) shapeN12 := Bizook.Capstone.S00.target _

-- the target is stated for a FREE shape and the theorem has no admissibility premise
#check (Bizook.Capstone.S00.target : ∀ {F : Type} [Field F] {p q : ℕ} (sh : Shape),
  G06R2.S00.Target (F := F) (p := p) (q := q) sh)
