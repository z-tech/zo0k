import Bizook.Capstone.Work.F02

/-! F02 frozen-type check: each `example` restates a delivered theorem's exact type by hand and
closes it with the theorem itself. A change of any delivered type breaks this file. -/

open Bizook.Capstone Bizook.Capstone.R1CSBridge

-- size layout
example : ∀ p q : ℕ, (squareSize p q).m = p + q ∧ (squareSize p q).n = p + q ∧
    (squareSize p q).n_w = q := fun _ _ => ⟨rfl, rfl, rfl⟩
example : ∀ p q : ℕ, (squareSize p q).n_x = p := squareSize_n_x

-- statement / witness correspondence
example : ∀ {R : Type} {p q : ℕ} (v : Fin p → R),
    ofArkStatement (q := q) (toArkStatement v) = v := ofArkStatement_toArkStatement
example : ∀ {R : Type} {p q : ℕ} (x : R1CS.Statement R (squareSize p q)),
    toArkStatement (ofArkStatement x) = x := toArkStatement_ofArkStatement
example : ∀ {R : Type} {p q : ℕ},
    Function.Injective (toArkStatement (R := R) (p := p) (q := q)) :=
  @toArkStatement_injective
example : ∀ {R : Type} {p q : ℕ} (w : Fin q → R),
    ofArkWitness (p := p) (toArkWitness w) = w := ofArkWitness_toArkWitness
example : ∀ {R : Type} {p q : ℕ} (wit : R1CS.Witness R (squareSize p q)),
    toArkWitness (ofArkWitness wit) = wit := toArkWitness_ofArkWitness
example : ∀ {R : Type} {p q : ℕ} (v : Fin p → R) (w : Fin q → R) (j : Fin (p + q)),
    R1CS.𝕫 (sz := squareSize p q) (toArkStatement v) (toArkWitness w) j =
      Sum.elim v w (finSumFinEquiv.symm j) := z_toArk

-- exact bridge, general field
example : ∀ {F : Type} [Field F] {p q : ℕ} (cs : Zook.R1CS F (Fin p) (Fin q))
    (x : R1CS.Statement F (squareSize p q)) (wit : R1CS.Witness F (squareSize p q)),
    R1CS.relation F (squareSize p q) x (toArkMatrices cs) wit ↔
      cs.Sat (ofArkStatement x) (ofArkWitness wit) := relation_iff_sat
example : ∀ {F : Type} [Field F] {p q : ℕ} (cs : Zook.R1CS F (Fin p) (Fin q))
    (v : Fin p → F) (w : Fin q → F),
    R1CS.relation F (squareSize p q) (toArkStatement v) (toArkMatrices cs) (toArkWitness w) ↔
      cs.Sat v w := toArk_relation_iff
example : ∀ {F : Type} [Field F] {p q : ℕ} (cs : Zook.R1CS F (Fin p) (Fin q))
    (v : Fin p → F) (w : Fin q → F), cs.Sat v w →
    R1CS.relation F (squareSize p q) (toArkStatement v) (toArkMatrices cs) (toArkWitness w) :=
  relation_of_sat
example : ∀ {F : Type} [Field F] {p q : ℕ} (cs : Zook.R1CS F (Fin p) (Fin q))
    (v : Fin p → F) (wit : R1CS.Witness F (squareSize p q)),
    R1CS.relation F (squareSize p q) (toArkStatement v) (toArkMatrices cs) wit →
    cs.Sat v (ofArkWitness wit) := sat_of_relation

-- padded bridge (ArkLib embedding reuse), general field
example : ∀ {F : Type} [Field F] {p q : ℕ} (sz : R1CS.Size), p + q ≤ sz.m →
    p ≤ sz.n_x → ∀ (hw : q ≤ sz.n_w) (cs : Zook.R1CS F (Fin p) (Fin q)) (v : Fin p → F)
    (wit : R1CS.Witness F sz),
    R1CS.relation F sz (padStatement p q sz v) (padMatrices sz cs) wit ↔
      cs.Sat v (unpadWitness p q sz hw wit) := padded_relation_iff
example : ∀ {F : Type} [Field F] {p q : ℕ} (sz : R1CS.Size), p + q ≤ sz.m →
    p ≤ sz.n_x → q ≤ sz.n_w → ∀ (cs : Zook.R1CS F (Fin p) (Fin q)) (v : Fin p → F)
    (w : Fin q → F), cs.Sat v w →
    R1CS.relation F sz (padStatement p q sz v) (padMatrices sz cs) (padWitness p q sz w) :=
  padded_relation_of_sat
example : ∀ {F : Type} [Field F] {p q : ℕ} (sz : R1CS.Size), p + q ≤ sz.m →
    p ≤ sz.n_x → ∀ (hw : q ≤ sz.n_w) (cs : Zook.R1CS F (Fin p) (Fin q)) (v : Fin p → F)
    (wit : R1CS.Witness F sz),
    R1CS.relation F sz (padStatement p q sz v) (padMatrices sz cs) wit →
    cs.Sat v (unpadWitness p q sz hw wit) := padded_sat_of_relation
example : ∀ {F : Type} [Field F] {p q : ℕ} (sz : R1CS.Size) (hw : q ≤ sz.n_w)
    (w : Fin q → F), unpadWitness p q sz hw (padWitness p q sz w) = w := unpadWitness_padWitness
example : ∀ {F : Type} [Field F] {p q : ℕ} (sz : R1CS.Size) (hx : p ≤ sz.n_x)
    (v : Fin p → F), unpadStatement p q sz hx (padStatement p q sz v) = v :=
  unpadStatement_padStatement
example : ∀ {F : Type} [Field F] {p q : ℕ} (sz : R1CS.Size), p ≤ sz.n_x →
    Function.Injective (padStatement (F := F) p q sz) :=
  @padStatement_injective

-- capstone field specialisations (ConstraintSystem p q = Zook.R1CS Field128 (Fin p) (Fin q))
example : ∀ {p q : ℕ} (cs : ConstraintSystem p q)
    (x : R1CS.Statement Field128 (squareSize p q))
    (wit : R1CS.Witness Field128 (squareSize p q)),
    R1CS.relation Field128 (squareSize p q) x (toArkMatrices cs) wit ↔
      cs.Sat (ofArkStatement x) (ofArkWitness wit) := capstone_relation_iff
example : ∀ {p q : ℕ} (cs : ConstraintSystem p q) (v : Fin p → Field128)
    (wit : R1CS.Witness Field128 (squareSize p q)),
    R1CS.relation Field128 (squareSize p q) (toArkStatement v) (toArkMatrices cs) wit →
    cs.Sat v (ofArkWitness wit) := capstone_sat_of_relation
example : ∀ {p q : ℕ} (cs : ConstraintSystem p q) (v : Fin p → Field128)
    (w : Fin q → Field128), cs.Sat v w →
    R1CS.relation Field128 (squareSize p q) (toArkStatement v) (toArkMatrices cs)
      (toArkWitness w) := capstone_relation_of_sat
example : ∀ {p q : ℕ} (sz : R1CS.Size), p + q ≤ sz.m → p ≤ sz.n_x →
    ∀ (hw : q ≤ sz.n_w) (cs : ConstraintSystem p q) (v : Fin p → Field128)
    (wit : R1CS.Witness Field128 sz),
    R1CS.relation Field128 sz (padStatement p q sz v) (padMatrices sz cs) wit ↔
      cs.Sat v (unpadWitness p q sz hw wit) := capstone_padded_relation_iff

-- the capstone relation used here is the unchanged accepted one
example {p q : ℕ} (cs : ConstraintSystem p q) :
    (Candidate cs) = ProofTargets.Model Field128 (Fin p → Field128) (Fin q → Field128) cs.Sat :=
  rfl
