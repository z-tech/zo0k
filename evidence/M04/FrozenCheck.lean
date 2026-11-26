import Bizook.Capstone.Work.M04

/-! M04 frozen-type check: the delivered theorems against the EXACT frozen rev-4 targets of
`G06R2.M04` (Bizook/Capstone/TargetsRev2.lean), at the integrated slots
`obs := M02.obsOf (P00.prover b cs)` (coordinator instantiation: `b := P.code`, `cs := idx.denote`,
`sh := P.shape`), plus the joint-law statements and a concrete GF(2^8) instance. -/

open IOPContract Bizook.Bsm2 G06R2

#check @G06R2.M04.Target
#check @G06R2.M04.ltri
#check @Bizook.Capstone.M04.target
#check @Bizook.Capstone.M04.prefix_joint_law

section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ} {sh : Shape}

/-! ### the frozen target (rev 4, explicit `[CharP F 2]`) at the integrated slots -/
example (b : CodeFam F) (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) :
    G06R2.M04.Target (sh := sh) (Bizook.Capstone.M02.obsOf (Bizook.Capstone.P00.prover b cs)) :=
  Bizook.Capstone.M04.target b cs

/-! ### the frozen target is literally the four conjuncts (no hidden premise) -/
example (b : CodeFam F) (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) :
    G06R2.M04.Target (sh := sh) (Bizook.Capstone.M02.obsOf (Bizook.Capstone.P00.prover b cs)) =
      (G06R2.M04.ltri ∧
        G06R2.M04.front (Bizook.Capstone.M02.obsOf (Bizook.Capstone.P00.prover (sh := sh) b cs)) ∧
        G06R2.M04.gadget (Bizook.Capstone.M02.obsOf (Bizook.Capstone.P00.prover (sh := sh) b cs)) ∧
        ∀ s, G06R2.M04.fold (Bizook.Capstone.M02.obsOf (Bizook.Capstone.P00.prover (sh := sh) b cs)) s) :=
  rfl

/-! ### each conjunct separately (front/gadget/fold need no characteristic) -/
example : G06R2.M04.ltri := Bizook.Capstone.M04.ltri_holds
example (b : CodeFam F) (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) :
    G06R2.M04.front (Bizook.Capstone.M02.obsOf (Bizook.Capstone.P00.prover (sh := sh) b cs)) :=
  Bizook.Capstone.M04.front_holds b cs
example (b : CodeFam F) (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) :
    G06R2.M04.gadget (Bizook.Capstone.M02.obsOf (Bizook.Capstone.P00.prover (sh := sh) b cs)) :=
  Bizook.Capstone.M04.gadget_holds b cs
example (b : CodeFam F) (cs : Bizook.Capstone.Generic.ConstraintSystem F p q)
    (s : Fin sh.levels.length) :
    G06R2.M04.fold (Bizook.Capstone.M02.obsOf (Bizook.Capstone.P00.prover (sh := sh) b cs)) s :=
  Bizook.Capstone.M04.fold_holds b cs s

/-! ### coordinator instantiation (H00/M08: `P.code`, `idx.denote`, `P.shape`) -/
example (P : Params F p q) (idx : SparseIndex F p q) :
    G06R2.M04.Target (sh := P.shape)
      (Bizook.Capstone.M02.obsOf (Bizook.Capstone.P00.prover P.code idx.denote)) :=
  Bizook.Capstone.M04.target P.code idx.denote

/-! ### non-vacuity: `front` fails for the constant-zero obs slot -/
example : ¬ G06R2.M04.front (sh := sh) (fun _ _ _ _ => (0 : SimCoins F (ell p q) sh)) :=
  Bizook.Capstone.M04.not_front_zeroObs

/-! ### the joint prefix law (acceptance): real honest transcript = simulated transcript -/
example (b : CodeFam F) (cs : Bizook.Capstone.Generic.ConstraintSystem F p q)
    (verifier : QueryFn F p q sh) (x : Fin p → F) (w : Fin q → F)
    (ev : Chals F p q sh → Bizook.Capstone.M04.PrefixObs F (ell p q) sh → Bool) :
    prob (fun cρ : Coins F p q sh × Chals F p q sh =>
        ev cρ.2 (Bizook.Capstone.M04.prefixOf (Bizook.Capstone.M02.coreOf cρ.2
          ((mkIOP (Bizook.Capstone.P00.prover b cs) verifier).honest x w cρ.1 cρ.2)))) =
      prob (fun ρy : Chals F p q sh × SimCoins F (ell p q) sh =>
        ev ρy.1 (Bizook.Capstone.M04.prefixOf (Bizook.Capstone.M02.coreOf ρy.1
          (Bizook.Capstone.M02.psi b cs x ρy.1 (Bizook.Capstone.M02.canon ρy.1 ρy.2))))) :=
  Bizook.Capstone.M04.prefix_joint_law b cs verifier x w ev

/-! ### the simulated prefix cells are those of the frozen M03 simulator's virtual proof -/
example (b : CodeFam F) (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (x : Fin p → F)
    (ρ : Chals F p q sh) (y : SimCoins F (ell p q) sh) :
    Bizook.Capstone.M02.coreOf ρ (Bizook.Capstone.M02.psi b cs x ρ (Bizook.Capstone.M02.canon ρ y)) =
      Bizook.Capstone.M02.canon ρ y :=
  Bizook.Capstone.M03.coreOf_virtual b cs x ρ y
end

/-! ### concrete instances (G06 `shapeS2`, GF(2^8), `p = q = 1`; GF(2^128) at any shape) -/
example (b : CodeFam GF8) (cs : Bizook.Capstone.Generic.ConstraintSystem GF8 1 1) :
    G06R2.M04.Target (sh := shapeS2)
      (Bizook.Capstone.M02.obsOf (Bizook.Capstone.P00.prover b cs)) :=
  Bizook.Capstone.M04.target b cs

noncomputable local instance : DecidableEq Bizook.Capstone.Field128 := Classical.decEq _

example (sh : Shape) (b : CodeFam Bizook.Capstone.Field128)
    (cs : Bizook.Capstone.Generic.ConstraintSystem Bizook.Capstone.Field128 3 5) :
    G06R2.M04.Target (sh := sh) (Bizook.Capstone.M02.obsOf (Bizook.Capstone.P00.prover b cs)) :=
  Bizook.Capstone.M04.target b cs
