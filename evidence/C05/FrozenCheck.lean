import Bizook.Capstone.Work.C05

/-! C05 frozen check: each `example` restates a FROZEN `TargetsRev2` (rev 4) type and closes it by
the delivered C05 theorem. -/

open Bizook.Bsm2 G06R2

section Frozen
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (b : CodeFam F)

/-- **the frozen target** `G06R2.C05.Target b` -/
example : G06R2.C05.Target b := Bizook.Capstone.C05.target b

example : G06R2.C05.foldFar b := Bizook.Capstone.C05.foldFar_holds b
example : G06R2.C05.foldClose b := Bizook.Capstone.C05.foldClose_holds b
example : G06R2.C05.switchIff b := Bizook.Capstone.C05.switchIff_holds b
example : G06R2.C05.switchNone b := Bizook.Capstone.C05.switchNone_holds b
example : G06R2.C05.gammaRoot b := Bizook.Capstone.C05.gammaRoot_holds b
example : G06R2.C05.termIncl b := Bizook.Capstone.C05.termIncl_holds b

/-- the frozen `switchIff` body unfolded by hand (char-2 rewrite of `SwitchAfter`) -/
example : ∀ (l l' : LevelShape), StepAdm l l' → (levelCode b l').U →
    ∀ (Onext : Fin l'.n → Fin l'.m → F) (V : Fin l'.m → Fin l'.K → F),
      decSpec b l'.n l'.K l'.m l'.rad Onext = some V →
      ∀ (k' : Fin l.K → F) (c run : F) (Fs : Fin l.n → F) (t : ℕ) (Q : QueryTuple t l.n) (ζ : Fin t → F),
        SwitchAfter b l l' Onext k' c run Fs Q ζ ↔
          (∑ i : Fin l.K, msgCell l' V i * k' i) + c + run +
            ∑ u, ζ u * (enc b l.n l.K (fun i : Fin l.K => msgCell l' V i) (Q u) + Fs (Q u)) = 0 :=
  Bizook.Capstone.C05.switchIff_holds b

open Classical in
/-- the frozen `gammaRoot` body unfolded by hand -/
example : ∀ (la : LevelShape) (n2 : ℕ+) (K2 rad2 : ℕ), (levelCode b la).U → (codeAt b n2 K2 rad2).U →
    ∀ (Ga Fw : Fin la.n → F) (G2 W2 : Fin n2 → F) (k' : Fin la.K → F) (σ2 : Fin K2 → F) (μ' run : F),
      ¬ GammaPre b la n2 K2 rad2 Fw W2 k' σ2 run →
      (levelCode b la).JointlyClose 1 (fun x _ => Ga x) (fun x _ => Fw x) →
      (codeAt b n2 K2 rad2).JointlyClose 1 (fun x _ => G2 x) (fun x _ => W2 x) →
        (Finset.univ.filter fun γ => CGamma b la n2 K2 rad2 Ga Fw G2 W2 k' σ2 μ' γ run).card ≤ 1 :=
  Bizook.Capstone.C05.gammaRoot_holds b

/-- the frozen `termIncl` body unfolded by hand -/
example : ∀ (la : LevelShape) (n2 : ℕ+) (K2 rad2 : ℕ) (Ga Fw : Fin la.n → F) (G2 W2 : Fin n2 → F)
    (k' : Fin la.K → F) (σ2 : Fin K2 → F) (μ' γ run : F) (ua : Fin la.K → F) (u2 : Fin K2 → F),
    ¬ CGamma b la n2 K2 rad2 Ga Fw G2 W2 k' σ2 μ' γ run →
    TermStmt.Check (⟨k', σ2, run, μ', γ⟩ : TermStmt F la.K K2) ⟨ua, u2⟩ →
      (agreeRows b la.n la.K 1 (fun _ => ua) (fun x _ => Ga x + γ * Fw x)).card + la.rad < la.n ∨
      (agreeRows b n2 K2 1 (fun _ => u2) (fun x _ => G2 x + γ * W2 x)).card + rad2 < n2 :=
  Bizook.Capstone.C05.termIncl_holds b

end Frozen

/-- the characteristic-free children hold over EVERY field (no `CharP`, no `Fintype` where unused) -/
example {F : Type} [Field F] [DecidableEq F] (b : CodeFam F) :
    G06R2.C05.foldFar b ∧ G06R2.C05.foldClose b ∧ G06R2.C05.switchNone b ∧ G06R2.C05.termIncl b :=
  ⟨Bizook.Capstone.C05.foldFar_holds b, Bizook.Capstone.C05.foldClose_holds b,
    Bizook.Capstone.C05.switchNone_holds b, Bizook.Capstone.C05.termIncl_holds b⟩
example {F : Type} [Field F] [Fintype F] [DecidableEq F] (b : CodeFam F) : G06R2.C05.gammaRoot b :=
  Bizook.Capstone.C05.gammaRoot_holds b

#check @G06R2.C05.Target
#check @G06R2.C05.switchIff
