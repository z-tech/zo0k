import Bizook.Capstone.Work.C06

/-! C06 frozen check: each `example` restates a FROZEN `TargetsRev2` (rev 5; C06 section
byte-identical to rev 4) type and closes it by the delivered C06 theorem. The four children are
also restated with their bodies unfolded BY HAND (copied from the frozen file, same
`open Classical in` scoping), so the check pins the statement text, not just the name. -/

open IOPContract Bizook.Bsm2 G06R2
open scoped BigOperators

section Frozen
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (b : CodeFam F)

/-- **the frozen target** `G06R2.C06.Target sh b ca ca2` -/
example (sh : Shape) (ca : CACounts) (ca2 : ℕ) : G06R2.C06.Target sh b ca ca2 :=
  Bizook.Capstone.C06.target sh b ca ca2

example (l : LevelShape) (j r e : ℕ) : G06R2.C06.fold b l j r e :=
  Bizook.Capstone.C06.fold_holds b l j r e
example (l l' : LevelShape) : G06R2.C06.switch b l l' := Bizook.Capstone.C06.switch_holds b l l'
example (la : LevelShape) (n2 : ℕ+) (K2 rad2 ea eb : ℕ) : G06R2.C06.gamma b la n2 K2 rad2 ea eb :=
  Bizook.Capstone.C06.gamma_holds b la n2 K2 rad2 ea eb
example (la : LevelShape) (n2 : ℕ+) (K2 rad2 t2 : ℕ) : G06R2.C06.term b la n2 K2 rad2 t2 :=
  Bizook.Capstone.C06.term_holds b la n2 K2 rad2 t2

open Classical in
/-- frozen `fold` body, by hand -/
example (l : LevelShape) (j r e : ℕ) :
    j + 1 + r = l.μ → (levelCode b l).U → (levelCode b l).CA (2 ^ r) e →
    ∀ (O : Fin l.n → Fin (2 ^ (r + 1)) → F) (k : Fin (2 ^ (r + 1)) → Fin l.K → F)
      (M : Fin (2 * l.μ) → F) (θs : List F) (c' run : F) (msg : FoldMsg F), θs.length = j →
      ¬ DClaim b l j (r + 1) O k M θs c' run →
        (Finset.univ.filter fun θ : F =>
          DClaim b l (j + 1) r (fun x => foldCols θ (O x)) (foldCols θ k) M (θs ++ [θ]) c'
            (foldStep run msg θ)).card ≤ max e 2 :=
  Bizook.Capstone.C06.fold_holds b l j r e

open Classical in
/-- frozen `switch` body, by hand -/
example (l l' : LevelShape) :
    StepAdm l l' → (levelCode b l').U →
    ∀ (Onext : Fin l'.n → Fin l'.m → F) (Fs : Fin l.n → F) (k' : Fin l.K → F) (c run : F),
      ¬ StageEnd b l Fs k' c run →
        prob (fun ω : QueryTuple l.t l.n × (Fin l.t → F) =>
            decide (SwitchAfter b l l' Onext k' c run Fs ω.1 ω.2)) ≤
          ((agreeA l.n l.rad : ℚ) / (l.n : ℕ)) ^ l.t * (1 - 1 / (Fintype.card F : ℚ)) +
            1 / (Fintype.card F : ℚ) :=
  Bizook.Capstone.C06.switch_holds b l l'

open Classical in
/-- frozen `gamma` body, by hand -/
example (la : LevelShape) (n2 : ℕ+) (K2 rad2 ea eb : ℕ) :
    (levelCode b la).U → (codeAt b n2 K2 rad2).U → (levelCode b la).CA 1 ea →
      (codeAt b n2 K2 rad2).CA 1 eb →
    ∀ (Ga Fw : Fin la.n → F) (G2 W2 : Fin n2 → F) (k' : Fin la.K → F) (σ2 : Fin K2 → F)
      (μ' run : F),
      ¬ GammaPre b la n2 K2 rad2 Fw W2 k' σ2 run →
        (Finset.univ.filter fun γ => CGamma b la n2 K2 rad2 Ga Fw G2 W2 k' σ2 μ' γ run).card ≤
          max (max ea eb) 1 :=
  Bizook.Capstone.C06.gamma_holds b la n2 K2 rad2 ea eb

open Classical in
/-- frozen `term` body, by hand -/
example (la : LevelShape) (n2 : ℕ+) (K2 rad2 t2 : ℕ) :
    ∀ (Ga Fw : Fin la.n → F) (G2 W2 : Fin n2 → F) (k' : Fin la.K → F) (σ2 : Fin K2 → F)
      (μ' γ run : F) (ua : Fin la.K → F) (u2 : Fin K2 → F),
      ¬ CGamma b la n2 K2 rad2 Ga Fw G2 W2 k' σ2 μ' γ run →
        prob (fun ω : QueryTuple la.t la.n × QueryTuple t2 n2 =>
            decide (TermChecks b la n2 K2 Ga Fw G2 W2 k' σ2 μ' γ run ua u2 ω.1 ω.2)) ≤
          max (((agreeA la.n la.rad : ℚ) / (la.n : ℕ)) ^ la.t)
            (((agreeA n2 rad2 : ℚ) / (n2 : ℕ)) ^ t2) :=
  Bizook.Capstone.C06.term_holds b la n2 K2 rad2 t2

/-- frozen `Target` body, by hand (the `let` of the frozen statement is kept) -/
example (sh : Shape) (ca : CACounts) (ca2 : ℕ) :
    (∀ (s : Fin sh.levels.length) (j : ℕ), j < (sh.levels.get s).μ →
        let l := sh.levels.get s
        G06R2.C06.fold b l j (l.μ - j - 1) (ca l (2 ^ (l.μ - j - 1)))) ∧
    (∀ (s : Fin sh.levels.length) (h : s.val + 1 < sh.levels.length),
        G06R2.C06.switch b (sh.levels.get s) (sh.levels.get ⟨s.val + 1, h⟩)) ∧
    G06R2.C06.gamma b sh.last sh.aux.n2 sh.K2 sh.aux.rad2 (ca sh.last 1) ca2 ∧
    G06R2.C06.term b sh.last sh.aux.n2 sh.K2 sh.aux.rad2 sh.aux.t2 :=
  Bizook.Capstone.C06.target sh b ca ca2

end Frozen

/-- the characteristic-free children hold over EVERY finite field (no `CharP`); `term` needs no
`Fintype F` -/
example {F : Type} [Field F] [Fintype F] [DecidableEq F] (b : CodeFam F) (l l' : LevelShape)
    (n2 : ℕ+) (K2 rad2 ea eb : ℕ) :
    G06R2.C06.switch b l l' ∧ G06R2.C06.gamma b l n2 K2 rad2 ea eb :=
  ⟨Bizook.Capstone.C06.switch_holds b l l', Bizook.Capstone.C06.gamma_holds b l n2 K2 rad2 ea eb⟩
example {F : Type} [Field F] [DecidableEq F] (b : CodeFam F) (la : LevelShape) (n2 : ℕ+)
    (K2 rad2 t2 : ℕ) : G06R2.C06.term b la n2 K2 rad2 t2 :=
  Bizook.Capstone.C06.term_holds b la n2 K2 rad2 t2

/-- the frozen sanity instance (TargetsRev2 §10: generic profile shape, GF(2^8), factor-1 counts) -/
example : G06R2.C06.Target shapeN12 paramsGeneric.code (caOf .factor1) 16 :=
  Bizook.Capstone.C06.target _ _ _ _

/-- GF(2^128) with the RS code family at any `β` and both G-4 modes -/
example [DecidableEq Bizook.Capstone.Field128] (sh : Shape) (β : ℕ → Bizook.Capstone.Field128)
    (mode : G4Mode) (ca2 : ℕ) : G06R2.C06.Target sh (rsFam β) (caOf mode) ca2 :=
  Bizook.Capstone.C06.target_field128 _ _ _ _

/-- the code premises of all four conjuncts are exactly what `CodeHyps` + `P.adm` provide -/
example {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ} (P : Params F p q)
    (ca : CACounts) (ca2 : ℕ) (hC : CodeHyps P.code P.shape ca ca2) :
    (levelCode P.code P.shape.last).U ∧
      (codeAt P.code P.shape.aux.n2 P.shape.K2 P.shape.aux.rad2).U ∧
      (levelCode P.code P.shape.last).CA 1 (ca P.shape.last 1) ∧
      (codeAt P.code P.shape.aux.n2 P.shape.K2 P.shape.aux.rad2).CA 1 ca2 :=
  (Bizook.Capstone.C06.premises_of_codeHyps P ca ca2 hC).2.2

#check @G06R2.C06.Target
#check @G06R2.C06.fold
#check @G06R2.C06.switch
#check @G06R2.C06.gamma
#check @G06R2.C06.term
