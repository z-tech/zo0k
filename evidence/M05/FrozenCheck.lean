import Bizook.Capstone.Work.M05

/-! M05 frozen-type check: the delivered theorems against the EXACT frozen `G06R2.M05` targets
(Bizook/Capstone/TargetsRev2.lean; M05 block of rev 5, unchanged in rev 6) at the integrated slots
`obs := M02.obsOf (P00.prover b cs)`, `canon := M02.canon`, `qOf := M02.qOf`, `s2Of := M02.s2Of`
(coordinator instantiation: `b := P.code`, `cs := idx.denote`, `sh := P.shape`), the joint-law
statements, and the budget controls on a concrete budget-violating shape. -/

open IOPContract Bizook.Bsm2 G06R2

#check @G06R2.M05.Target
#check @G06R2.M05.unif
#check @Bizook.Capstone.M05.target
#check @Bizook.Capstone.M05.unif_at
#check @Bizook.Capstone.M05.core_joint_law
#check @Bizook.Capstone.M05.unif_needs_budget

section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ} {sh : Shape}

/-! ### the frozen target at the integrated slots (no extra premise) -/
example (b : CodeFam F) (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) :
    G06R2.M05.Target (sh := sh) b (Bizook.Capstone.M02.obsOf (Bizook.Capstone.P00.prover b cs))
      Bizook.Capstone.M02.canon Bizook.Capstone.M02.qOf Bizook.Capstone.M02.s2Of :=
  Bizook.Capstone.M05.target b cs

/-! ### the frozen target is literally the four conjuncts -/
example (b : CodeFam F) (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) :
    G06R2.M05.Target (sh := sh) b (Bizook.Capstone.M02.obsOf (Bizook.Capstone.P00.prover b cs))
      Bizook.Capstone.M02.canon Bizook.Capstone.M02.qOf Bizook.Capstone.M02.s2Of =
      ((∀ s, G06R2.M05.rows b
          (Bizook.Capstone.M02.obsOf (Bizook.Capstone.P00.prover (sh := sh) b cs))
          Bizook.Capstone.M02.qOf s) ∧
        G06R2.M05.w2 b (Bizook.Capstone.M02.obsOf (Bizook.Capstone.P00.prover (sh := sh) b cs))
          Bizook.Capstone.M02.s2Of ∧
        G06R2.M05.responses
          (Bizook.Capstone.M02.obsOf (Bizook.Capstone.P00.prover (sh := sh) b cs)) ∧
        G06R2.M05.unif b (Bizook.Capstone.M02.obsOf (Bizook.Capstone.P00.prover (sh := sh) b cs))
          Bizook.Capstone.M02.canon) :=
  rfl

/-! ### `unif` is the JOINT law of the WHOLE canonical core vector, premises `Adm`, `PADHyps` -/
example (b : CodeFam F) (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) :
    G06R2.M05.unif b (Bizook.Capstone.M02.obsOf (Bizook.Capstone.P00.prover (sh := sh) b cs))
        Bizook.Capstone.M02.canon =
      (Adm p q sh → PADHyps b sh → ∀ (x : Fin p → F) (w : Fin q → F) (ρ : Chals F p q sh)
        (ev : SimCoins F (ell p q) sh → Bool),
        prob (fun c : Coins F p q sh => ev (Bizook.Capstone.M02.canon ρ
          (Bizook.Capstone.M02.obsOf (Bizook.Capstone.P00.prover b cs) x w c ρ))) =
          prob (fun y : SimCoins F (ell p q) sh => ev (Bizook.Capstone.M02.canon ρ y))) :=
  rfl

/-! ### each conjunct separately -/
example (b : CodeFam F) (cs : Bizook.Capstone.Generic.ConstraintSystem F p q)
    (s : Fin sh.levels.length) :
    G06R2.M05.rows b (Bizook.Capstone.M02.obsOf (Bizook.Capstone.P00.prover (sh := sh) b cs))
      Bizook.Capstone.M02.qOf s :=
  Bizook.Capstone.M05.rows_holds b cs s
example (b : CodeFam F) (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) :
    G06R2.M05.w2 b (Bizook.Capstone.M02.obsOf (Bizook.Capstone.P00.prover (sh := sh) b cs))
      Bizook.Capstone.M02.s2Of :=
  Bizook.Capstone.M05.w2_holds b cs
example (b : CodeFam F) (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) :
    G06R2.M05.responses (Bizook.Capstone.M02.obsOf (Bizook.Capstone.P00.prover (sh := sh) b cs)) :=
  Bizook.Capstone.M05.responses_holds b cs
example (b : CodeFam F) (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) :
    G06R2.M05.unif b (Bizook.Capstone.M02.obsOf (Bizook.Capstone.P00.prover (sh := sh) b cs))
      Bizook.Capstone.M02.canon :=
  Bizook.Capstone.M05.unif_holds b cs

/-! ### generic in the obs slot: the frozen block structure alone gives `unif` -/
example (b : CodeFam F) (obs : G06R2.M02.ObsFn F p q sh) (hfr : G06R2.M04.front obs)
    (hga : G06R2.M04.gadget obs) (hfo : ∀ s, G06R2.M04.fold obs s)
    (hrows : ∀ s, G06R2.M05.rows b obs Bizook.Capstone.M02.qOf s)
    (hw2 : G06R2.M05.w2 b obs Bizook.Capstone.M02.s2Of) (hresp : G06R2.M05.responses obs) :
    G06R2.M05.unif b obs Bizook.Capstone.M02.canon :=
  Bizook.Capstone.M05.unif_of b obs hfr hga hfo hrows hw2 hresp

/-! ### coordinator instantiation (H00/M08: `P.code`, `idx.denote`, `P.shape`) -/
example (P : Params F p q) (idx : SparseIndex F p q) :
    G06R2.M05.Target (sh := P.shape) P.code
      (Bizook.Capstone.M02.obsOf (Bizook.Capstone.P00.prover P.code idx.denote))
      Bizook.Capstone.M02.canon Bizook.Capstone.M02.qOf Bizook.Capstone.M02.s2Of :=
  Bizook.Capstone.M05.target P.code idx.denote

/-! ### joint core simulation: real honest transcript = simulated transcript (whole core) -/
example (b : CodeFam F) (cs : Bizook.Capstone.Generic.ConstraintSystem F p q)
    (verifier : QueryFn F p q sh) (hadm : Adm p q sh) (hPAD : PADHyps b sh) (x : Fin p → F)
    (w : Fin q → F) (ev : Chals F p q sh → SimCoins F (ell p q) sh → Bool) :
    prob (fun cρ : Coins F p q sh × Chals F p q sh =>
        ev cρ.2 (Bizook.Capstone.M02.coreOf cρ.2
          ((mkIOP (Bizook.Capstone.P00.prover b cs) verifier).honest x w cρ.1 cρ.2))) =
      prob (fun ρy : Chals F p q sh × SimCoins F (ell p q) sh =>
        ev ρy.1 (Bizook.Capstone.M02.coreOf ρy.1
          (Bizook.Capstone.M02.psi b cs x ρy.1 (Bizook.Capstone.M02.canon ρy.1 ρy.2)))) :=
  Bizook.Capstone.M05.core_joint_law b cs verifier hadm hPAD x w ev

/-! ### RS instance: premise-free -/
example (P : RSParams F p q) (cs : Bizook.Capstone.Generic.ConstraintSystem F p q)
    (x : Fin p → F) (w : Fin q → F) (ρ : Chals F p q P.shape)
    (ev : SimCoins F (ell p q) P.shape → Bool) :
    prob (fun c : Coins F p q P.shape => ev (Bizook.Capstone.M02.canon ρ
        (Bizook.Capstone.M02.obsOf (Bizook.Capstone.P00.prover (rsFam P.field.β) cs) x w c ρ))) =
      prob (fun y : SimCoins F (ell p q) P.shape => ev (Bizook.Capstone.M02.canon ρ y)) :=
  Bizook.Capstone.M05.unif_rs P cs x w ρ ev
end

/-! ### concrete instances (G06 `shapeS2`, GF(2^8), `p = q = 1`; GF(2^128) at any shape) -/
example (b : CodeFam GF8) (cs : Bizook.Capstone.Generic.ConstraintSystem GF8 1 1) :
    G06R2.M05.Target (sh := shapeS2) b
      (Bizook.Capstone.M02.obsOf (Bizook.Capstone.P00.prover b cs))
      Bizook.Capstone.M02.canon Bizook.Capstone.M02.qOf Bizook.Capstone.M02.s2Of :=
  Bizook.Capstone.M05.target b cs

noncomputable local instance : DecidableEq Bizook.Capstone.Field128 := Classical.decEq _

example (sh : Shape) (b : CodeFam Bizook.Capstone.Field128)
    (cs : Bizook.Capstone.Generic.ConstraintSystem Bizook.Capstone.Field128 3 5) :
    G06R2.M05.Target (sh := sh) b
      (Bizook.Capstone.M02.obsOf (Bizook.Capstone.P00.prover b cs))
      Bizook.Capstone.M02.canon Bizook.Capstone.M02.qOf Bizook.Capstone.M02.s2Of :=
  Bizook.Capstone.M05.target b cs

/-! ### budget control on a concrete budget-violating shape (one extra read row, κ = 1, t = 2):
`Adm` fails, the constant code satisfies `PADHyps`, and the budget-free `unif` conclusion is
FALSE for the honest prover over GF(2^8). -/
def shapeLeak : Shape where
  levels := [{ μ := 0, body := 1, κ := 1, carried := 0, n := 2, rad := 0, t := 2 }]
  aux := { κ2 := 1, n2 := 8, rad2 := 0, t2 := 1 }

example : ¬ Adm 1 1 shapeLeak := fun h => absurd h.2 (by decide)

example (cs : Bizook.Capstone.Generic.ConstraintSystem GF8 1 1) :
    PADHyps (Bizook.Capstone.M05.constCode GF8) shapeLeak ∧
      ¬ ∀ (x : Fin 1 → GF8) (w : Fin 1 → GF8) (ρ : Chals GF8 1 1 shapeLeak)
          (ev : SimCoins GF8 (ell 1 1) shapeLeak → Bool),
        prob (fun c : Coins GF8 1 1 shapeLeak => ev (Bizook.Capstone.M02.canon ρ
            (Bizook.Capstone.M02.obsOf
              (Bizook.Capstone.P00.prover (Bizook.Capstone.M05.constCode GF8) cs) x w c ρ))) =
          prob (fun y : SimCoins GF8 (ell 1 1) shapeLeak => ev (Bizook.Capstone.M02.canon ρ y)) :=
  Bizook.Capstone.M05.unif_needs_budget cs (by decide) (by decide) ⟨0, by decide⟩ rfl
    (by decide) (by decide)
