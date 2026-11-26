import Bizook.Capstone.Work.P04

/-! P04 frozen check against `Bizook/Capstone/TargetsRev2.lean` (rev 6 on disk; its P04 namespace
is the rev-5 statement: `Adm p q sh →` before `∀ x w c ρ, cs.Sat x w → …`). -/

open IOPContract Bizook.Bsm2 G06R2 Bizook.Capstone

#check @G06R2.P04.Target
#check @P04.target

/-- the frozen target at the integrated slots: P00 prover, P01 verifier and decision core,
M02 history `obsOf` and virtual proof `psi` -/
example {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ} {sh : Shape}
    (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F) :
    G06R2.P04.Target (sh := sh) cs (P00.prover b cs) (P01.verifier b cs) (P01.decisionCore b cs)
      (M02.obsOf (P00.prover b cs)) (M02.psi b cs) :=
  P04.target cs b

/-- the same with the rev-5 body restated by hand (only premise besides `Sat`: `Adm`; no `UHyps`) -/
example {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ} {sh : Shape}
    (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F) :
    Adm p q sh → ∀ x w (c : Coins F p q sh) (ρ : Chals F p q sh), cs.Sat x w →
      ((P01.verifier b cs x ρ).run ((mkIOP (P00.prover b cs) (P01.verifier b cs)).honest x w c ρ)).2 =
          ((P01.verifier b cs x ρ).run (M02.psi b cs x ρ (M02.obsOf (P00.prover b cs) x w c ρ))).2 ∧
        (mkIOP (P00.prover b cs) (P01.verifier b cs)).decision x
            ((mkIOP (P00.prover b cs) (P01.verifier b cs)).honest x w c ρ) ρ =
          P01.decisionCore b cs x ((mkIOP (P00.prover b cs) (P01.verifier b cs)).honest x w c ρ) ρ :=
  P04.target cs b

/-- H00 instantiation `(idx.denote, P.code, P.shape)`; `Adm` is discharged by `P.adm` -/
example {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}
    (P : Params F p q) (idx : SparseIndex F p q) :
    G06R2.P04.Target (sh := P.shape) idx.denote (P00.prover P.code idx.denote)
      (P01.verifier P.code idx.denote) (P01.decisionCore P.code idx.denote)
      (M02.obsOf (P00.prover P.code idx.denote)) (M02.psi P.code idx.denote) :=
  P04.target_params P idx

example {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}
    (P : Params F p q) (idx : SparseIndex F p q) (x : Fin p → F) (w : Fin q → F)
    (c : Coins F p q P.shape) (ρ : Chals F p q P.shape) (hsat : idx.denote.Sat x w) :
    ((P01.verifier P.code idx.denote x ρ).run
        ((mkIOP (P00.prover P.code idx.denote) (P01.verifier P.code idx.denote)).honest x w c ρ)).2 =
      ((P01.verifier P.code idx.denote x ρ).run
        (M02.psi P.code idx.denote x ρ (M02.obsOf (P00.prover P.code idx.denote) x w c ρ))).2 :=
  (P04.target_params P idx P.adm x w c ρ hsat).1

/-! (★) and the shared objects of completeness / ZK -/

-- derived cells `G_a ‖ G2 ‖ µ'` of the honest blinder string = the cells `Ψ` rebuilds from `obs`
#check @P04.derived_honest
-- every read cell (core and derived) agrees
#check @P04.honest_agreeOn_psi
-- the honest view IS the frozen simulator form at `(ρ, obs)` (M07's object)
example {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ} {sh : Shape}
    (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F) (hadm : Adm p q sh)
    (x : Fin p → F) (w : Fin q → F) (c : Coins F p q sh) (ρ : Chals F p q sh) (hsat : cs.Sat x w) :
    (mkIOP (P00.prover b cs) (P01.verifier b cs)).view x w c ρ =
      M03.simOf (P01.verifier b cs) (M02.psi b cs) M02.canon x (ρ, M02.obsOf (P00.prover b cs) x w c ρ) :=
  P04.view_eq_simOf cs b hadm x w c ρ hsat
-- the honest view is `projectView` of the history of `Ψ(obs)`
#check @P04.view_eq_projectView_psi
-- the honest decision is the decision core of `Ψ(obs)`
#check @P04.decision_eq_psi
-- general (any proof sequence passing the terminal checks): `Ψ ∘ coreOf` reproduces the read list
#check @P04.psi_read
#check @P04.stage_eq
#check @P04.blind_read

/-! Regression control: the rev-4 body (no `Adm`) is false at P03's non-admissible control shape. -/
example {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    (cs : Bizook.Capstone.Generic.ConstraintSystem F 0 0) :
    ¬ P04.Control.preP04 (sh := P03.Control.shE) cs (P00.prover P03.Control.idCode cs)
        (P01.verifier P03.Control.idCode cs) (P01.decisionCore P03.Control.idCode cs)
        (M02.obsOf (P00.prover P03.Control.idCode cs)) (M02.psi P03.Control.idCode cs) :=
  P04.Control.p04_preRepair_false cs
example (p q : ℕ) : ¬ Adm p q P03.Control.shE := P03.Control.shE_not_adm p q
example {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ} {sh : Shape}
    (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (prover : ProverFn F p q sh)
    (verifier : QueryFn F p q sh)
    (decisionCore : (Fin p → F) → Proofs F p q sh → Chals F p q sh → Bool)
    (obs : G06R2.M02.ObsFn F p q sh) (Psi : G06R2.M02.PsiFn F p q sh) :
    G06R2.P04.Target cs prover verifier decisionCore obs Psi ↔
      (Adm p q sh → P04.Control.preP04 cs prover verifier decisionCore obs Psi) :=
  P04.Control.target_iff_pre cs prover verifier decisionCore obs Psi
