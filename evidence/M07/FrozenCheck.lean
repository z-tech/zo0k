import Bizook.Capstone.Work.M07
import Bizook.Capstone.TargetsProfiles

/-! M07 frozen-type check: the delivered theorem against the EXACT frozen `G06R2.M07.Target`
(Bizook/Capstone/TargetsRev2.lean, rev 6: `Adm p q sh →` before `PADHyps b sh →`, explicit
`[CharP F 2]`, free `cs`/`b`/`{sh}`) at the integrated slots `prover := P00.prover b cs`,
`verifier := P01.verifier b cs`, `Psi := M02.psi b cs`, `canon := M02.canon`; its literal
unfolding (whole `View`, every test, exact equality); the H00/M08 instantiation; the RS
instance with both premises discharged; and a concrete GF(2^128) profile. -/

open IOPContract Bizook.Bsm2 G06R2

#check @G06R2.M07.Target
#check @Bizook.Capstone.M07.target
#check @Bizook.Capstone.M07.target_params
#check @Bizook.Capstone.M07.law_params
#check @Bizook.Capstone.M07.law_rs
#check @Bizook.Capstone.M07.law_rs_toParams
#check @Bizook.Capstone.M07.history_law
#check @Bizook.Capstone.M07.run_law
#check @Bizook.Capstone.M07.view_law_of_history
#check @Bizook.Capstone.M07.real_projection
#check @Bizook.Capstone.M07.sim_projection
#check @Bizook.Capstone.M07.Generic.prob_joint_of_fiber

section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ} {sh : Shape}

/-! ### the frozen target at the integrated slots (no extra premise) -/
example (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F) :
    G06R2.M07.Target (sh := sh) cs b (Bizook.Capstone.P00.prover b cs)
      (Bizook.Capstone.P01.verifier b cs) (Bizook.Capstone.M02.psi b cs) Bizook.Capstone.M02.canon :=
  Bizook.Capstone.M07.target cs b

/-! ### the frozen target is literally: `Adm → PADHyps → ∀ Sat x w, ∀ test of the WHOLE View,
real law = simulator law` (exact equality, `ζ = 0`) -/
example (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F) :
    G06R2.M07.Target (sh := sh) cs b (Bizook.Capstone.P00.prover b cs)
        (Bizook.Capstone.P01.verifier b cs) (Bizook.Capstone.M02.psi b cs) Bizook.Capstone.M02.canon =
      (Adm p q sh → PADHyps b sh → ∀ x w, cs.Sat x w →
        ∀ test : View (Fin p → F) (fun _ => F) (len p q sh) (Rand F p q sh) (roundsOf p q sh) → Bool,
          prob (fun cρ : Coins F p q sh × Chals F p q sh =>
              test ((mkIOP (Bizook.Capstone.P00.prover b cs) (Bizook.Capstone.P01.verifier b cs)).view
                x w cρ.1 cρ.2)) =
            prob (fun ρy : Chals F p q sh × SimCoins F (ell p q) sh =>
              test (M03.simOf (Bizook.Capstone.P01.verifier b cs) (Bizook.Capstone.M02.psi b cs)
                Bizook.Capstone.M02.canon x ρy))) :=
  rfl

/-! ### the same statement with the NAMED simulator `M03.sim` (M03's slot pin, by `rfl`) -/
example (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
    (hadm : Adm p q sh) (hPAD : PADHyps b sh) (x : Fin p → F) (w : Fin q → F) (hsat : cs.Sat x w)
    (test : View (Fin p → F) (fun _ => F) (len p q sh) (Rand F p q sh) (roundsOf p q sh) → Bool) :
    prob (fun cρ : Coins F p q sh × Chals F p q sh =>
        test ((mkIOP (Bizook.Capstone.P00.prover b cs) (Bizook.Capstone.P01.verifier b cs)).view
          x w cρ.1 cρ.2)) =
      prob (fun ρy : Chals F p q sh × SimCoins F (ell p q) sh =>
        test (Bizook.Capstone.M03.sim b cs (Bizook.Capstone.P01.verifier b cs) x ρy)) :=
  Bizook.Capstone.M07.target cs b hadm hPAD x w hsat test

/-! ### the frozen named-simulator body `ZeroKnowledgeWith` at error `ζ = 0` for the assembled
IOP (a consequence; M08 owns the `mkModel` statement) -/
example (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
    (hadm : Adm p q sh) (hPAD : PADHyps b sh) :
    G06R2.ZeroKnowledgeWith (mkIOP (Bizook.Capstone.P00.prover b cs) (Bizook.Capstone.P01.verifier b cs))
      cs.Sat (fun _ => 0) (Chals F p q sh × SimCoins F (ell p q) sh)
      (M03.simOf (Bizook.Capstone.P01.verifier b cs) (Bizook.Capstone.M02.psi b cs)
        Bizook.Capstone.M02.canon) := by
  intro x w hsat test
  exact (abs_eq_zero.mpr (sub_eq_zero.mpr
    (Bizook.Capstone.M07.target cs b hadm hPAD x w hsat test))).le

/-! ### H00/M08 instantiation `(idx.denote, P.code, P.shape)`; `Adm` from `P.adm` -/
example (P : Params F p q) (idx : SparseIndex F p q) :
    G06R2.M07.Target (sh := P.shape) idx.denote P.code (Bizook.Capstone.P00.prover P.code idx.denote)
      (Bizook.Capstone.P01.verifier P.code idx.denote) (Bizook.Capstone.M02.psi P.code idx.denote)
      Bizook.Capstone.M02.canon :=
  Bizook.Capstone.M07.target_params P idx

example (P : Params F p q) (idx : SparseIndex F p q) (hPAD : PADHyps P.code P.shape) :
    ∀ x w, idx.denote.Sat x w →
      ∀ test : View (Fin p → F) (fun _ => F) (len p q P.shape) (Rand F p q P.shape)
          (roundsOf p q P.shape) → Bool,
        prob (fun cρ : Coins F p q P.shape × Chals F p q P.shape =>
            test ((mkIOP (Bizook.Capstone.P00.prover P.code idx.denote)
              (Bizook.Capstone.P01.verifier P.code idx.denote)).view x w cρ.1 cρ.2)) =
          prob (fun ρy : Chals F p q P.shape × SimCoins F (ell p q) P.shape =>
            test (M03.simOf (Bizook.Capstone.P01.verifier P.code idx.denote)
              (Bizook.Capstone.M02.psi P.code idx.denote) Bizook.Capstone.M02.canon x ρy)) :=
  Bizook.Capstone.M07.law_params P idx hPAD

/-! ### RS bundles: the frozen target's premises are both discharged (`P.adm`,
`C08.rsParams_padHyps`); the code is `P.toParams.code = rsFam P.field.β` -/
example (P : RSParams F p q) :
    Adm p q P.toParams.shape ∧ PADHyps P.toParams.code P.toParams.shape :=
  ⟨P.toParams.adm, Bizook.Capstone.C08.rsParams_padHyps P⟩

example (P : RSParams F p q) (idx : SparseIndex F p q) :
    ∀ x w, idx.denote.Sat x w →
      ∀ test : View (Fin p → F) (fun _ => F) (len p q P.shape) (Rand F p q P.shape)
          (roundsOf p q P.shape) → Bool,
        prob (fun cρ : Coins F p q P.shape × Chals F p q P.shape =>
            test ((mkIOP (Bizook.Capstone.P00.prover (rsFam P.field.β) idx.denote)
              (Bizook.Capstone.P01.verifier (rsFam P.field.β) idx.denote)).view x w cρ.1 cρ.2)) =
          prob (fun ρy : Chals F p q P.shape × SimCoins F (ell p q) P.shape =>
            test (M03.simOf (Bizook.Capstone.P01.verifier (rsFam P.field.β) idx.denote)
              (Bizook.Capstone.M02.psi (rsFam P.field.β) idx.denote) Bizook.Capstone.M02.canon x ρy)) :=
  Bizook.Capstone.M07.law_rs P idx

/-! ### exact projection identities (no premise) -/
example (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F) (x : Fin p → F)
    (w : Fin q → F) (c : Coins F p q sh) (ρ : Chals F p q sh) :
    (mkIOP (Bizook.Capstone.P00.prover b cs) (Bizook.Capstone.P01.verifier b cs)).view x w c ρ =
      Bizook.Capstone.M02.projectView (Bizook.Capstone.P01.verifier b cs) x ρ
        (Bizook.Capstone.M02.answersOfHistory (Bizook.Capstone.M02.history ρ
          ((mkIOP (Bizook.Capstone.P00.prover b cs) (Bizook.Capstone.P01.verifier b cs)).honest
            x w c ρ))) :=
  Bizook.Capstone.M07.real_projection cs b x w c ρ
example (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F) (x : Fin p → F)
    (ρ : Chals F p q sh) (y : SimCoins F (ell p q) sh) :
    M03.simOf (Bizook.Capstone.P01.verifier b cs) (Bizook.Capstone.M02.psi b cs)
        Bizook.Capstone.M02.canon x (ρ, y) =
      Bizook.Capstone.M02.projectView (Bizook.Capstone.P01.verifier b cs) x ρ
        (Bizook.Capstone.M02.answersOfHistory (Bizook.Capstone.M02.history ρ
          (Bizook.Capstone.M02.psi b cs x ρ (Bizook.Capstone.M02.canon ρ y)))) :=
  Bizook.Capstone.M07.sim_projection cs b x ρ y
end

/-! ### concrete instances: GF(2^8) at `shapeS2`; the GF(2^128) SM-R 2^20 RS profile
(`G06R2.Profiles.rsParams20`, both premises discharged, only `Sat` remains) -/
example (cs : Bizook.Capstone.Generic.ConstraintSystem GF8 1 1) (b : CodeFam GF8) :
    G06R2.M07.Target (sh := shapeS2) cs b (Bizook.Capstone.P00.prover b cs)
      (Bizook.Capstone.P01.verifier b cs) (Bizook.Capstone.M02.psi b cs) Bizook.Capstone.M02.canon :=
  Bizook.Capstone.M07.target cs b

noncomputable local instance : DecidableEq Bizook.Capstone.Field128 := Classical.decEq _

example (idx : SparseIndex Bizook.Capstone.Field128 64 (2 ^ 20 - 64)) :
    ∀ x w, idx.denote.Sat x w →
      ∀ test : View (Fin 64 → Bizook.Capstone.Field128) (fun _ => Bizook.Capstone.Field128)
          (len 64 (2 ^ 20 - 64) G06R2.Profiles.rsParams20.shape)
          (Rand Bizook.Capstone.Field128 64 (2 ^ 20 - 64) G06R2.Profiles.rsParams20.shape)
          (roundsOf 64 (2 ^ 20 - 64) G06R2.Profiles.rsParams20.shape) → Bool,
        prob (fun cρ : Coins Bizook.Capstone.Field128 64 (2 ^ 20 - 64) G06R2.Profiles.rsParams20.shape ×
              Chals Bizook.Capstone.Field128 64 (2 ^ 20 - 64) G06R2.Profiles.rsParams20.shape =>
            test ((mkIOP
              (Bizook.Capstone.P00.prover (rsFam G06R2.Profiles.rsParams20.field.β) idx.denote)
              (Bizook.Capstone.P01.verifier (rsFam G06R2.Profiles.rsParams20.field.β) idx.denote)).view
                x w cρ.1 cρ.2)) =
          prob (fun ρy : Chals Bizook.Capstone.Field128 64 (2 ^ 20 - 64) G06R2.Profiles.rsParams20.shape ×
              SimCoins Bizook.Capstone.Field128 (ell 64 (2 ^ 20 - 64)) G06R2.Profiles.rsParams20.shape =>
            test (M03.simOf
              (Bizook.Capstone.P01.verifier (rsFam G06R2.Profiles.rsParams20.field.β) idx.denote)
              (Bizook.Capstone.M02.psi (rsFam G06R2.Profiles.rsParams20.field.β) idx.denote)
              Bizook.Capstone.M02.canon x ρy)) :=
  Bizook.Capstone.M07.law_rs G06R2.Profiles.rsParams20 idx
