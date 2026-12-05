import Zook.Char2.Capstone.Work.V01
import Zook.Char2.Capstone.Work.S01
import Zook.Char2.Capstone.Work.S06
import Zook.Char2.Capstone.Work.M08
import Zook.Char2.Capstone.Work.V03

open IOPContract Zook.Char2.Bsm2 G06R2

namespace Zook.Char2.Capstone.H00

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}

/-- The same protocol, extractor and simulator certify arbitrary admissible code parameters. -/
def Certified (P : Params F p q) (idx : SparseIndex F p q)
    (decoder : ColDecoder F P.shape.level0.n P.shape.level0.K) (ca : CACounts) (ca2 : ℕ) : Prop :=
  let m := P05.zookModelCA P idx ca ca2
  m.Capstone ∧
    (∃ term, knowledgeWithFor m Unit
      (EB P.code decoder (P05.zookProver P idx) (P05.zookVerifier P idx))
      (nativeState (P05.zookIOP P idx) idx.denote.Sat (DB P.code decoder)
        (chainBad (P05.zookChain P idx)) (roundsOf_pos p q P.shape) term)) ∧
    privacyWithFor m (Chals F p q P.shape × SimCoins F (ell p q) P.shape) (P05.zookSim P idx)

theorem certify (P : Params F p q) (idx : SparseIndex F p q)
    (decoder : ColDecoder F P.shape.level0.n P.shape.level0.K) (ca : CACounts) (ca2 : ℕ)
    (code : CodeHyps P.code P.shape ca ca2)
    (decode : C07.DC P.code P.shape.level0.n P.shape.level0.K P.shape.level0.rad decoder)
    (budget : V03.budgetHyp ca ca2 P) : Certified P idx decoder ca ca2 := by
  obtain ⟨term, knowledge⟩ := S06.target_named P idx decoder ca ca2 code decode
  obtain ⟨privacy, zk⟩ := M08.target P idx (P05.zookLedgerCA P ca ca2) (M08.padHyps_of_codeHyps code)
  refine ⟨ProofTargets.Model.capstone_of_parts _ (S01.target P idx _) ?_ zk
    (V01.target P idx _ _) (V03.budgets P idx _ _ ca ca2 budget), ⟨term, knowledge⟩, privacy⟩
  exact ⟨Unit, inferInstance, inferInstance, _, _, knowledge⟩

theorem rs (mode : G4Mode) (P : RSParams F p q) (idx : SparseIndex F p q)
    (budget : V03.budgetHyp (caOf mode) P.shape.aux.n2 P.toParams) :
    Certified P.toParams idx (C07.decColRS P) (caOf mode) P.shape.aux.n2 :=
  certify _ idx _ _ _ (S06.codeHyps_rs mode P) (C07.c07_target P) budget

end Zook.Char2.Capstone.H00
