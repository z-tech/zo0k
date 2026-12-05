import Zook.Char2.Capstone.Work.M07
import Zook.Char2.Capstone.Work.P05

import IOPKnowledge.PerfectSimulation

open IOPContract Zook.Char2.Bsm2 G06R2

namespace Zook.Char2.Capstone.M08

section Target
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}

/-- **M08 (frozen `G06R2.M08.Target`, rev 7)** at the integrated slots `P00.prover`,
`P01.verifier`, `M02.psi`, `M02.canon`, for EVERY ledger `κ`. Under the frozen premise `PADHyps`
(and `Adm := P.adm`): the named simulator `M03.simOf` (coins `Chals × SimCoins`, finite, nonempty)
meets `privacyWithFor` with error `0` — for every satisfying `(x, w)` the joint law of the whole
contract `View` EQUALS the simulator's — and the model satisfies the contract target
`Generic.Targets.privacyFor` (= `Model.HonestVerifierZK`). -/
theorem target (P : Params F p q) (idx : SparseIndex F p q) (κ : Ledger F p) :
    G06R2.M08.Target P idx (Zook.Char2.Capstone.P00.prover P.code idx.denote)
      (Zook.Char2.Capstone.P01.verifier P.code idx.denote) κ (Zook.Char2.Capstone.M02.psi P.code idx.denote)
      Zook.Char2.Capstone.M02.canon := by
  intro pad
  have named := IOPKnowledge.PerfectSimulation.named_of_law (mkIOP _ _) idx.denote.Sat
    (M03.simOf _ _ _) (Zook.Char2.Capstone.M07.target_params P idx P.adm pad)
  exact ⟨named, _, inferInstance, inferInstance, _, named⟩

/-- the frozen `CodeHyps` (H00's code premise) contains `PADHyps` (projection; no new content) -/
theorem padHyps_of_codeHyps {cf : CodeFam F} {sh : Shape} {ca : CACounts} {ca2 : ℕ}
    (h : CodeHyps cf sh ca ca2) : PADHyps cf sh :=
  ⟨fun l hl => (h.1 l hl).2.2.1, h.2.2.2.2.1⟩

end Target

end Zook.Char2.Capstone.M08
