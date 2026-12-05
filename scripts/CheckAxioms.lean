import Zook.Char2
import Upstreaming
import Lean

/-! Check the public capstone and the reusable mathematics without additional axioms. -/
open Lean Elab Command in
run_cmd do
  let names := #[
    ``Zook.Char2.Capstone.H04All.corollary_profileAll,
    ``Zook.Char2.Capstone.H04All.corollary_profileAll_both,
    ``Zook.Char2.Capstone.H04All.capstone_profileAll128,
    ``Zook.Char2.Capstone.CommittedVerifier.accepts_honest,
    ``Zook.Char2.Capstone.CommittedVerifier.binding_break_of_verify,
    ``LinearCodes.Uniform.seedProb_adaptive_joint_mask,
    ``LinearCodes.SuffixMask.cube_sufMask,
    ``LinearCodes.Sampling.exists_sample,
    ``Upstreaming.Folding.foldsN_congr,
    ``Upstreaming.SumcheckAgreement.card_agree_le,
    ``IOPKnowledge.RoundReduction.card_agree_le_poly,
    ``Zook.Char2.Capstone.R06.alpha_holds]
  for name in names do
    let axioms ← Lean.collectAxioms name
    unless axioms.all (fun a => #[``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError "Unexpected axioms for {name}: {axioms}"
    logInfo m!"{name}: {axioms}"
