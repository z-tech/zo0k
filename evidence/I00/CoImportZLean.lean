import Bizook.Capstone.Work.I00
import InteractiveProtocol.Properties.Probability
import SumcheckProtocol.Properties.Probability.Challenges

/-! I00 is importable next to z-lean's InteractiveProtocol / SumcheckProtocol probability.
The composite `probOverChallenges = probEvent = IOPContract.prob` is shown here with the
same proof as the staged z-lean lemma `probEvent_eq_card_div`
(/private/tmp/bizook-swarm/z-lean-work/Probability/I00UniformCarriers.lean), which Bizook
cannot import until it is merged upstream. -/

open IOPContract Bizook.Capstone.I00

example {C : Type} {n : ℕ} [Fintype C] (E : (Fin n → C) → Prop) [DecidablePred E] :
    probOverChallenges E = prob (fun r => decide (E r)) := by
  rw [prob_decide]
  unfold probOverChallenges probEvent allChallenges
  simp only [Finset.card_univ]
  congr 3
  ext x
  simp only [Finset.mem_filter]
