import LoopClient
import ReadAll
open IOPContract StageProgram
/-- the halving loop with the read-all verifier: unconditional completeness -/
theorem LoopClient.complete' (F : Type) [Field F] [Fintype F] [DecidableEq F] (n0 : ℕ) :
    ((LoopClient.honest F n0).author (fun x => (x, x)) (LoopClient.layout F n0)
      (readAll (LoopClient.proto F n0) (fun x => (x, x)) (LoopClient.layout F n0))).toIOP.Complete
      (fun _ _ => True) :=
  LoopClient.complete F n0 _ (readAll_finalLaw (LoopClient.honest F n0) _ _ (LoopClient.layout F n0))
#print axioms LoopClient.complete'
