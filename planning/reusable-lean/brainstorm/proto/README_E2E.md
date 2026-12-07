# Client prototypes on z-lean Stages + pilot IOP compiler (2026-12-04)

Build (scratch only; never `lake build` in bizook). From a scratch dir S:
1. Get Zook's LEAN_PATH once into S/lp.txt. Note: `lake env printenv LEAN_PATH` from the bizook
   root also syncs .lake/packages/sumcheck to the manifest. Avoid that if the checkout must stay
   put; the session used the path list of .lake/packages/*/.lake/build/lib/lean plus the toolchain.
2. z-lean modules missing from the package build: copy the pin's IOPKnowledge/Stages.lean and
   IOPKnowledge/SpotCheck.lean into S/IOPKnowledge/ and compile them there
   (`lean --root=S -o S/IOPKnowledge/X.olean S/IOPKnowledge/X.lean`). Symlink the package's other
   IOPKnowledge oleans into S/IOPKnowledge/ (Lean resolves a module prefix to one root).
3. Compile the pilots (planning/reusable-lean/pilot/: StageProgram, CausalRounds, ObservedVerifier,
   StageContract, StageIOP, HonestStageIOP, in that order) into S/pilot with
   `cd S/pilot; LEAN_PATH=S/pilot:S:$(cat S/lp.txt) lean --root=S/pilot -o X.olean X.lean`.
4. Compile the prototypes as root modules of S, in dependency order, with
   LEAN_PATH=S/pilot:S:$(cat S/lp.txt) and `--root=S -o X.olean`.
   Module names: some files import their scratch names. Copy E2EFold.lean as E2E.lean,
   E2EFoldVar3.lean as E2EVar3.lean, and SeqLayout-based SeqSteps as SeqSteps2.lean (same content as
   SeqSteps.lean but `import SeqLayout`).

Order: RepCursor, SeqCursor, SeqComplete, SeqLayout, SeqSteps, ForEach, ReadAll, HeadRepeat, HVZK,
Reject, CastEnd, HalvingFold, FoldClient, E2E(Fold), E2ESeq, E2ESeq2, LoopClient, LoopClient2,
ZookShape, SpotIOP, SpotMany, SpotManyTight, SumcheckIOP2, SumcheckMv, SumcheckCMv, E2EFoldVar3,
ProductLaw, ProductLaw2, AnswerSplit, MaskedSeq, LoopLaw, LoopSplit, AnswerLocal, MaskedSeq2 (these need IOPKnowledge/SpotCheck and JointLaw).

Files by role:
- Generic (library candidates): RepCursor 37, SeqCursor 59, SeqLayout 75 (SeqComplete 138 is the
  older version with `complete_seq`), SeqSteps 96, ForEach 47, ReadAll 12, HeadRepeat 128, HVZK 24,
  Reject 19, CastEnd 10, ProductLaw2 20 (ProductLaw 34 standalone), AnswerSplit 29, AnswerLocal 21, LoopLaw 24, LoopSplit 28.
- Clients: FoldClient 62, SumcheckRound(2), HalvingFold (+ HalvingFoldEnd), E2EFold 104,
  E2EFoldVar 163 / 2 106 / 3 88, E2EContract (full `Fulfils`, n = 2), MaskedOpen (HVZK toy),
  E2ESeq 63, E2ESeq2 73, LoopClient 53, LoopClient2, ZookShape 104, SumcheckIOP2 146 + SumcheckMv 148
  + SumcheckCMv 20, SpotIOP 115, SpotMany 110, SpotManyTight 126, MaskedSeq 97, MaskedSeq2 92.
- Tools: ZookClosure (adapted GordieHowe ProofClosure; run with plain `lean`, output closure.tsv),
  AuditSurface, Liveness, auto_* sweeps.

Regression (W52, 21:46): every pilot and prototype then existing rebuilt from source with 0 errors and no
sorry. SpotManyTight, ProductLaw(2), AnswerSplit, MaskedSeq, LoopLaw, LoopSplit and AnswerLocal were added after it (W53–W59) and each
compiled with standard axioms. `#print axioms` = propext, Classical.choice, Quot.sound throughout. z-lean pin c5f0499.
