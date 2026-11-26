# Audit of the V04All / H04All delta (independent re-run, read-only)

Prepared 2026-11-26. Method: Lean v4.35.0 (`elan run leanprover/lean4:v4.35.0 lean`) on scratch files in `/private/tmp/rp`, loading the repo's existing `.lake/build` and package oleans through `LEAN_PATH` (no `lake`, nothing written into the repo or `.lake`). Scripts and raw outputs saved here: `ClosureScan.lean`/`.out`/`_audit.out`, `Headline.lean`/`headline_before.out`. Labels: [checked] run or read this session; [derived]; [unverified].

Context: an H02 delta audit already exists (`evidence/H02/delta/AUDIT.md`: clean build 4108 jobs, 314 constants std axioms, leanchecker + nanoda on 43,997 decls). The runbook's premise that AxiomAudit.lean "does not cover" the delta is true of `evidence/H02/AxiomAudit.lean` (its `auditedModules` stops at V04, H04) but the delta is covered by the separate `evidence/H02/delta/` audit. My independent numbers agree: 314.

**Caveat on freshness [checked/unverified]:** this run used the oleans in `.lake/build` as they are. One module in the closure, `Bizook/Capstone/Work/I01.lean` (mtime Nov 19 18:47), is newer than its `I01.olean` (Nov 19 18:45); all other 76 repo modules in the closure are older than their oleans. Whether the olean reflects the current I01 source is **[unverified]** (Lake would rebuild; I did not run `lake`). A clean scratch rebuild would settle it.

## 1. Axiom census [checked]
`#print axioms` (all give exactly `[propext, Classical.choice, Quot.sound]`): `H04All.corollary_profileAll`, `H04All.profileAll`, `H04All.capstone_profileAll128`, `H04All.corollary_profileAll_both`, `V04All.h04_premisesAll`, `H04.target`, `H04.corollary_bizookModel128`.
`Lean.collectAxioms` over **every constant declared in the modules `Work.V04All` and `Work.H04All`: 314 constants, 0 with a non-standard axiom** (includes auxiliary `_proof_*`, `eq_*`, `_sunfold`). Over the entire repo closure of the headline (2,969 repo constants): 0 non-standard; union of axioms = {propext, Classical.choice, Quot.sound}. `sorryAx` and `Lean.ofReduceBool` (what `native_decide` leaves) are absent from every collected axiom set. No `axiom` declaration exists in any repo module (scan of the whole `import Bizook Zook Review Upstreaming` environment: 0 `LOCALAXIOM`). Opaque/partial/unsafe constants in the closure: only 22 `opaque` from Mathlib/Init (Real `wrapped`, `String.Internal.append`, ...), none from this repo.
Source text scan (comments and docstrings stripped) of all 77 repo modules in the import closure for `sorry`, `admit`, `native_decide`, `axiom`, `opaque`, `implemented_by`, `@[extern`, `unsafe`, `ofReduceBool`: **0 hits**. (The word "sorry" appears once each in `V04All.lean`/`H04All.lean`, inside the "No `sorry`..." docstring.)
Not covered here [unverified]: kernel replay (`leanchecker`/nanoda) - rely on H02/delta (`leanchecker.out`, `nanoda.out`), not re-run.

## 2. The actual statement [checked; full print in `headline_before.out`, `ClosureScan.out`]
```
theorem Bizook.Capstone.H04All.corollary_profileAll
  (mode : G06R2.G4Mode) (k : ℕ) (h16 : 16 ≤ k) (h24 : k ≤ 24)
  (idx : Bizook.Bsm2.SparseIndex Field128 64 (2 ^ k - 64)) :
  capstoneFor (P05.bizookModel128 (V04All.rsParamsAll mode k h16 h24) idx mode) ∧
  (∃ hterm : G06R2.TerminalLaw (P05.bizookIOP P.toParams idx) (Zook.R1CS.Sat idx.denote)
        (DB (rsFam P.field.β) (C07.decColRS P)) (chainBad (P05.bizookChain P.toParams idx)) (roundsOf_pos ..),
      knowledgeWithFor (P05.bizookModel128 P idx mode) Unit
        (EB (rsFam P.field.β) (C07.decColRS P) (P05.bizookProver P.toParams idx) (P05.bizookVerifier P.toParams idx))
        (nativeState (P05.bizookIOP P.toParams idx) (Zook.R1CS.Sat idx.denote) (DB ..) (chainBad ..) (roundsOf_pos ..) hterm)) ∧
  privacyWithFor (P05.bizookModel128 P idx mode)
      (Chals Field128 64 (2^k-64) P.shape × SimCoins Field128 (ell 64 (2^k-64)) P.shape)
      (P05.bizookSim P.toParams idx)          -- P := V04All.rsParamsAll mode k h16 h24
```
Supporting definitions [checked]: `Field128 := GaloisField 2 128` with `inferInstance : CharP Field128 2`; `capstoneFor model := ProofTargets.Model.Capstone model := m.Contract ∧ m.BoundsValid`; `Model.Contract m := m.protocol.Fulfils R m.bounds.knowledgeError m.bounds.privacyError m.bounds.queries`; `privacyWithFor model C S := ZeroKnowledgeWith model.protocol (Zook.R1CS.Sat cs) model.bounds.privacyError C S`; `h04_premisesAll : 64 + (2^k-64) ≤ 2^24 ∧ knowledgeBudget = 1/2^100 ∧ V03.budgetHyp ...` (the three frozen premises of `H04.Target`, proved).

Match against the runbook claim:
- **premise-free over Field128 (char 2), k = 16..24, p = 64**: confirmed. The only hypotheses are `h16 : 16 ≤ k`, `h24 : k ≤ 24` (plus free `mode`, `idx`). [checked]
- **contract capstone**: conjunct 1 (`Model.Capstone` = `Contract ∧ BoundsValid`). [checked] I did not inspect `IOPContract.IOP.Fulfils` itself in this pass [unverified: that it is the intended completeness + knowledge + ZK notion; Review/IOPContract.lean is the human-review boundary].
- **knowledge soundness with named extractor `E_B` and native state function**: confirmed in the statement (`EB`, `nativeState`; Unit extractor coins). [checked] Existence of `hterm : TerminalLaw ...` is part of the conjunct (an `∃` over a proof-relevant Prop).
- **HVZK error 0 with named simulator `bizookSim`**: simulator confirmed. The error value is *not visible in the statement*: it is `model.bounds.privacyError`, which is `0` by `P05.privacyError_eq` (`Work/P05.lean:192`, `:= rfl`), and the model's `bounds` field is set in `TargetsRev2.lean:278` (`mkModel`: `privacyError := fun _ => privacyBudget`) with `privacyBudget` = 0 per the P05 docstring `Work/P05.lean:32`. [checked by reading source; not re-executed] Recommendation: have the README quote `privacyError_eq` next to the theorem; a reader of the type alone cannot see "error 0".
- **only propext/Classical.choice/Quot.sound; 0 real sorries**: confirmed (section 1).
- Scope qualifiers the runbook should keep [derived from the statement + H02/delta/AUDIT]: fixed `p = 64`, `q = 2^k - 64` (not arbitrary R1CS size); ZK is *honest-verifier*; the model is the ideal IOP, noncomputable (`EB`, simulator, prover/verifier are Lean `noncomputable` defs), not the compiled Merkle/Fiat-Shamir protocol; unique-decoding RS instance; Q4 reading (A); local `DecidableEq Field128 := Classical.decEq _` instance (line 41) used throughout; the generic theorem's `CodeHyps`/`C07.DC` premises are discharged for this instance [per H02 delta; not re-derived here].

## 3. Claims in STATUS.txt:30-31 and README.md:10 [checked: read verbatim]
- `STATUS.txt:30-31`: "The named full IOP/capstone still requires its explicit Query program, state function, extractor and simulator." **Contradicted**: the theorem's own statement contains the named verifier/query (`bizookVerifier`), state function (`nativeState`), extractor (`EB`), simulator (`bizookSim`), and the theorem is proved. As the runbook says.
- `README.md:10`: "Neither complete protocol has an IOP/Fulfils proof yet." **Contradicted for Bizook** by `corollary_profileAll` (conjunct 1 is `Contract`, i.e. `Fulfils`, for `bizookModel128`). The word "Neither" also covers Zook: **not contradicted for Zook** [derived: `Zook/` contains no `Fulfils` proof; `Zook/ContractTargets.lean:42` is only a target]. The runbook's blanket "FALSE" is therefore right for Bizook, but a rewrite must state that Zook-as-paper-model still has no Fulfils proof unless the char-2 merge claims it (the runbook's decision: the proof is *of* Zook in char 2, which is a claim about the correspondence, not a Lean fact).
- Further stale lines the runbook does not list [checked]: `README.txt:8-9` ("Neither complete protocol has yet been constructed as an IOPContract.IOP or proved to satisfy IOPContract.IOP.Fulfils"), `STATUS.txt:9-10` ("No new security theorem is claimed"), `STATUS.txt:14` ("No actual secure model is claimed"), `STATUS.txt:41-42` ("Neither complete Zook nor complete Bizook is currently an IOPContract.IOP value with a proof of ... Fulfils"), `README.md:5` (`Upstream/Lift.lean` - directory is `Upstreaming/`). `HANDOFF.txt:55` already speaks of `Model.Capstone` combining the actual Fulfils contract with bounds.

## 4. The unpinned `credential_policy` dependency [checked]
`lakefile.toml:15-16`: `[[require]] name = "credential_policy" path = "../anonymous_credentials/shared/credential-policy"`; `lake-manifest.json:36-39` records `"type": "path"`, `"dir": "../anonymous_credentials/shared/credential-policy"` (no rev, no hash; the sibling checkout exists at `/Users/zitek/Documents/GitHub/anonymous_credentials/shared/credential-policy` and has its own built `.lake`). Other requires are git-pinned (CompPoly, z-lean `sumcheck`, ArkLib) except `mathlib` (`rev = "v4.35.0"`, scope, tag-pinned).
**What imports it** (import statements, [checked]): only `Review/EID.lean:3` (`import CredentialPolicy`) and `Review/EIDStructured.lean:2` (`import CredentialPolicy.Disclosure`). Transitively: `Review.EIDPolicyTests`, `Review.EIDStructuredTests`, the aggregator `Review.lean`, `Zook/Statement/EID.lean` and the aggregator `Zook.lean`.
**The headline closure does not import it** (77-module closure contains no `CredentialPolicy*`; `Bizook.lean` imports only `Review.IOPContract` from Review). Hence: (i) the theorem and its `#print axioms` do not depend on credential_policy [checked]; (ii) however, a Lake *workspace* load resolves every `[[require]]`, so `lake build Bizook` from a clean clone without the sibling directory fails at dependency resolution regardless of which target is requested [derived from Lake behaviour; not tested here]; (iii) `defaultTargets` includes `Review`, `Zook`, `Review.EIDPolicyTests`, `Review.EIDStructuredTests`, so a plain `lake build` needs it for real. Options (not decided): pin to a git rev; or split the EID/credential files (`Review/EID*.lean`, `Zook/Statement/EID.lean`) into a separate lib/package so the core lakefile has no path require.
My run needed no credential_policy olean for the headline module (I added its path to `LEAN_PATH` only for the whole-environment collision scan, which imports `Review`/`Zook`).

## 5. Open items [unverified]
1. Whether I01's olean matches current source (clean scratch rebuild).
2. Kernel replay not repeated (cite H02/delta).
3. Name-resolution hazards of a merged namespace (CLOSURE.md section 5) - needs a scratch build after a trial rename.
