# H02 canonical closure (coordinator, 2026-11-21)

Two independent audits, both ACCEPT WITH CORRECTIONS, no Lean statement/proof change required:
- evidence/H02/AUDIT.md   (auditor 1: clean-clone build 4106 jobs, 596 constants std axioms, leanchecker replay)
- evidence/H02/r2/AUDIT.md (auditor 2: same + nanoda re-typecheck of 43,758-declaration headline closure, own Semantics/Soundness restatement)
They agree on verdict and scope. Canonical corrections (binding on H03 and the paper; see AUDIT.md section 6 for detail):
1. Size scope: premise-free GF(2^128) capstone audited at p=64, N=2^k, k in {16,19,20,23,24}. Nine-size extension (Work/V04All, Work/H04All) NOT covered; needs a delta H02 before H03 cites it. Never write "every N<=2^24" for the audited revision.
2. E_B, BW decoder, simulator, prover, verifier are noncomputable Lean definitions: explicit as algorithms, not executable; efficiency is paper-only (B01); D-4 open.
3. Q4: any "terminal <=512" sentence names reading (A). Security theorems are Q4-independent.
4. Generic theorem is code-generic only (layout/schedule fixed); premises CodeHyps (CA(w) assumed), C07.DC, budgetHyp.
5. Ledger hygiene: TargetsProfiles sha 42cdc1a4... added to evidence/G06/SHA256SUMS; credential_policy path dependency to be pinned/vendored (outside capstone closure); headline name is H04.corollary_bizookModel128.
6. Use grep -F for scans; axiom census is the authoritative evidence.
Not proved anywhere: compiled security (Merkle/FS/QROM), Rust behaviour, wall-clock numbers, malicious-verifier ZK.

## Delta H02 (nine-size extension) — ACCEPT WITH CORRECTIONS (evidence/H02/delta/AUDIT.md)
Clean build 4108 jobs; 314 constants std axioms; leanchecker + nanoda (43,997 decls) pass; shapes match SPEC v3.4 s13.1; non-vacuous. Binding scope for H03/paper:
- Premise-free capstone at p=64, N=2^k, every k in 16..24, both modes; never "every N<=2^24".
- Nine-size theorems use smr24fb (lambda_q=103) in both modes; H04.profile .factor1 24 is the archived smr24 shape, do not mix numbers.
- corollary_profileAll_both states only the capstone conjunct.
- Rule-to-generator agreement is by byte-identical 570-line run + reading, not a Lean theorem. Cite noShapeBelow for "no shape below 2^16" (k=6..15).
- Same caveats as H02 item 2-4 apply (noncomputable E_B/decoder/simulator, Q4 reading A, code-generic only).
- Thinnest margin 0.060 bit at 2^23 (column-union ledger). SPEC "pending V04 extension" notes (s0, s0.1, s2.2, s13.4) obsolete; "5<=k<=15" should read "6<=k<=15".
- CLOSURE wording fixes owed in evidence/V04All, H04All: "97 printed"; ofReduceBool check is vacuous in v4.35; SPEC values checked against transcribed literals (transcription now confirmed).
