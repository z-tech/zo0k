# Decisions taken 2026-12-05 (made by Claude at the user's request; reversible)

Context: Zook Lean at 11,684 maintained lines (11,634 plus the repaired check
`checks/O03SimEq.lean`), pushed as df6acb7 and b42b9e0 on experiments-nov-2026.

| # | Question (brainstorm FINAL_SUMMARY) | Decision | Why |
|---|---|---|---|
| 3 | May TargetsRev2 change? | No, keep it frozen. | It defines the public statements; the fingerprint audit depends on it. |
| 5 | F07 and the affine corollary: keep or delete? | Keep. | It holds the controls showing what the relation accepts (non-Boolean witnesses, public binding). |
| 8 | Where do controls and statement tests live? | Leave them where they are. | The capstone does not depend on them (liveness), so they add nothing to the trusted proof; moving them saves no lines. |
| 9 | ObservableHistory: wire in or delete? | Keep as is. | It documents the simulator's observable view; deleting it would remove a spec-faithfulness check. |
| 1, 2, 4, 6, 7, 10 | z-lean upstreaming and library boundaries | Deferred. | They change the shared z-lean library and need its owner. |
| - | Broken `checks/O03SimEq.lean` | Repaired, not deleted. | It is a test; helpers restated inside the check (+50 lines) so the library stays smaller. |
| - | F01 structural port (one Zook segment onto the shared stage layer) | Next big task, not started. | Largest remaining duplication; needs a multi-hour session with its own audit. |
