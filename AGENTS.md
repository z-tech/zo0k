# Project continuity

Before discussing Flock/Zook performance, article claims, benchmark plans, or
challenge eligibility, read `evidence/FLOCK_COMPARE/CURRENT_STATE.md`.

- Distinguish completed measurements from pending replication and causal attribution.
- Do not describe an established local speedup as hypothetical just because AWS
  replication or a later build's clean paired measurement remains pending.
- Before proposing an experiment, check whether it has already been completed.
  Name the exact missing comparison or changed build instead of reopening all work.
- Preserve completed work when adding caveats. State the result first and scope
  uncertainty to the precise claim it affects.
- Update the state file when new measurements or user decisions supersede it;
  retain source links and separate measured facts from estimates and dummy data.
- These instructions do not authorize running benchmarks, launching AWS resources,
  or submitting to the challenge without task authorization.


## Experiment lookup and handoff

For Flock/Zook optimization work, use `evidence/FLOCK_COMPARE/X86_FULL/IDEA_LOG.md` as the shared experiment index. Before planning, assigning, coding, or benchmarking an idea, search by mechanism and aliases. For example:

```sh
rg -in 'dead.word|constant.row|inactive SIMD' evidence/FLOCK_COMPARE/X86_FULL/IDEA_LOG.md
```

- Read the matching row and its cited conclusion. On a miss, search the evidence Markdown and current round ledger before calling the idea new. A missing index entry alone proves nothing.
- Reuse completed results. Reopen only for an explicit replication or a concrete changed assumption that addresses the earlier result. Record that difference and the cheapest decisive test.
- For an active match, check the named owner, job or artifact. Resume the existing attempt after an interruption. A stale status alone is insufficient reason to launch a duplicate.
- Before starting authorized work, record the mechanism, aliases, build/mode, owner or worktree, and decisive test in the index. At handoff or completion, update that same entry with status, evidence link and the condition for further work. Preserve earlier results when adding a changed experiment.
- For short handoffs, pass the matching entry and evidence path. The repository index is the shared record even when Graphiti or prior chat history is unavailable.
