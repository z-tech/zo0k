# Status of the X86_TASKS work order

One line per finished task: task, date, verdict, key number, note.

B1 done 2026-11-30 nothing to build: no swept profile encodes less and stays under 500,000 B at 19 or 20 grinding bits (model arithmetic, 990 combinations) — B1-sweep.md
T1 done 2026-11-30 passes the first screen: GFNI kernel 25.6-26.6 ms vs control 38.6-39.0 ms, saving 12.4-13.0 ms (stage screen only) — T1-ag-skip.md
T0 done 2026-11-30 cause not found; memory bandwidth unchanged, no steal, clock 2.7-3.25 GHz under load (no Nov 29 reading); Zook zx5 0.1847 s, Flock 0.1431 s — T0-host.md
T2 done 2026-11-30 counts recorded: Zook opening 29.8 ms vs Flock 15.1 ms (instrumented worker); Zook level-1 oracle 4.19 M cells vs Flock's largest 2.10 M — T2-opening.md
T3 done 2026-11-30 arithmetic only: at rate 2/3, sqrt(rate)+0.02 needs 327 queries (UD 320), over the cap; eta 0 gives 288 queries, 469,056 B max — T3-queries.md
T4 done 2026-11-30 rejected by count: keeping costs 32 B of traffic per word vs an 8 B reread (subagent count, citations spot-checked) — T4-reread.md
T5 done 2026-11-30 parked: KS5 at most 6.6 ms, carry-aligned at most 5.7-8.0 ms before added work — T5-small.md
Stage B checked 2026-11-30 no qualifying change: the only fitting profile with level 0 unchanged and a smaller level 1 needs 22-bit grinding (+~13 ms expected at 0.48 ms/round mean) to save ~3 ms of level-1 encoding. B2 not run (T1 passed, so its condition is not met)
