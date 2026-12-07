# Round 7 worker rules (2026-12-06). Read this first, then SERVER_RULES.txt (Round 7 section at the end).

Project: Zook (always call it Zook), a zero-knowledge prover built on Flock machinery. Evidence lives in
`/Users/zitek/Documents/GitHub/bizook/evidence/FLOCK_COMPARE/` on the user's Mac; the bench server holds the builds.
The user's goal for this round: Zook, with zero knowledge on, faster than the current x86 leader of the Flock challenge
on the bench server, same session. Today's numbers are in `X86_FULL/ROUND7_STATUS.md` (leader 0.1348 s, Zook 0.168 s).

Hard rules
1. Server access only through the helpers and the lock described in `X86_FULL/SERVER_RULES.txt`. Every build, test,
   timing or Lean build runs under `~/bench-run`. Start anything longer than a few seconds detached and poll its log.
2. USER RULE: at most 3 measured trials per arm (2 warm-ups + 3). Do not run long sample sets.
3. Work only in your own tree on the server (named in your task). Never modify or delete another tree, `~/fcm`,
   `~/fcm-lead`, or anything under `~/zurkon-parent-dec03`. Disk is short (about 3 GB free): one new tree per task.
4. On the Mac: write only inside `X86_FULL/` at the paths your task names. No git commands that change state anywhere
   (no checkout, stash, reset, commit, push). Do not edit `CURRENT_STATE.md`, `ROUND7_STATUS.md`, or other workers' files.
5. Label every number: measured (with sample count), counted, modeled, or estimated. Report failures plainly.
6. Correctness gates for a Zook build: implementation-only change -> fixed-input proof (`run.sh vector <file>`) is
   byte-identical to zx7-small's (`sha256sum`), and `run.sh test`, `false`, `sparse-test` all end in PASS. A protocol
   change -> the three tests PASS plus a tamper test for what changed, and say clearly that it is a protocol change.
   A timing is valid only if it ends with `all proofs verified, all self-checks true: true` (or the harness's verified=true).
7. Nothing private leaves the machine: no project names, paths or code in web requests. Reading public repositories is fine.
8. Your final message is the only thing the coordinator sees: under 250 words, result first, the numbers, what is
   unfinished, and the paths of what you wrote. Write the details in your note file, not in the message.
