# The benchmark bar. SETTLED by the user on 2026-11-23. Do not reopen.

The Zook paper compares against **the Flock Challenge on snark.fast, by the challenge's own rules**:

1. **Workload:** 2^18 = 262,144 BLAKE3 compressions.
2. **Proof size:** under 500,000 bytes.
3. **Security:** what Flock's verifier accepts at its 100-bit setting.

**The claim:** Zook proves this workload faster than Flock, and Zook's proof is zero knowledge.
Flock's is not.

The user's words:

> To convince people we're worth a read, all we must do is show "we're faster AND we have zero knowledge".

> I don't want this to come up again! Write it down: The challenge's real rules are in the saved
> leaderboard page: 2^18 BLAKE3 compressions, a proof under 500,000 bytes, and Flock's verifier at 100 bits.

## Added by the user on 2026-11-23, after the first end-to-end run (1.82 s, 466 to 472 KB, verifier 18 ms)

> 1) You MUST get the proof size at least as small while the proving time remains the same or gets faster
> 2) Also reduce verifier time thanks

So, on top of the challenge's rules:

- **Proof size: every proof at most Flock's 436,559 bytes.** The challenge's 500,000-byte limit still
  holds but is no longer the target. (This replaces the reading recorded below that Flock's size is only
  a reference point.)
- **Proving time: no slower than the first end-to-end run (1.82 s), preferably faster.** Size must not be
  bought with prover time.
- **Verifier time: lower than the first run's 18 ms.** Flock's verifier takes 2 to 3 ms on this machine.

## What this settles

| Question | Answer |
|---|---|
| Which Flock? | The one the challenge ranks: `prove_fast` with the ranked parameter file `m32_fast.toml` (`target_security_bits = 100`). Its proof is 436,559 bytes on our runs; the challenge README says 436 to 438 kB. |
| What proof size do we need? | At most Flock's 436,559 bytes (user, 2026-11-23, section above). The challenge's own limit is 500,000 bytes. |
| What about Flock "Secure" (120-bit, 650,247 bytes) and "Slim"? | Not part of the challenge. They are never the bar and never a comparison row. |
| Zero knowledge on or off for Zook? | On, in the headline number. |
| Which track? | Apple Silicon (user, 2026-11-23). No x86 run is needed. |
| How much faster? | Target: at least 20% (user, 2026-11-22). Estimates never count as meeting it. |

Questions that must not be asked again: "which Flock is the size bar?", "Secure or Fast?", "which
profile?", "what proof size do we need?". They are answered above.

## How we measure against it

- Flock: the Apple Silicon challenge tree, `Layr-Labs/flock-challenge` at `13f9c4b2`, ranked profile.
- Both provers on the same machine in the same session. Our runs so far: the user's M1 Pro (16 GB), one
  thread, GPU off. The challenge's official runner is an M3 Max with 10 performance cores; its
  leaderboard numbers are context, not our measurement.
- Zook is a different protocol with its own verifier, so rule 3 means: the same 100-bit target,
  counted no more generously than Flock's own parameter check.

## How Flock's check counts 100 bits

From `crates/flock-core/src/pcs/ligerito.rs` (`validate`), read 2026-11-23:

- every term must reach 100 bits separately:
  - query term plus query-phase proof-of-work bits (`grinding_bits`);
  - proximity term on the fold challenges plus fold proof-of-work bits (`fold_grinding_bits`);
  - out-of-domain term, with no proof-of-work credit;
- the ranked profile itself: rate 1/2, Johnson list decoding, 218 queries at the first level, no
  query-phase proof-of-work, fold proof-of-work of 19 / 14 / 11 / 8 / 6 / 4 bits ground before each fold
  challenge (6 at the first level, 3 at each later level, about 3.2 million hashes in total).

Zook's ledger requires the **sum** of all terms to be at most 2^-100, which is stricter than Flock's
per-term rule.

## Sources (copies kept in `challenge_page/` so they survive a reboot, except the leaderboard pages)

- `flock-challenge_README_at_13f9c4b2.md`: the challenge repository's README. Its "Ranked contract" table
  gives: work per timed proof `2^18 = 262,144` BLAKE3 compressions; score
  `262,144 / median(measured_trial_seconds)`; "every timed proof must pass the prebuilt verifier";
  "Proof file limit: 500,000 bytes, enforced by the prebuilt verifier"; official runner Apple M3 Max,
  36 GB, 10 performance cores. It also says: "Proof size is a reported secondary metric, not part of
  the ranking formula. At the ranked size, sampled valid proofs were approximately 436–438 kB."
- `m32_fast_at_13f9c4b2.toml`: the ranked parameter file (`target_security_bits = 100`).
- The leaderboard pages ([yukon.org/flock](https://www.yukon.org/flock?benchmark=apple-silicon), viewed
  2026-11-23, and snark.fast, viewed 2026-11-21; the saved copies were removed when this repository was
  made public). Visible text: "Official throughput is 262,144 / median of 100 measured trial times
  across 100 fresh worker runs, with every proof checked by the pinned trusted verifier." The 500,000-byte
  limit appears there in the submission notes ("Proof ≤ 500,000 bytes", "stay under 500,000 bytes").

Recorded by session zook-3b. Relayed to Coordinator 1 the same day.
