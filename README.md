# zo0k

> **Research prototype.** this repo is experimental and has not undergone a security review.

I asked agents to formalize zo0k against an [IOP Contract](https://github.com/z-tech/z-lean/blob/main/IOPKnowledge/Contract.lean#L7) I created from the textbook by Chiesa and Yogev (2024).

The first pass produced over 40k lines of Lean. Removing code from early experiments brought that down to about 22k lines.

I've since been able to half this again to ~11k lines by prompting to housekeep and design reusable abstractions. I've upstreamed to [z-lean](https://github.com/z-tech/z-lean) (contract, round handling, codes, vector commitments, sumcheck).

### What is proved

 The theorems concern Zook as an *interactive oracle proof* (IOP), before any cryptographic compilation.

- **Any field**. For R1CS over any finite field, and any linear code satisfying the stated properties (unique decoding, correlated agreement, padding and injectivity), we have completeness, knowledge soundness with an explicit error bound, honest-verifier zero knowledge and a query bound. Knowledge soundness is established round by round, with a named extractor.

- **Example configuration**. The model of the BLAKE3 backend uses a binary Reed–Solomon code over GF(2^128). Lean establishes that this code has the required properties and that the parameters meet the error budget at all nine sizes (2^16, 2^17, …, 2^24).

- **Commitment layer, partly.** We've also established that the Merkle-based verifier accepts honest proofs, and that producing two conflicting accepted openings under the same root constitutes a break of the commitment.

### What is not proved

- **Hashing.** We haven't formalized the transformation from the IOP to the non-interactive proof system that we actually run (Merkle commitments plus Fiat–Shamir). For now, we rely on the standard compilation theorem (Ben-Sasson, Chiesa and Spooner, in its round-by-round form) and on modelling BLAKE3 or SHA-256 as a random oracle. Zero knowledge of the compiled proof (salted, hiding commitments) is likewise not proved.

- **The Rust code.** We haven't established that the Rust implementations actually implement the modelled protocol (though I suspect this is largely a question of burning a lot of tokens). There are also known discrepancies between the BLAKE3 backend and the model: the mask form and layout, the public inputs are not bound into the transcript, and the first-level evaluation domain differs.

- **Security levels.** The bit counts in the tables below come from each implementation's own accounting ("modeled" or "library accounting"). We have a formal proof of the error formula, but not a complete formal accounting of security at the deployed parameters.

- **Prime fields, concretely.** Although the theorem is generic over the field, it requires a code satisfying certain properties. So far, we've established these properties only for the binary Reed–Solomon code, which means there is no finished theorem for the P-256 field used by the ECDSA backend. The next step is a Reed–Solomon code over a general evaluation set (`spec/ZOOK_SPEC.md` §11, step 4).

## Concrete Stuff

I was also curious how competitive the concrete implementations could be. I've included some preliminary comparisons below without much analysis.

This is Rust code highly specialized to each context, and I haven't formally established its equivalence to the Lean model.

I could simply do this with tokens, but I'd like to find a system for how approach this problem.

### Flock challenge (2^18 Blake compressions)

AWS c7i.4xlarge, 16 threads, one session (2026-12-07). Prover: 20 measured trials per prover (two passes of 2 warm-ups + 10, run in opposite orders) through the challenge harness, every proof verified.

| Prover | Prover time (median) | Verifier time (median) | Proof size | Security level |
|---|---|---|---|---|
| Flock ([`e019293e`](https://github.com/Layr-Labs/flock-challenge-multi/commit/e019293e7526d87ae2acd2d54dc48a35d3a604ce), [x86 leaderboard](https://www.yukon.org/flock?benchmark=x86)) | 110.11 ms | 1.86 ms | 435,855–439,407 B | 100 bits (Flock's profile) |
| Zook | 131.73 ms | 4.1 ms | 467,224–472,812 B | 100.8 bits (modeled) |
| Zook (no zk) | 123.55 ms | 3.7 ms | 475,520–480,372 B | 101.6 bits (modeled) |

The source of the Zook row is in [`rust/zook-x86`](rust/zook-x86).


### ECDSA P-256 signature verification (alas, for reference)

iPhone 17, one thread, same session (2026-12-07), 21 proofs per run, every proof verified.

| Prover | Prover time | Verifier time | Proof size | Security level |
|---|---|---|---|---|
| Longfellow (stock) | 19.2–20.9 ms | 13.2–14.6 ms | 143,628–143,692 B | at least 115 bits (documented floor) |
| Longfellow (with our circuit and encoder optimizations) | 12.34–13.08 ms | 8.2–8.8 ms | 138,220–138,316 B | at least 115 bits (documented floor) |
| Zook (P-256 field) | 11.20–11.84 ms | 7.5–7.8 ms | 130,896–131,024 B | 128 bits (library accounting, composition unproved) |