# T5. Two quick counts (2026-11-30)

**Parked: below 10 ms before added work.** Both upper bounds use today's projection time, `W2 - W3` from
T1: 32.1 ms (first measurement) and 31.6 ms (repeat).

| Idea | Earlier figure | Upper bound today |
|---|---|---|
| 5-variable skip (KS5) | projection 20.7% cheaper in the synthetic stage screen (X86_REDESIGN) | 6.5 to 6.6 ms |
| Carry-aligned circuit | 18 to 25% fewer projection table images (operation count, circuit-assessment.txt section 2) | 5.7 to 8.0 ms |

These bounds omit the added work each idea brings: KS5 doubles the post-skip row count; the carry-aligned
circuit adds XORs, state spills and bit-31 corrections. Both target the step that the AG skip would
replace (T1 passed its screen), so their savings would not add to it.

B2, the carry-aligned screen, is not run: its condition (T1 did not pass) is not met.
