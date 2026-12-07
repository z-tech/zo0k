# T0. What changed on the host (2026-11-30, about 11:20 to 11:30 UTC)

**Cause not found.** The slow state persists: both Zook builds and Flock are still about 17 to 23% slower
than on November 29. Memory bandwidth, kernel, boot options, huge-page setting, instance type and zone are
unchanged, and there is no steal. The one thing that differs in kind is unmeasured on November 29: the
core clock under load. Today it is 2.7 to 3.25 GHz (2.59 GHz average from `perf stat`). The slowdown is
largest in the compute-heavy witness stage (+29%) and smallest in the memory-bound commitment (+12%).
That fits a slower core clock on a different physical host after the stop/start. It is an inference,
not a measurement, because no November 29 clock reading exists.

## Stage medians (ms; 5 warm-ups, 21 measured proofs, 16 threads; all proofs verified in today's runs)

| Session | Build | Witness | Commitment | Zero-check | Opening | Total |
|---|---|---|---|---|---|---|
| November 29 | zx3 | 49.7 | 28.6 | 37.5 | 27.2 | 157.7 |
| November 30 morning (Astra) | zx3 | 63.6 | 31.7 | 45.5 | 30.7 | 187.2 |
| Now | zx3 | 63.9 | 31.8 | 45.7 | 29.7 | 186.6 |
| Now | zx5 (= zx4) | 64.2 | 32.0 | 45.4 | 30.0 | 184.7 |
| Now, 101 proofs, sampled | zx5 | | | | | 184.3 |

Flock now: official harness, 5 warm-ups + 20 trials, all 20 verified by the pinned verifier, median
**0.143072 s**, largest proof 439,023 B (November 29: 0.1166 s; this morning: 0.1421 s).
Zook zx5 against Flock today: 1.29 times slower. The 1.5x target for today's session: 0.0954 s.
Zook verifier time today 4.3 ms (median, factored kernel); its proofs measured by `run.sh` all verified.

## Diagnostics

- Kernel `6.18.62-127.181.amzn2023.x86_64`, the same as the previous boot (journal of boot -1, which ran
  2026-11-29 16:42 to 22:43 UTC). Current boot 2026-11-30 08:50:41 UTC.
- `/proc/cmdline` has no tuning options; THP `enabled` = madvise, `defrag` = madvise.
- c7i.4xlarge, eu-central-1c, Intel Xeon Platinum 8488C, 16 vCPUs, 1 NUMA node, KVM. `max_cstate` 9;
  no cpufreq governor exposed.
- Memory bandwidth (`/work/membw` inside the container; the host copy needs a newer glibc and failed):
  16 threads 96.2 / 96.8 / 96.4 GB/s read, 70.8 / 70.8 / 70.7 regular write, 157.5 / 157.0 / 157.0
  non-temporal write; 8 threads 86.9 / 68.4 / 155.4. November 29: about 90 / 70 / 155. Not slower.
- During a 101-proof zx5 run: `vmstat` steal 0 in all 10 samples, user 86 to 91%; `cpu MHz` per core
  3.10 to 3.11, 3.23 to 3.25, 2.72 to 2.73 GHz in three samples a second apart; `perf stat -a` over 3 s:
  2.586 GHz average, 1.30 instructions per cycle, 16.05 CPUs busy.

## Commands

`~/zx5/t0.sh` and `~/zx5/t0b.sh` on the server (copies of the logs in `logs/t0-*.log`): the diagnostics
above; `Q_WARM=5 /work/zx3/src/run.sh time 21`; `Q_WARM=5 /work/zx5/src/run.sh time 21`; the Flock
reference; `docker exec bench /work/membw 16 192` three times and `8 192` once;
`Q_WARM=3 /work/zx5/src/run.sh time 101` with `cpu MHz`, `vmstat 1 10` and `perf stat -a` sampled during it.

## Not done

No fix attempted. The first `cpu MHz` / `vmstat` sample missed the 21-proof run (it finished before the
sampler started); repeated during the 101-proof run. A clock comparison with November 29 is impossible.
A new instance or a stop/start would test the different-host hypothesis; that is not allowed here.
