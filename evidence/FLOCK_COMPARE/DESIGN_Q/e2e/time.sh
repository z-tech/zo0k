#!/bin/sh
# Timing session: Bizook Design Q end to end, then Flock's ranked profile, then Bizook again; same shell, single thread.
# Usage: ./time.sh <tag> [runs=9]      outputs: raw/time_<tag>_{q1,flock,q2}.txt
D=$(cd "$(dirname "$0")/.." && pwd)
SC=${SC:-/private/tmp/claude-502/-Users-zitek-Documents-GitHub-bizook/a05e1007-173e-47e2-ac33-eac9a9001843/scratchpad}
TAG=$1; RUNS=${2:-9}; B=$SC/fa-target/release/examples; R=$D/e2e/raw
. $SC/env1t.sh
hdr() { date; uptime; sysctl -n vm.swapusage; }
( hdr; FLOCK_WIDE_M=30 Q_SKIP_L0_COMMIT=1 $B/qe2e_main time $RUNS 2>&1; uptime ) > $R/time_${TAG}_q1.txt
# Flock: ranked profile (m = 32, prove_fast, m32_fast), its own commitment ON (neither FLOCK_WIDE_M nor Q_SKIP_L0_COMMIT set)
( hdr; env -u FLOCK_WIDE_M -u Q_SKIP_L0_COMMIT $B/flock_cmp 18 fast $RUNS blake3 blake3 2>/dev/null; uptime ) > $R/time_${TAG}_flock.txt
( hdr; FLOCK_WIDE_M=30 Q_SKIP_L0_COMMIT=1 $B/qe2e_main time $RUNS 2>&1; uptime ) > $R/time_${TAG}_q2.txt
