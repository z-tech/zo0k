#!/bin/bash
# Usage: ~/hostdiag.sh <label>   (run under ~/bench-run). Same unchanged binaries before and after a stop/start.
L=~/hostdiag/$1; mkdir -p $L
{
date -u; uptime; uname -r
TOKEN=$(curl -s -X PUT http://169.254.169.254/latest/api/token -H "X-aws-ec2-metadata-token-ttl-seconds: 60")
for k in instance-id instance-type placement/availability-zone placement/availability-zone-id public-ipv4 public-hostname; do echo "$k $(curl -s -H "X-aws-ec2-metadata-token: $TOKEN" http://169.254.169.254/latest/meta-data/$k)"; done
lscpu; echo; cat /proc/cpuinfo | grep -m1 microcode
echo "== cpu MHz idle"; grep "cpu MHz" /proc/cpuinfo | sort | uniq -c | sort -rn | head -4
echo "== cgroup (container)"; docker inspect bench --format 'NanoCpus={{.HostConfig.NanoCpus}} CpuQuota={{.HostConfig.CpuQuota}} CpuPeriod={{.HostConfig.CpuPeriod}} CpusetCpus={{.HostConfig.CpusetCpus}} CpuShares={{.HostConfig.CpuShares}}'
docker exec bench bash -lc "cat /sys/fs/cgroup/cpu.max 2>/dev/null; cat /sys/fs/cgroup/cpu.stat 2>/dev/null; nproc; taskset -p \$\$"
echo "== thp"; cat /sys/kernel/mm/transparent_hugepage/enabled
sha256sum /home/ec2-user/zx4/final-bin /home/ec2-user/zx4/tree/target/challenge/examples/qe2e_p4 /home/ec2-user/fcm/target/challenge-candidate/challenge/flock-benchmark-worker 2>&1
} > $L/diag.txt 2>&1
for i in 1 2 3; do docker exec bench /work/membw 16 192; done > $L/membw.txt 2>&1
docker exec bench /work/membw 8 192 >> $L/membw.txt 2>&1
docker exec bench bash -lc "cat /sys/fs/cgroup/cpu.stat" > $L/cpustat-before.txt 2>&1
( sleep 6; sudo perf stat -a -e cycles,instructions,cpu-clock,cpu-migrations,context-switches -- sleep 4 ) > $L/perf-zook.txt 2>&1 &
docker exec bench bash -lc "Q_WARM=5 /work/zx4/src/run.sh time 21" > $L/zx4-1.log 2>&1
wait
( sleep 40; sudo perf stat -a -e cycles,instructions,cpu-clock,cpu-migrations -- sleep 4 ) > $L/perf-flock.txt 2>&1 &
docker exec bench bash -lc "cd /work/fcm && BLAKE3_WARMUP_RUNS=5 BLAKE3_RUNS=20 FLOCK_REQUIRE_SANDBOX=1 ./benchmark.sh" > $L/flock.log 2>&1
wait
docker exec bench bash -lc "Q_WARM=5 /work/zx4/src/run.sh time 21" > $L/zx4-2.log 2>&1
docker exec bench bash -lc "cat /sys/fs/cgroup/cpu.stat" > $L/cpustat-after.txt 2>&1
echo DONE > $L/done
