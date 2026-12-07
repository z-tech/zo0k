#!/bin/bash
# T0 host check. Runs on the host; timed parts strictly sequential.
L=~/zx5/logs
{
echo "== uname"; uname -r; echo "== uptime -s"; uptime -s
echo "== previous boot kernel"; sudo journalctl -b -1 -k 2>&1 | head -1
echo "== boots"; sudo journalctl --list-boots 2>&1 | tail -4
echo "== cmdline"; cat /proc/cmdline
echo "== thp"; cat /sys/kernel/mm/transparent_hugepage/enabled; cat /sys/kernel/mm/transparent_hugepage/defrag
echo "== lscpu"; lscpu | grep -i "model name\|^CPU(s)\|MHz\|NUMA\|Hypervisor"
echo "== instance"; TOKEN=$(curl -s -X PUT http://169.254.169.254/latest/api/token -H "X-aws-ec2-metadata-token-ttl-seconds: 60"); for k in instance-type placement/availability-zone; do echo "$k $(curl -s -H "X-aws-ec2-metadata-token: $TOKEN" http://169.254.169.254/latest/meta-data/$k)"; done
echo "== governor / cstates"; cat /sys/devices/system/cpu/cpu0/cpufreq/scaling_governor 2>&1; cat /sys/module/intel_idle/parameters/max_cstate 2>&1
echo "== mem"; free -g; cat /proc/meminfo | grep -i "hugepages_total\|anonhuge"
} > $L/t0-diag.log 2>&1
uptime > $L/t0-membw.log
for i in 1 2 3; do echo "== membw 16 run $i"; ~/membw 16 192; done >> $L/t0-membw.log 2>&1
echo "== membw 8"; ~/membw 8 192 >> $L/t0-membw.log 2>&1
uptime > $L/t0-zx3.log
docker exec bench bash -lc "Q_WARM=5 /work/zx3/src/run.sh time 21" >> $L/t0-zx3.log 2>&1
uptime > $L/t0-zx5.log
( sleep 12; for i in 1 2 3; do echo "== MHz sample $i"; grep "cpu MHz" /proc/cpuinfo | sort | uniq -c | sort -rn | head -6; sleep 2; done; echo "== vmstat"; vmstat 1 10 ) > $L/t0-sample.log 2>&1 &
docker exec bench bash -lc "Q_WARM=5 /work/zx5/src/run.sh time 21" >> $L/t0-zx5.log 2>&1
wait
uptime > $L/t0-flock.log
docker exec bench bash -lc "cd /work/fcm && BLAKE3_WARMUP_RUNS=5 BLAKE3_RUNS=20 FLOCK_REQUIRE_SANDBOX=1 ./benchmark.sh" >> $L/t0-flock.log 2>&1
echo T0-DONE >> $L/t0-flock.log
