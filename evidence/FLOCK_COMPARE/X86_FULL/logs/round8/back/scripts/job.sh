#!/bin/bash
# job.sh <name> : uploads zb/<name>.sh, runs it detached in the container under the lock, polls for completion, prints output
S=/private/tmp/claude-502/s/145348163798/scratchpad; n=$1
$S/bcp $S/zb/$n.sh zx11-back-$n.sh || exit 1
$S/bx "rm -f ~/zx11-back-$n.done; nohup setsid bash -c '~/bench-run docker exec bench bash -lc \"bash /work/zx11-back-$n.sh\" > ~/zx11-back-$n.out 2>&1; touch ~/zx11-back-$n.done' > /dev/null 2>&1 < /dev/null & sleep 0.2"
for i in $(seq 1 110); do sleep 5; if $S/bx "test -e ~/zx11-back-$n.done" 2>/dev/null; then break; fi; done
$S/bx "tail -${2:-25} ~/zx11-back-$n.out"
