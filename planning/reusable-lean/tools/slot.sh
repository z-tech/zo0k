#!/bin/bash
# slot.sh SLOT TASK : check out fresh task branches rl/<TASK> in a persistent worker slot,
# based on the current integration heads (Zook main checkout HEAD, z-lean main checkout HEAD).
# Creates the slot (CoW clone of build caches) if it does not exist yet.
set -e
S=$1; T=$2; G=/Users/zitek/Documents/GitHub; W=$G/wt/$S
ZH=$(git -C $G/bizook rev-parse HEAD); LH=$(git -C $G/z-lean rev-parse HEAD)
if [ ! -d $W/bizook ]; then
  mkdir -p $W
  git -C $G/bizook worktree add -q -b rl/$T $W/bizook $ZH
  git -C $G/z-lean worktree add -q -b rl/$T $W/z-lean $LH
  cp -cR $G/bizook/.lake $W/bizook/.lake; cp -cR $G/z-lean/.lake $W/z-lean/.lake
else
  for r in bizook z-lean; do
    if [ -n "$(git -C $W/$r status --porcelain --untracked-files=no)" ]; then echo "slot $S/$r dirty"; exit 1; fi
  done
  git -C $W/bizook checkout -q -B rl/$T $ZH
  git -C $W/z-lean checkout -q -B rl/$T $LH
fi
echo "slot $S task $T zook=$ZH zlean=$LH"
