#!/usr/bin/env bash
set -eu
cd /work
sed 's/then build=zx10-domain/then build=zx10-pruned/' parity-compare.sh > zx10-pruned/final-compare.sh
bash zx10-pruned/final-compare.sh parity-final-match
