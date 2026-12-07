#!/bin/bash
# build.sh H01|H02 : compile the FROZEN spec HeldOut/<ID>Spec as a module (sha-checked), then the
# solver's proof file <ID>Proof.lean against it, inside the Zook workspace environment
# (Mathlib + z-lean via the ../z-lean path dependency). Usage from anywhere.
set -e
ID=$1; H=/Users/zitek/Documents/GitHub/bizook/planning/reusable-lean/heldout
EXP=$(python3 -c "import json;c=json.load(open('$H/../client-contracts.json'));print([x['spec_sha256'] for x in c['clients'] if x['id']=='$ID'][0])")
GOT=$(shasum -a 256 $H/${ID}Spec.lean | cut -d' ' -f1)
[ "$EXP" = "$GOT" ] || { echo "SPEC CHANGED: $GOT != frozen $EXP"; exit 2; }
O=/tmp/heldout-build/$ID; mkdir -p $O/HeldOut; cp $H/${ID}Spec.lean $O/HeldOut/${ID}Spec.lean
cd /Users/zitek/Documents/GitHub/bizook
LP=$(lake env printenv LEAN_PATH)
LEAN_PATH=$LP:$O lake env lean --root=$O -o $O/HeldOut/${ID}Spec.olean -i $O/HeldOut/${ID}Spec.ilean $O/HeldOut/${ID}Spec.lean
PF=${2:-$H/${ID}Proof.lean}
LEAN_PATH=$LP:$O lake env lean $PF
echo "OK $ID (spec sha $GOT)"
