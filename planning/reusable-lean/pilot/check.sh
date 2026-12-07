#!/usr/bin/env bash
# Run from the repository root after lake build.
set -eu
pilot_dir=$(cd "$(dirname "$0")" && pwd)
pilot_out=$(mktemp -d)
trap 'rm -rf "$pilot_out"' EXIT
export LEAN_PATH="$pilot_out:$(lake env printenv LEAN_PATH)"
modules=(CausalRounds StageProgram StageContract StageZook StageZookRefinement
         RepeatFold ObservedBlocks BoundaryLaw ObservedVerifier StageIOP HonestStageIOP
         ObservedCommitments ZookTerminal ZookSwitch FoldReplay ZookRows)
for module in "${modules[@]}"; do
    lean --root="$pilot_dir" -o "$pilot_out/$module.olean" "$pilot_dir/$module.lean"
done
