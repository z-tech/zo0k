#!/bin/sh
# Generates qe2e_fe.rs from ../frontend/qfe_front.rs (unchanged original) by three mechanical edits, so that it can be include!d:
#   1. the inner attribute line is dropped (not allowed in an included file);
#   2. the module path of q4_triple.rs becomes absolute (the unchanged original in ../prover/);
#   3. `fn main` is renamed `fn fe_main` (the e2e program has its own main).
D=$(cd "$(dirname "$0")/.." && pwd)
sed -e '/^#!\[allow(clippy::all)\]$/d' \
    -e "s|^#\[path = \"q4_triple.rs\"\]$|#[path = \"$D/prover/q4_triple.rs\"]|" \
    -e 's|^fn main() {$|fn fe_main() {|' "$D/frontend/qfe_front.rs" > "$D/e2e/qe2e_fe.rs"
