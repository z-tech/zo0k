#!/bin/sh
# Rebuild the Apple Silicon comparison from a pristine checkout at 13f9c4b2.
# Usage: sh build_local.sh /path/to/pristine/temporary/flock-checkout
set -eu
TREE=$1
HERE=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
DESIGN=$HERE/../DESIGN_Q
python3 - "$DESIGN" "$TREE" <<'PY'
import sys, subprocess, re
from pathlib import Path
src, tree=map(Path,sys.argv[1:])
lines=[]
for line in (src/'apple_tree_scratch.patch').read_text().splitlines(True):
    if line.startswith(('diff ', 'Only in ')): continue
    if line.startswith(('--- ', '+++ ')): line=line[:4]+'a/crates/'+line.split('/crates/',1)[1]
    lines.append(line)
subprocess.run(['patch','--batch','-d',str(tree),'-p1'],input=''.join(lines),text=True,check=True)
p=(src/'lockstep/lockstep.patch').read_text().split('diff -ru a/crates/flock-prover/')[0]
subprocess.run(['patch','--batch','-d',str(tree),'-p1'],input=p,text=True,check=True)
asm=tree/'crates/flock-core/src/merkle/zook_blake3_leafn_macos.S'
subprocess.run(['xcrun','clang','-S','-O3','-mcpu=apple-m1','-fno-stack-protector',str(src/'bizook_blake3_leafn_codegen.c'),'-o',str(asm)],check=True)
s='\n'.join(l for l in asm.read_text().splitlines() if '.build_version' not in l)+'\n'
asm.write_text(re.sub(r'\b(L[A-Za-z0-9_]+|lCPI[A-Za-z0-9_]+)',r'Lqleaf_\1',s))
PY
cp "$DESIGN/e2e/qe2e_main.rs" "$TREE/crates/flock-prover/examples/"
cp "$HERE/local_bench.rs" "$TREE/crates/flock-prover/examples/"
cd "$TREE"
CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$TREE/target}" cargo build --manifest-path "$TREE/Cargo.toml" --release --offline -p flock-prover --example qe2e_main --example local_bench
