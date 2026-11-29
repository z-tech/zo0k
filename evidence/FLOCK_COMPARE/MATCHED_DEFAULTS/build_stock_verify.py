#!/usr/bin/env python3
"""Prepare/build a separate diagnostic verifier; never alter the stock tree.

Usage: python3 build_stock_verify.py STOCK_TREE TEMP_PROJECT TARGET_DIR [--prepare-only]
Run postverification only after the proving worker exits.
"""
from pathlib import Path
import json
import os
import shutil
import subprocess
import sys

stock, project, target = (Path(x).resolve() for x in sys.argv[1:4])
here = Path(__file__).resolve().parent
project.mkdir(parents=True, exist_ok=True)
(project / "src").mkdir(exist_ok=True)
shutil.copyfile(here / "stock_verify.rs", project / "src/main.rs")
(project / "Cargo.toml").write_text(f'''[package]
name = "flock-stock-postverify"
version = "0.1.0"
edition = "2024"
publish = false

[workspace]

[dependencies]
bincode = "1.3"
flock-benchmark-common = {{ path = {json.dumps(str(stock / "benchmark-tools/common"))} }}
flock-prover = {{ path = {json.dumps(str(stock / "crates/flock-prover"))} }}

[profile.challenge]
inherits = "release"
debug = "line-tables-only"
lto = "thin"
codegen-units = 1
''')
# Preserve the reviewed dependency versions when cargo resolves this small,
# separate root package. Cargo can add its root package without changing stock.
shutil.copyfile(stock / "Cargo.lock", project / "Cargo.lock")
env = os.environ.copy()
env["CARGO_TARGET_DIR"] = str(target)
env["RUSTFLAGS"] = "-C target-cpu=native"
cmd = ["cargo", "+1.97.0", "build", "--profile", "challenge", "--offline"]
print(f"project={project}\ntarget={target}\ncommand={' '.join(cmd)}", flush=True)
if "--prepare-only" not in sys.argv[4:]:
    subprocess.run(cmd, cwd=project, env=env, check=True)
