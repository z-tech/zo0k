#!/usr/bin/env python3
"""All-UD 32-lane AG profiles with 28-byte Merkle nodes: serializer/ledger MODEL ARITHMETIC only (model.py functions,
AG front terms as proposed_hash_budget.py). Not a proof, not a measurement. Query grinding 19 bits (model POW_BITS).
Level-0 domain = f/64 of 2^21 (f = 34..36), later domains from {2^16..2^18}, {2^12..2^14}, {2^10..2^11}.
Prints every row with max28 < 500,000 B, sorted by total encoded cells."""
import importlib.util, itertools, json, pathlib
HERE = pathlib.Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("phb", HERE.parent / "proposed_hash_budget.py")
phb = importlib.util.module_from_spec(spec); spec.loader.exec_module(phb)
rows = []
for f, d1, d2, d3 in itertools.product((34, 35, 36), (65536, 131072, 262144), (4096, 8192, 16384), (1024, 2048)):
    doms = [f * 32768, d1, d2, d3]
    try:
        r = phb.count(f"L0 {f}/64", doms)
    except Exception as e:
        continue
    r["total_cells"] = r["l0_cells"] + r["later_cells"]
    rows.append(r)
fit = sorted([r for r in rows if r["max28_bytes"] < 500000], key=lambda r: (r["total_cells"], r["max28_bytes"]))
for r in fit:
    print(json.dumps({k: r[k] for k in ("domains", "queries", "modeled_bits_excluding_hash_change", "max32_bytes", "max28_bytes", "l0_cells", "later_cells", "total_cells")}))
print(f"# {len(rows)} profiles evaluated, {len(fit)} fit with 28-byte nodes")
