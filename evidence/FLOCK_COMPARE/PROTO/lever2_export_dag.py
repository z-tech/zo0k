"""lever2: export the tight BLAKE3 XOR DAG (step1_circuit.py Builder(materialize_bd=False, fold_constants=True), block_len 64, flags 11)
to a binary file for the Rust lincheck prototype.  Packed Bizook / tight layout UNPROVED.  Run: python3 -B lever2_export_dag.py OUT.bin
Format (little endian u32): n_nodes, n_rows, then n_nodes x (child1, child2), then n_rows x (col, A_node, B_node); node ids: leaf = column id
(< 16384), internal = 16384 + index; 0xFFFFFFFF = zero wire; the constant leaf has column id 512."""
import importlib.util, os, struct, sys
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("s1c", os.path.join(HERE, "..", "step1_circuit.py")); S = importlib.util.module_from_spec(spec); spec.loader.exec_module(S)
T = S.Builder(materialize_bd=False, fold_constants=True); T.compress(64, 11)
cols = sorted(T.rows)
M = 0xFFFFFFFF
out = [struct.pack("<II", len(T.nodes), len(cols))]
for c1, c2 in T.nodes: out.append(struct.pack("<II", c1, c2))
for c in cols:
    A, B = T.rows[c]
    out.append(struct.pack("<III", c, M if A[1] is None else A[1], M if B[1] is None else B[1]))
open(sys.argv[1], "wb").write(b"".join(out))
print("nodes (XOR gates)", len(T.nodes), "rows", len(cols), "CONST leaf", S.CONST)
