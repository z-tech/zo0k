"""Check that the namespace bodies of the upstream-prep z-lean files are unchanged.

Usage: python3 -I verify_verbatim.py <z-lean clone root> <bizook root>

For each generic file this compares the text strictly between `namespace X` and the final
`end X` of
  (a) the evidence copy evidence/<task>/ZLeanStaged_*.lean.copy (the reviewed staged text),
  (b) the file at its new module path in the z-lean branch, and
  (c) the Bizook Work module's renamed copy (I01, M00, M06 only; I00 has no Bizook copy).
(a) == (b) shows the move changed only the module docstring header; (c) is the duplicate
that Bizook deletes after re-pinning. M00's Work copy hoists `open scoped BigOperators` out of
`namespace Generic`; that single line is normalised away before comparing (c).
"""
import hashlib
import pathlib
import sys

Z = pathlib.Path(sys.argv[1])
B = pathlib.Path(sys.argv[2])
E = B / "evidence"

FILES = [
    # task, evidence copy, new z-lean path, namespace, Work file, Work open, Work close
    ("I00", "I00/ZLeanStaged_I00UniformCarriers.lean.copy",
     "InteractiveProtocol/Bridges/SeedProb.lean", None, None, None, None),
    ("I01", "I01/ZLeanStaged_I01FiberConditioning.lean.copy",
     "Upstream/Probability/FiberConditioning.lean", "FiberConditioning", "I01.lean",
     "namespace Bizook.Capstone.I01.FiberConditioning",
     "end Bizook.Capstone.I01.FiberConditioning"),
    ("M00", "M00/ZLeanStaged_M00UniformMask.lean.copy",
     "LinearCodes/Probability/UniformMask.lean", "LinearCodes.Uniform", "M00.lean",
     "namespace Generic", "end Generic"),
    ("M06", "M06/ZLeanStaged_M06SequentialSimulation.lean.copy",
     "LinearCodes/Probability/SequentialSimulation.lean", "LinearCodes.SeqSim", "M06.lean",
     "namespace Generic", "end Generic"),
]


def sha(s: str) -> str:
    return hashlib.sha256(s.encode()).hexdigest()


def after_docstring(text: str) -> str:
    """Everything after the module docstring `/-! ... -/` (code proper)."""
    i = text.index("/-!")
    j = text.index("-/", i)
    return text[j + 2:]


def imports(text: str) -> list:
    return [l for l in text.splitlines() if l.startswith("import ")]


def body(text: str, open_: str, close_: str) -> str:
    lines = text.split("\n")
    i = lines.index(open_)
    j = max(k for k, l in enumerate(lines) if l == close_)
    return "\n".join(lines[i + 1:j]).strip("\n")


ok = True
for task, ev, new, ns, work, wo, wc in FILES:
    a = (E / ev).read_text()
    b = (Z / new).read_text()
    print(f"{task}: evidence copy sha256 {sha(a)}")
    print(f"{task}: {new} sha256 {sha(b)}")
    same_imports = imports(a) == imports(b)
    same_code = after_docstring(a) == after_docstring(b)
    print(f"   imports identical: {same_imports}; all code after module docstring identical: {same_code}")
    ok &= same_imports and same_code
    if work:
        w = (B / "Bizook/Capstone/Work" / work).read_text()
        bb = body(b, "namespace " + ns, "end " + ns)
        wb = body(w, wo, wc)
        norm = lambda s: s.replace("open scoped BigOperators\n\n", "", 1) if task == "M00" else s
        eq = norm(bb).strip("\n") == wb.strip("\n")
        print(f"   namespace body ({bb.count(chr(10)) + 1} lines) == Bizook Work/{work} generic section: {eq}")
        ok &= eq
print("ALL OK" if ok else "MISMATCH")
