"""H02 delta: census of a lean4export 3.1.0 NDJSON export (declaration kinds, axiom names, and
whether the requested roots are present). Usage: python3 -I export_census.py <export-file>"""
import json, sys, collections

path = sys.argv[1]
names = {0: ""}
kinds = collections.Counter()
decl_names = []
axioms = []
unsafe = []
for line in open(path):
    o = json.loads(line)
    if "in" in o:
        s = o.get("str") or o.get("num")
        if "str" in o:
            pre = names[o["str"]["pre"]]
            names[o["in"]] = (pre + "." if pre else "") + o["str"]["str"]
        else:
            pre = names[o["num"]["pre"]]
            names[o["in"]] = (pre + "." if pre else "") + str(o["num"]["i"])
        continue
    for k in ("axiom", "def", "thm", "opaque", "quot", "inductive"):
        if k in o:
            kinds[k] += 1
            d = o[k]
            if k == "inductive":
                for t in d.get("types", []):
                    decl_names.append(names.get(t.get("name"), "?"))
            elif isinstance(d, dict) and "name" in d:
                n = names.get(d["name"], "?")
                decl_names.append(n)
                if k == "axiom":
                    axioms.append(n)
                if d.get("isUnsafe"):
                    unsafe.append(n)
print("declaration records by kind:", dict(kinds))
print("axioms in export:", sorted(axioms))
print("unsafe declarations in export:", unsafe)
roots = ["Bizook.Capstone.H04All.profileAll", "Bizook.Capstone.H04All.corollary_profileAll",
         "Bizook.Capstone.H04All.capstone_profileAll128", "Bizook.Capstone.H04All.corollary_profileAll_both",
         "Bizook.Capstone.V04All.v04profileAll", "Bizook.Capstone.V04All.h04_premisesAll",
         "Bizook.Capstone.V04All.admissibleN_allRule", "Bizook.Capstone.V04All.rule_eq_allTable",
         "Bizook.Capstone.V04All.gridAll", "Bizook.Capstone.V04All.ledger_bracketsAll"]
s = set(decl_names)
for r in roots:
    print("root present:", r, r in s)
