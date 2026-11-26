"""Validate the task DAG; optionally render the human-readable task cards.

This validates planning metadata, not Lean proofs or mathematical claims.
Run from any directory. tasks.json is the source of truth.
"""
import argparse
import json
from functools import cache
from pathlib import Path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--render", action="store_true")
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    pack = json.loads((root / "tasks.json").read_text())
    tasks = pack["tasks"]
    roots = pack["delivery_roots"]
    assert roots.get("main") == "H03", "Main closure root must be H03"
    by_id = {t["id"]: t for t in tasks}
    assert len(by_id) == len(tasks), "Duplicate task IDs"
    required = {"id", "title", "owner", "kind", "status", "deps", "goal", "hints", "accept", "sources"}
    statuses = {"open", "working", "proved", "integrated", "needs-resolution"}
    source_names = {"README", "MATHLIB", "CONTRACT", "ZLEAN", "ARK-R1CS", "ARK-SUMCHECK",
                    "ARK-COMPOSE", "ARK-CODES", "LOCAL-PROB", "LOCAL-MASK", "LOCAL-CODES",
                    "LOCAL-LIFT", "ZOOK-PAPER", "ZK-ALTERNATIVE", "FLOCK"}
    for task in tasks:
        assert required <= task.keys(), f"Missing fields: {task['id']}"
        assert task["status"] in statuses, task["id"]
        assert task.get("track") in roots, f"Unknown delivery track: {task['id']}"
        assert all(d in by_id for d in task["deps"]), f"Unknown dependency: {task['id']}"
        assert len(set(task["deps"])) == len(task["deps"]), task["id"]
        assert all(s in source_names for s in task["sources"]), task["id"]
    ordered, visiting, visited = [], set(), set()

    def visit(task_id):
        assert task_id not in visiting, f"Dependency cycle at {task_id}"
        if task_id in visited:
            return
        visiting.add(task_id)
        for dep in by_id[task_id]["deps"]:
            visit(dep)
        visiting.remove(task_id)
        visited.add(task_id)
        ordered.append(task_id)

    for task_id in by_id:
        visit(task_id)
    @cache
    def ancestors(task_id):
        result = {task_id}
        for dep in by_id[task_id]["deps"]:
            result.update(ancestors(dep))
        return result

    covered = set()
    for track, root_id in roots.items():
        assert root_id in by_id, f"Unknown delivery root: {root_id}"
        assert by_id[root_id]["track"] == track, f"Root track mismatch: {root_id}"
        closure = ancestors(root_id)
        assigned = {t["id"] for t in tasks if t["track"] == track}
        assert assigned <= closure, f"Tasks disconnected from {track}: {assigned - closure}"
        if track == "main":
            assert closure == assigned, "Optional task blocks main delivery"
        covered.update(closure)
    assert covered == set(by_id), "Task is disconnected from delivery roots"
    complete = {t["id"] for t in tasks if t["status"] == "integrated"}
    for task_id in complete:
        assert set(by_id[task_id]["deps"]) <= complete, f"Integrated with open dependency: {task_id}"
    ready_by_track = {track: [t["id"] for t in tasks if t["track"] == track
                             and t["status"] == "open" and set(t["deps"]) <= complete]
                      for track in roots}
    downstream = {i: [t["id"] for t in tasks if i in t["deps"]] for i in by_id}
    if args.render:
        lines = ["BIZOOK CAPSTONE TASK CARDS — generated from tasks.json", "",
                 "Read README.txt before assignment. Source keys resolve in SOURCES.txt.",
                 "Goals are sketches until G06 publishes exact typed targets.",
                 "All proof tasks require module build, exact type and transitive axiom audit.",
                 "Allowed files are coordinator-assigned; default is Capstone/Work/<ID>.lean.",
                 "No worker edits shared pins, contracts, targets or task ledger.", "",
                 f"Task packages: {len(tasks)}. Integrated: {', '.join(sorted(complete))}.",
                 "Delivery roots: " + ", ".join(f"{k}={v}" for k, v in roots.items()),
                 "Optional formal cost proofs do not block main closure or benchmark validation.",
                 *[f"Dependency-ready ({k}): {', '.join(v) or 'none'}."
                   for k, v in ready_by_track.items()], "",
                 "Topological order: " + " -> ".join(ordered), ""]
        for task in tasks:
            i = task["id"]
            lines.extend([f"{i}: {task['title']}", "-" * 72,
                          f"Owner: {task['owner']} | Kind: {task['kind']} | Status: {task['status']}",
                          f"Track: {task['track']}",
                          "Prerequisites: " + (", ".join(task["deps"]) or "none"),
                          "Downstream: " + (", ".join(downstream[i]) or "none"),
                          "Goal: " + task["goal"], "Hints/traps: " + task["hints"],
                          "Acceptance: " + task["accept"],
                          "Source keys: " + ", ".join(task["sources"]), ""])
        (root / "TASKS.txt").write_text("\n".join(lines) + "\n")
    print(f"Validated {len(tasks)} unique task packages, source keys and acyclic dependencies.")
    print(f"Integrated: {', '.join(sorted(complete))}")
    for track, ready in ready_by_track.items():
        print(f"Dependency-ready ({track}): {', '.join(ready) or 'none'}")
    print("Main closure is independent of optional formal cost tasks.")


if __name__ == "__main__":
    main()
