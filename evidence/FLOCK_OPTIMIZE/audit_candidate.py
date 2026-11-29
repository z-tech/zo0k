"""Compare every tracked file with the pristine baseline; fail protected edits."""
import hashlib,json,pathlib,subprocess,sys
base=pathlib.Path(sys.argv[1]); candidate=pathlib.Path(sys.argv[2]); output=pathlib.Path(sys.argv[3])
changed=[]; added=[]
for p in base.rglob('*'):
 if not p.is_file(): continue
 rel=p.relative_to(base)
 if not (candidate/rel).is_file(): raise RuntimeError('missing '+str(rel))
 if p.read_bytes()!=(candidate/rel).read_bytes(): changed.append(str(rel))
for p in candidate.rglob('*'):
 if p.is_file() and not (base/p.relative_to(candidate)).exists(): added.append(str(p.relative_to(candidate)))
assert all(p.startswith(('crates/flock-core/src/','crates/flock-prover/src/')) for p in changed+added),(changed,added)
r={'base':'13f9c4b20f0b3c30338641ef2d5d1dd12d314560','changed':changed,'added':added,'protected_files_identical':True,'verifier_sha256':hashlib.sha256((candidate/'benchmark-tools/trusted/flock_benchmark_verifier').read_bytes()).hexdigest()}
output.write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r))
