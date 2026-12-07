#!/usr/bin/env python3
"""Consistent source-line accounting for the Zook and z-lean Lean repositories.

Generalizes component_map_7f03234.py (same component grouping, copied verbatim below) with a
corrected lexer, per-declaration span attribution and baseline diffs. See ../loc-schema.json.

Subcommands:
  footprint                        (all Git-visible Zook Lean in the working tree)
  files --repo zook|z-lean|all [--rev REV] [--json OUT]
  spans --metadata declaration-metadata.json [--repo ...] [--json OUT]   (F02a output)
  diff  --base-zook REV --base-zlean REV [--overrides FILE] [--json OUT]

Lexer fixes versus component_map_7f03234.py: char literals ('"', '-', '\\n', '\\x41', '\\u{..}')
do not open strings/comments; primes in identifiers (x', h'') are not char literals; `--` inside
strings is not a comment; raw strings r"..." / r#"..."# are strings; `/--` and `/-!` are nested
comments like `/-`. Every physical line lands in exactly one bucket:
  blank        : line is whitespace only in the source
  comment_only : non-blank in source, but blank after comments are stripped
  code         : everything else (a line with code plus a trailing comment is code)
"""
import argparse, json, subprocess, sys, fnmatch
from pathlib import Path

REPOS = {'zook': Path('/Users/zitek/Documents/GitHub/bizook'),
         'z-lean': Path('/Users/zitek/Documents/GitHub/z-lean')}
HERE = Path(__file__).resolve().parent
PLAN = HERE.parent
IDCH = lambda c: c.isalnum() or c in "_'!?" or ord(c) > 127


def strip_comments(s):
    """Replace comment text by spaces (newlines kept); strings and char literals kept verbatim."""
    out = []; i = 0; n = len(s); depth = 0
    while i < n:
        c = s[i]
        if depth:
            if s.startswith('/-', i): depth += 1; out.append('  '); i += 2
            elif s.startswith('-/', i): depth -= 1; out.append('  '); i += 2
            else: out.append('\n' if c == '\n' else ' '); i += 1
            continue
        if s.startswith('/-', i): depth = 1; out.append('  '); i += 2; continue
        if s.startswith('--', i):
            j = s.find('\n', i); j = n if j < 0 else j
            out.append(' ' * (j - i)); i = j; continue
        # raw string r"..." / r#"..."#  (r must not continue an identifier)
        if c == 'r' and (i == 0 or not IDCH(s[i - 1])):
            j = i + 1
            while j < n and s[j] == '#': j += 1
            if j < n and s[j] == '"':
                hashes = j - i - 1
                end = s.find('"' + '#' * hashes, j + 1)
                end = n if end < 0 else end + 1 + hashes
                out.append(s[i:end]); i = end; continue
        if c == '"':
            j = i + 1
            while j < n and s[j] != '"':
                j += 2 if s[j] == '\\' else 1
            j = min(j + 1, n)
            out.append(s[i:j]); i = j; continue
        if c == "'" and (i == 0 or not IDCH(s[i - 1])):
            # char literal: 'x' | '\x..' | '\u{..}' | '\n' | '\''
            if i + 1 < n and s[i + 1] == '\\':
                j = s.find("'", i + 3)  # skips escaped quote at i+2
                if j != -1 and j - i <= 12 and '\n' not in s[i:j]:
                    out.append(s[i:j + 1]); i = j + 1; continue
            elif i + 2 < n and s[i + 2] == "'" and s[i + 1] != '\n':
                out.append(s[i:i + 3]); i += 3; continue
        out.append(c); i += 1
    assert depth == 0, 'unterminated block comment'
    return ''.join(out)


def classify(text):
    """Return (per-line bucket list). Lines are '\\n'-separated (a trailing newline adds none)."""
    lines = text.split('\n')
    if lines and lines[-1] == '': lines.pop()
    clean = strip_comments(text).split('\n')
    kinds = []
    for k, l in enumerate(lines):
        cl = clean[k] if k < len(clean) else ''
        if not l.strip(): kinds.append('blank')
        elif not cl.strip(): kinds.append('comment_only')
        else: kinds.append('code')
    return kinds


def counts(kinds):
    c = {'physical': len(kinds), 'code': kinds.count('code'),
         'blank': kinds.count('blank'), 'comment_only': kinds.count('comment_only')}
    assert c['physical'] == c['code'] + c['blank'] + c['comment_only']
    return c


# ---- repository access (git show for past revisions; no checkout) ----
def git(repo, *a):
    return subprocess.check_output(['git', *a], cwd=REPOS[repo], text=True)


def list_files(repo, rev=None):
    if rev:
        return sorted(f for f in git(repo, 'ls-tree', '-r', '--name-only', rev).splitlines() if f.endswith('.lean'))
    return sorted(git(repo, 'ls-files', '*.lean').splitlines())


def read_file(repo, path, rev=None):
    if rev:
        return subprocess.check_output(['git', 'show', f'{rev}:{path}'], cwd=REPOS[repo]).decode('utf-8')
    return (REPOS[repo] / path).read_text(encoding='utf-8')


# ---- Zook component grouping: copied verbatim from component_map_7f03234.py ----
def zook_groups(files):
    W = 'Zook/Char2/Capstone/Work/'; C = 'Zook/Char2/Capstone/'; U = 'Upstreaming/'
    groups = {}
    def add(n, paths):
        for p in paths:
            assert p not in groups, p
            groups[p] = n
    def work(n, names): add(n, [W + x + '.lean' for x in names.split()])
    work('01 R1CS arithmetization and relation bridges', 'F02 F03 F05 F07 R01 R02 R09'); add('01 R1CS arithmetization and relation bridges', ['Review/R1CS.lean'])
    work('02 Codes, FFT, distance and decoding', 'C00 C01 C02 C03 C07 F04'); add('02 Codes, FFT, distance and decoding', [U + x + '.lean' for x in 'NovelBasis NovelBasisDegree NovelBasisFFT NovelBasisPad NovelBasisRank InterleavedDistance CodeSampling'.split()])
    work('03 Sumcheck and characteristic-two mask algebra', 'R03 R04 R05 R06 M01'); add('03 Sumcheck and characteristic-two mask algebra', [U + x + '.lean' for x in 'Folding SuffixMask SumcheckAgreement'.split()])
    work('04 Code testing, folding/switching and claim linking', 'C04 C05 C06 C09 R07 R08')
    work('05 Prover/verifier construction and schedule layout', 'P00 P01 P05 I02 I03')
    work('06 Claim state, observations and execution conformance', 'R00 M02 P04')
    work('07 Honest-execution completeness', 'P02 P03 S01')
    work('08 Knowledge soundness stage composition', 'I04 I05 I06 I07 S02 S03 S04 S05 S06')
    work('09 Masked-query privacy, simulator and HVZK', 'C08 M00 M03 M04 M05 M07 M08'); add('09 Masked-query privacy, simulator and HVZK', [U + 'UniformMask.lean'])
    work('10 Generic probability and query semantics', 'I00 I01 V00'); add('10 Generic probability and query semantics', [U + 'Lift.lean'])
    work('11 Error/query budgets and concrete profiles', 'V01 V02 V02a V03 V04 V04All'); add('11 Error/query budgets and concrete profiles', [C + 'TargetsProfiles.lean', C + 'Field.lean'])
    add('12 Protocol interfaces and target specifications', [C + x + '.lean' for x in 'InterfacesRev2 TargetsRev2 GenericTargets Targets'.split()] + ['Review/' + x + '.lean' for x in 'Encoding Conformance ProofTargets IOPContract'.split()])
    work('13 Final capstone assembly', 'H00 H04 H04All')
    add('14 Barrels, checks and descriptive schedule', [f for f in files if f not in groups])
    return groups


def zlean_group(path):
    parts = path.split('/')
    top = parts[0] if len(parts) > 1 else '(root)'
    if top == 'IOPKnowledge':
        return 'IOPKnowledge/' + path[len('IOPKnowledge/'):-len('.lean')]
    return top


def file_rows(repo, rev=None):
    files = list_files(repo, rev)
    groups = zook_groups(files) if repo == 'zook' else {f: zlean_group(f) for f in files}
    rows = []
    for f in files:
        rows.append({'repo': repo, 'file': f, 'component': groups[f], **counts(classify(read_file(repo, f, rev)))})
    return rows


KEYS = ['physical', 'code', 'blank', 'comment_only']
def total(rows): return {k: sum(r[k] for r in rows) for k in KEYS}


def aggregate(rows, key='component'):
    out = []
    for g in sorted({r[key] for r in rows}):
        rs = [r for r in rows if r[key] == g]
        out.append({key: g, 'files': len(rs), **total(rs)})
    return out


def cmd_files(a):
    repos = ['zook', 'z-lean'] if a.repo == 'all' else [a.repo]
    res = {}
    for r in repos:
        rows = file_rows(r, a.rev)
        res[r] = {'rev': a.rev or 'working-tree', 'total': total(rows), 'files': len(rows),
                  'components': aggregate(rows), 'per_file': rows}
        print(f'== {r} @ {a.rev or "working tree"}: {len(rows)} files  {total(rows)}')
        for g in res[r]['components']: print('  ', g)
    if a.json: Path(a.json).write_text(json.dumps(res, indent=1) + '\n')
    return res


def cmd_footprint(_args):
    """Count local Lean even if it is untracked or outside the capstone's imports."""
    root = PLAN.parent.parent
    paths = subprocess.check_output(
        ['git', 'ls-files', '-z', '--cached', '--others', '--exclude-standard', '--', '*.lean'],
        cwd=root,
    ).decode().split('\0')
    scopes = {'maintained': [], 'planning': []}
    for name in sorted(set(paths) - {''}):
        path = root / name
        if path.is_file():
            scope = 'planning' if name.startswith('planning/') else 'maintained'
            scopes[scope].append(counts(classify(path.read_text(encoding='utf-8'))))
    for scope, rows in [*scopes.items(), ('all', scopes['maintained'] + scopes['planning'])]:
        print(f'{scope:<12} {len(rows):>4} files   {total(rows)["code"]:>6,} code lines')


# ---- spans ----
def load_meta(path):
    d = json.loads(Path(path).read_text())
    if isinstance(d, dict):
        for k in ('declarations', 'constants', 'items'):
            if k in d: return d[k]
        raise SystemExit('metadata: no declaration list found')
    return [x for x in d if isinstance(x, dict) and 'name' in x]  # top-level list + summary object


def span_file(repo, path, decls, rev=None):
    kinds = classify(read_file(repo, path, rev))
    n = len(kinds)
    owner = [None] * n; size = [None] * n
    for d in decls:
        r = d['range']; s, e = r['start_line'], min(r['end_line'], n)  # Lean lines are 1-based
        w = (e - s, d['name'])
        for ln in range(max(s, 1) - 1, e):
            if size[ln] is None or w < size[ln]: size[ln] = w; owner[ln] = d['name']
    per = {}
    for k, kind in enumerate(kinds):
        nm = owner[k] or '<nondeclaration overhead>'
        per.setdefault(nm, {'physical': 0, 'code': 0, 'blank': 0, 'comment_only': 0})
        per[nm]['physical'] += 1; per[nm][kind] += 1
    assert sum(v['physical'] for v in per.values()) == n
    return counts(kinds), per


def cmd_spans(a):
    meta = load_meta(a.metadata)
    res = {}
    for repo in (['zook', 'z-lean'] if a.repo == 'all' else [a.repo]):
        byfile = {}
        for d in meta:
            if d.get('repo') != repo or d.get('generated') or not d.get('range'): continue
            byfile.setdefault(d['file'], []).append(d)
        rows = []; over = dict.fromkeys(KEYS, 0); decl = dict.fromkeys(KEYS, 0); tot = dict.fromkeys(KEYS, 0)
        for f in list_files(repo, a.rev):
            fc, per = span_file(repo, f, byfile.get(f, []), a.rev)
            o = per.pop('<nondeclaration overhead>', dict.fromkeys(KEYS, 0))
            dsum = {k: sum(v[k] for v in per.values()) for k in KEYS}
            for k in KEYS: over[k] += o[k]; decl[k] += dsum[k]; tot[k] += fc[k]
            rows.append({'file': f, 'total': fc, 'overhead': o, 'declarations': per})
        assert all(tot[k] == over[k] + decl[k] for k in KEYS)
        res[repo] = {'total': tot, 'in_declarations': decl, 'nondeclaration_overhead': over, 'per_file': rows}
        print(f'== {repo}: total {tot}\n   in declarations {decl}\n   overhead {over}')
    if a.json: Path(a.json).write_text(json.dumps(res, indent=1) + '\n')
    return res


# ---- diff ----
def bucket_of(repo, path, overrides):
    best = None
    for pat, b in overrides.items():
        if path == pat or path.startswith(pat.rstrip('/') + '/') or fnmatch.fnmatch(path, pat):
            if best is None or len(pat) > len(best[0]): best = (pat, b)
    if best: return best[1]
    return 'library' if repo == 'z-lean' else 'client'


def cmd_diff(a):
    ov = json.loads(Path(a.overrides).read_text()) if a.overrides else {}
    bases = {'zook': a.base_zook, 'z-lean': a.base_zlean}
    res = {}; comb = {}
    for repo, brev in bases.items():
        def cnt(rev):
            m = {}
            for f in list_files(repo, rev):
                m[f] = counts(classify(read_file(repo, f, rev)))
            return m
        old = cnt(brev)
        if a.head_zook and repo == 'zook' or a.head_zlean and repo == 'z-lean':
            hr = a.head_zook if repo == 'zook' else a.head_zlean; new = cnt(hr)
        else:
            new = {f: counts(classify(read_file(repo, f))) for f in list_files(repo)}
        buckets = {}; per_file = []
        for f in sorted(set(old) | set(new)):
            o = old.get(f, dict.fromkeys(KEYS, 0)); n_ = new.get(f, dict.fromkeys(KEYS, 0))
            b = bucket_of(repo, f, ov)
            d = {k: n_[k] - o[k] for k in KEYS}
            for tgt in (buckets.setdefault(b, {'old': dict.fromkeys(KEYS, 0), 'new': dict.fromkeys(KEYS, 0)}),):
                for k in KEYS: tgt['old'][k] += o[k]; tgt['new'][k] += n_[k]
            if any(d.values()): per_file.append({'file': f, 'bucket': b, 'old': o, 'new': n_, 'delta': d})
        for b, v in buckets.items():
            v['delta'] = {k: v['new'][k] - v['old'][k] for k in KEYS}
            c = comb.setdefault(b, {'old': dict.fromkeys(KEYS, 0), 'new': dict.fromkeys(KEYS, 0)})
            for k in KEYS: c['old'][k] += v['old'][k]; c['new'][k] += v['new'][k]
        res[repo] = {'base': brev, 'buckets': buckets, 'changed_files': per_file}
        print(f'== {repo} vs {brev}')
        for b, v in sorted(buckets.items()): print(f'   {b:8s} physical {v["delta"]["physical"]:+d}  code {v["delta"]["code"]:+d}')
    for v in comb.values(): v['delta'] = {k: v['new'][k] - v['old'][k] for k in KEYS}
    tot = {k: sum(v['delta'][k] for v in comb.values()) for k in KEYS}
    res['combined'] = {'buckets': comb, 'delta': tot}
    print(f'== combined delta: physical {tot["physical"]:+d}  code {tot["code"]:+d}')
    if a.json: Path(a.json).write_text(json.dumps(res, indent=1) + '\n')
    return res


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sp = p.add_subparsers(dest='cmd', required=True)
    sp.add_parser('footprint', help='count maintained, planning and all local Lean code lines')
    f = sp.add_parser('files'); f.add_argument('--repo', choices=['zook', 'z-lean', 'all'], default='all'); f.add_argument('--rev'); f.add_argument('--json')
    s = sp.add_parser('spans'); s.add_argument('--metadata', default=str(PLAN / 'declaration-metadata.json')); s.add_argument('--repo', choices=['zook', 'z-lean', 'all'], default='all'); s.add_argument('--rev'); s.add_argument('--json')
    d = sp.add_parser('diff'); d.add_argument('--base-zook', required=True); d.add_argument('--base-zlean', required=True)
    d.add_argument('--head-zook'); d.add_argument('--head-zlean'); d.add_argument('--overrides', help='JSON {path|prefix|glob: bucket}'); d.add_argument('--json')
    a = p.parse_args()
    {'footprint': cmd_footprint, 'files': cmd_files, 'spans': cmd_spans, 'diff': cmd_diff}[a.cmd](a)


if __name__ == '__main__':
    main()
