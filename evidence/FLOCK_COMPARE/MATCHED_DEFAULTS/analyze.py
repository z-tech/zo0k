#!/usr/bin/env python3
"""Summarize a run.py output directory without rerunning any benchmarks.

Usage: python3 analyze.py RUN_DIRECTORY
Writes analysis.txt and analysis.json in that directory. VM counters cover each
whole worker (startup + fixed-seed warmup + timed proof + teardown), not just the
timed proof; they are system-wide page-equivalents, not physical disk bytes.
"""
import argparse
import json
import re
import statistics
from collections import Counter, defaultdict
from pathlib import Path


def describe(values):
    if not values:
        return dict(n=0, median=None, min=None, max=None)
    return dict(n=len(values), median=statistics.median(values),
                min=min(values), max=max(values))


def verification(rows):
    counts = Counter('passed' if r.get('verified') is True else
                     'failed' if r.get('verified') is False else 'pending'
                     for r in rows)
    return {key: counts[key] for key in ('passed', 'failed', 'pending')}


def vm_values(path):
    text = path.read_text()
    page_size = int(re.search(r'page size of (\d+) bytes', text).group(1))
    counters = {key.strip('"'): int(value) for key, value in
                re.findall(r'^([^:\n]+):\s+(\d+)\.?$', text, re.M)}
    return page_size, counters


def vm_delta(directory):
    before, after = directory / 'vm-before-start.txt', directory / 'vm-proof.txt'
    if not before.exists() or not after.exists():
        return dict(available=False, reason='missing VM snapshot')
    size, a = vm_values(before)
    size_after, b = vm_values(after)
    if size != size_after:
        return dict(available=False, reason='VM page sizes differ')
    delta = {key: b[key] - a[key] for key in ('Swapins', 'Swapouts')}
    if any(value < 0 for value in delta.values()):
        return dict(available=False, reason='VM counters decreased/reset')
    return dict(available=True, page_size_bytes=size,
                swapin_pages=delta['Swapins'], swapout_pages=delta['Swapouts'],
                swapin_page_equivalent_gib=delta['Swapins'] * size / 2**30,
                swapout_page_equivalent_gib=delta['Swapouts'] * size / 2**30)


def vm_summary(rows):
    values = [r['whole_worker_vm'] for r in rows if r['whole_worker_vm']['available']]
    return dict(snapshot_count=len(values), missing_count=len(rows)-len(values),
                swapin_page_equivalent_gib=sum(v['swapin_page_equivalent_gib'] for v in values),
                swapout_page_equivalent_gib=sum(v['swapout_page_equivalent_gib'] for v in values))


def analyze(directory):
    metadata = json.loads((directory / 'metadata.json').read_text())
    rows = [json.loads(line) for line in (directory / 'results.jsonl').read_text().splitlines()
            if line.strip()]
    warnings = []
    for row in rows:
        # run.py updates per-trial files as deferred verification proceeds;
        # results.jsonl gets those statuses only when all verification finishes.
        latest_path = directory / row['tag'] / 'result.json'
        if latest_path.exists():
            latest = json.loads(latest_path.read_text())
            for key in ('tag', 'kind', 'seed', 'seconds', 'proof_sha256'):
                if row.get(key) != latest.get(key):
                    raise ValueError(f'{latest_path}: {key} differs from results.jsonl')
            row.update(latest)
        row['whole_worker_vm'] = vm_delta(directory / row['tag'])
    measured = [r for r in rows if r['measured']]
    kinds = {}
    for kind in ('stock', 'zook'):
        all_kind = [r for r in rows if r['kind'] == kind]
        selected = [r for r in measured if r['kind'] == kind]
        values = [r['seconds'] for r in selected]
        half = len(values) // 2
        early = describe(values[:half])
        late = describe(values[-half:] if half else [])
        drift = (100 * (late['median'] / early['median'] - 1)) if half else None
        kinds[kind] = dict(seconds=describe(values), early_half_seconds=early,
                           late_half_seconds=late, late_vs_early_percent=drift,
                           verification_all=verification(all_kind),
                           verification_measured=verification(selected),
                           whole_worker_vm_all=vm_summary(all_kind),
                           whole_worker_vm_measured=vm_summary(selected))
    pairs_by_id = defaultdict(dict)
    for row in measured:
        pair_id = row['tag'].rsplit('-', 1)[0]
        if row['kind'] in pairs_by_id[pair_id]:
            raise ValueError(f'duplicate {row["kind"]} in pair {pair_id}')
        pairs_by_id[pair_id][row['kind']] = row
    pairs = []
    for pair_id, pair in pairs_by_id.items():
        if not all(kind in pair for kind in ('stock', 'zook')):
            warnings.append(f'Incomplete measured pair {pair_id}; omitted from paired ratios.')
            continue
        stock, zook = pair['stock'], pair['zook']
        if stock['seed'] != zook['seed']:
            raise ValueError(f'pair {pair_id} input seeds differ')
        ratio = zook['seconds'] / stock['seconds']
        pairs.append(dict(pair=pair_id, seed=stock['seed'], stock_seconds=stock['seconds'],
                          zook_seconds=zook['seconds'], zook_over_stock=ratio,
                          zook_time_reduction_percent=100 * (1-ratio),
                          both_verified=stock.get('verified') is True and zook.get('verified') is True))
    stock_median, zook_median = (kinds[k]['seconds']['median'] for k in ('stock', 'zook'))
    median_ratio = zook_median / stock_median if stock_median and zook_median else None
    counts = verification(rows)
    if counts['failed'] or counts['pending']:
        warnings.append('Correctness is incomplete or failed; timing summaries are provisional.')
    if metadata.get('diagnostics'):
        warnings.append('Diagnostic debug/oracle instrumentation was enabled; do not use as a speed result.')
    warnings.append('Small local diagnostic sample; no statistical significance or official challenge score claimed.')
    warnings.append('Early/late halves follow each implementation\'s run order; for odd n the middle run is excluded.')
    warnings.append('VM deltas are system-wide across whole worker lifetimes, including warmup; not timed-proof-only or physical disk bytes.')
    return dict(metadata=metadata, verification_all=counts,
                verification_measured=verification(measured), kinds=kinds, pairs=pairs,
                paired_zook_over_stock=describe([p['zook_over_stock'] for p in pairs]),
                pairs_zook_faster=sum(p['zook_over_stock'] < 1 for p in pairs),
                ratio_of_measured_medians_zook_over_stock=median_ratio,
                zook_time_reduction_from_medians_percent=100 * (1-median_ratio) if median_ratio is not None else None,
                rows=rows, warnings=warnings)


def render(result):
    lines = ['Matched-defaults local diagnostic analysis',
             f'Timing: {result["metadata"].get("timing", "unspecified")}',
             f'All proofs: {result["verification_all"]}',
             f'Measured proofs: {result["verification_measured"]}', '']
    for kind, data in result['kinds'].items():
        timing = data['seconds']
        if not timing['n']:
            lines.append(f'{kind}: no measured samples')
            continue
        lines.append(f'{kind}: n={timing["n"]}, median={timing["median"]:.6f}s, range={timing["min"]:.6f}–{timing["max"]:.6f}s')
        if data['late_vs_early_percent'] is not None:
            lines.append(f'  Early/late half medians: {data["early_half_seconds"]["median"]:.6f}s / {data["late_half_seconds"]["median"]:.6f}s; late change {data["late_vs_early_percent"]:+.2f}%')
        for label, field in [('Measured-worker intervals', 'whole_worker_vm_measured'),
                             ('All-worker intervals', 'whole_worker_vm_all')]:
            vm = data[field]
            lines.append(f'  {label}: swap in/out {vm["swapin_page_equivalent_gib"]:.3f}/{vm["swapout_page_equivalent_gib"]:.3f} GiB page-equivalent; {vm["snapshot_count"]} snapshots, {vm["missing_count"]} missing')
    ratio = result['ratio_of_measured_medians_zook_over_stock']
    if ratio is not None:
        lines += ['', f'Ratio of medians, Zook/stock: {ratio:.6f}; Zook time reduction {result["zook_time_reduction_from_medians_percent"]:+.2f}%']
    paired = result['paired_zook_over_stock']
    if paired['n']:
        lines.append(f'Paired Zook/stock ratios: n={paired["n"]}, median={paired["median"]:.6f}, range={paired["min"]:.6f}–{paired["max"]:.6f}; Zook lower in {result["pairs_zook_faster"]}/{paired["n"]}')
        lines.append('Pair  stock_s   zook_s    Zook/stock  Zook_time_reduction  both_verified')
        for pair in result['pairs']:
            lines.append(f'{pair["pair"]:>4}  {pair["stock_seconds"]:.6f}  {pair["zook_seconds"]:.6f}  {pair["zook_over_stock"]:.6f}    {pair["zook_time_reduction_percent"]:+.2f}%             {pair["both_verified"]}')
    lines += ['', 'Whole-worker system-wide VM deltas (page-equivalent GiB):', 'Trial       swap_in  swap_out']
    for row in result['rows']:
        vm = row['whole_worker_vm']
        values = (f'{vm["swapin_page_equivalent_gib"]:.3f}    {vm["swapout_page_equivalent_gib"]:.3f}'
                  if vm['available'] else vm['reason'])
        lines.append(f'{row["tag"]:<11} {values}')
    lines += ['', *result['warnings'], '']
    return '\n'.join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path)
    directory = parser.parse_args().directory.resolve()
    result = analyze(directory)
    (directory / 'analysis.json').write_text(json.dumps(result, indent=2) + '\n')
    text = render(result)
    (directory / 'analysis.txt').write_text(text)
    print(text, end='')


if __name__ == '__main__':
    main()
