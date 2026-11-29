#!/usr/bin/env python3
"""Describe six balanced-order Flock diagnostic sessions; never infer significance.

Usage:
  python3 analyze_repeat.py S1 Z1 B1 B2 Z2 S2 [--out repeat-results.json]
Each positional argument is score.json or its containing directory.
Only completed, verified sessions with identical settings are accepted.
"""
import argparse
import json
import math
import re
from pathlib import Path
from statistics import median

ORDER = ('stock', 'zmem', 'bank4', 'bank4', 'zmem', 'stock')


def quantile(xs, q):
    ys = sorted(xs)
    rank = (len(ys) - 1) * q
    lower = math.floor(rank)
    upper = math.ceil(rank)
    return ys[lower] + (ys[upper] - ys[lower]) * (rank - lower)


def describe(xs):
    med = median(xs)
    p10, p90 = quantile(xs, .1), quantile(xs, .9)
    return {
        'n': len(xs), 'median_s': med, 'min_s': min(xs), 'max_s': max(xs),
        'p10_s': p10, 'p90_s': p90, 'p90_p10': p90 / p10,
        'iqr_s': quantile(xs, .75) - quantile(xs, .25),
        'mad_s': median([abs(x - med) for x in xs]),
    }


def parse_vm_stat(path):
    """Read macOS vm_stat without assigning systemwide events to any process."""
    text = path.read_text()
    page = re.search(r'page size of (\d+) bytes', text)
    if not page:
        raise ValueError(f'{path}: no vm_stat page size')
    counters = {}
    for line in text.splitlines():
        match = re.match(r'^(.+?):\s+(\d+)\.?\s*$', line)
        if match:
            counters[match.group(1).strip('"')] = int(match.group(2))
    return int(page.group(1)), counters


def vm_summary(score_path):
    # Durable copied scores use PREFIX-score.json / PREFIX-vm-{before,after}.txt.
    # A raw session directory may instead contain score.json / vm-*.txt.
    name = score_path.name
    prefix = name[:-len('-score.json')] + '-' if name.endswith('-score.json') else ''
    before = score_path.parent / (prefix + 'vm-before.txt')
    after = score_path.parent / (prefix + 'vm-after.txt')
    if not before.exists() or not after.exists():
        return {'available': False, 'reason': 'before/after snapshot pair not available',
                'before_path': str(before), 'after_path': str(after)}
    page0, a = parse_vm_stat(before)
    page1, b = parse_vm_stat(after)
    if page0 != page1:
        raise ValueError(f'{score_path}: vm_stat page sizes differ')
    keys = ('Swapins', 'Swapouts', 'Pageins', 'Pageouts', 'Compressions', 'Decompressions')
    changes = {}
    for key in keys:
        if key not in a or key not in b:
            continue
        delta = b[key] - a[key]
        if delta < 0:
            raise ValueError(f'{score_path}: {key} counter decreased; possible reboot/reset')
        changes[key] = {'pages_delta': delta, 'page_equivalent_gib': delta * page0 / (1024 ** 3)}
    gauges = {}
    for key in ('Pages free', 'Pages active', 'Pages inactive', 'Pages wired down',
                'Pages stored in compressor', 'Pages occupied by compressor'):
        if key in a and key in b:
            gauges[key] = {'before_pages': a[key], 'after_pages': b[key]}
    return {
        'available': True, 'page_size_bytes': page0,
        'before_path': str(before), 'after_path': str(after),
        'counter_deltas': changes, 'gauges': gauges,
        'scope': 'Systemwide entire session, including setup, all warmups, proving, verifier work, teardown and unrelated activity.',
        'interpretation': 'GiB is page-equivalent counter volume, not measured disk bytes/bandwidth or per-proof memory use. These snapshots cannot attribute paging to timed proving or prove its causal contribution to latency.',
    }


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('scores', nargs=6)
    ap.add_argument('--out', type=Path)
    ap.add_argument('--expected-warmups', type=int, default=5)
    ap.add_argument('--expected-runs', type=int, default=10)
    args = ap.parse_args()
    sessions = []
    settings = []
    for index, (variant, name) in enumerate(zip(ORDER, args.scores), 1):
        path = Path(name)
        if path.is_dir():
            path /= 'score.json'
        m = json.loads(path.read_text())['metrics']
        xs = m['trial_seconds']
        if (m.get('verified') is not True or m['batch_size'] != 262144 or
                m['warmup_runs'] != args.expected_warmups or
                m['measured_runs'] != args.expected_runs or len(xs) != args.expected_runs or
                any(not isinstance(x, (int, float)) or not math.isfinite(x) or x <= 0 for x in xs)):
            raise ValueError(f'{path}: incomplete, unverified, invalid, or unexpected configuration')
        warm = m.get('warmup_trial_seconds', [])
        if len(warm) != args.expected_warmups:
            raise ValueError(f'{path}: wrong number of warmup samples')
        settings.append((m['batch_size'], m['threads'], m['warmup_runs'], m['measured_runs']))
        sessions.append({
            'order': index, 'variant': variant, 'path': str(path),
            **describe(xs), 'trial_seconds': xs, 'warmup_trial_seconds': warm,
            'proof_bytes': m['proof_bytes'], 'verified': True,
            'vm_systemwide': vm_summary(path),
            'first_half_median_s': median(xs[:len(xs)//2]),
            'second_half_median_s': median(xs[len(xs)//2:]),
        })
    if len(set(settings)) != 1:
        raise ValueError('Session configurations differ; do not compare as a balanced repeat')
    pooled = {}
    for variant in ('stock', 'zmem', 'bank4'):
        ss = [s for s in sessions if s['variant'] == variant]
        xs = [x for s in ss for x in s['trial_seconds']]
        pooled[variant] = {
            **describe(xs), 'sessions': len(ss),
            'session_medians_s': [s['median_s'] for s in ss],
            'session_median_ratio_later_over_earlier': ss[1]['median_s']/ss[0]['median_s'],
        }
    comparisons = {}
    for variant in ('zmem', 'bank4'):
        sm = pooled['stock']['session_medians_s']
        cm = pooled[variant]['session_medians_s']
        # Both are in chronological order: the second round's order is reversed.
        reductions = [100 * (1 - c/s) for c, s in zip(cm, sm)]
        if all(r > 0 for r in reductions):
            direction = 'faster median in both windows; not a significance claim'
        elif all(r < 0 for r in reductions):
            direction = 'slower median in both windows; not a significance claim'
        else:
            direction = 'mixed or tied direction across windows'
        comparisons[variant] = {
            'median_time_reduction_pct_by_round': reductions,
            'direction': direction,
            'pooled_median_time_reduction_pct': 100 * (1 - pooled[variant]['median_s']/pooled['stock']['median_s']),
        }
    report = {
        'protocol': {'batch_size': settings[0][0], 'threads': settings[0][1],
                     'warmups_per_session': settings[0][2], 'measured_per_session': settings[0][3],
                     'order': list(ORDER), 'ranked_protocol': False},
        'sessions': sessions, 'pooled_descriptive': pooled, 'comparisons_descriptive': comparisons,
        'interpretation': [
            'All samples retained; warmups excluded from measured statistics.',
            'Read session medians and round directions before pooled medians.',
            'Two sessions per variant, not twenty independent experimental replications.',
            'Balanced average order helps with simple linear drift; it cannot remove nonlinear drift, carryover, or host interference.',
            'No confidence intervals or p-values: within-session trials may be dependent and only two sessions per variant were run.',
            'This diagnostic is 5+10 by default, not the full ranked 20+100 protocol or an official hardware score.',
            'VM deltas cover each entire systemwide session, not timed proving alone. Active paging can limit extrapolation to larger-memory hardware; it does not by itself quantify or explain a candidate speedup.',
        ],
    }
    if args.out:
        args.out.write_text(json.dumps(report, indent=2) + '\n')
    print('Session                 n   median s    p10–p90 s        min–max s')
    for s in sessions:
        print(f"{s['order']} {s['variant']:<20} {s['n']:>2}   {s['median_s']:.6f}   "
              f"{s['p10_s']:.6f}–{s['p90_s']:.6f}   {s['min_s']:.6f}–{s['max_s']:.6f}")
    print('\nPooled descriptive summaries (two sessions per variant):')
    for v, p in pooled.items():
        print(f"{v:<8} n={p['n']} median={p['median_s']:.6f}s "
              f"session medians={p['session_medians_s']} "
              f"later/earlier={p['session_median_ratio_later_over_earlier']:.3f}")
    print('\nPositive percentage = less proving time than stock in that round:')
    for v, c in comparisons.items():
        rs = c['median_time_reduction_pct_by_round']
        print(f"{v:<8} round1={rs[0]:+.2f}% round2={rs[1]:+.2f}%: {c['direction']}")
    print('\nSystemwide VM counter deltas over complete sessions (page-equivalent GiB):')
    for s in sessions:
        vm = s['vm_systemwide']
        if not vm['available']:
            print(f"{s['order']} {s['variant']:<8} snapshots unavailable")
            continue
        counters = vm['counter_deltas']
        si = counters.get('Swapins', {}).get('page_equivalent_gib')
        so = counters.get('Swapouts', {}).get('page_equivalent_gib')
        fmt = lambda v: 'n/a' if v is None else f'{v:.3f} GiB'
        print(f"{s['order']} {s['variant']:<8} swap-in={fmt(si)} swap-out={fmt(so)}")
    print('VM includes setup, warmups, verifier and unrelated activity; no timed-proof attribution.')
    print('\nDiagnostic only. No independent-trial significance or official score claimed.')


if __name__ == '__main__':
    main()
