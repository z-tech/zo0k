#!/usr/bin/env python3
"""Summarize retained benchmark logs. This does not run benchmarks."""
from pathlib import Path
import json, re, statistics
root=Path(__file__).resolve().parent
out={}
for name in ['A1','B1','B2','A2']:
 p=root/'logs'/f'final-paired-{name}.log'
 if not p.exists(): continue
 s=p.read_text()
 def median(label):
  m=re.search(r'  MEDIAN '+re.escape(label)+r'\s+([0-9.]+) s',s)
  return float(m[1]) if m else None
 sizes=re.search(r'proof bytes: min (\d+) max (\d+)',s)
 out[name]={'total_median_s':median('TOTAL seed -> proof file'),
    'witness_median_s':median('witness'),'commitment_median_s':median('level-0 commitment'),
    'zerocheck_median_s':median('  zero-check lockstep + adapter'),
    'opening_median_s':median('opening'),
    'verifier_median_s':median('verifier (parse + front end + opening, factored kernel)'),
    'proof_min_bytes':int(sizes[1]) if sizes else None,'proof_max_bytes':int(sizes[2]) if sizes else None,
    'runs':int(re.search(r'RUNS (\d+)',s)[1]) if 'RUNS ' in s else None,
    'pass':'RESULT time: PASS' in s}
if all(k in out for k in ['A1','B1','B2','A2']):
 a=statistics.mean(out[k]['total_median_s'] for k in ['A1','A2'])
 b=statistics.mean(out[k]['total_median_s'] for k in ['B1','B2'])
 out['comparison']={'summary':'mean of session medians, not pooled median',
   'baseline_s':a,'candidate_s':b,'time_reduction_percent':100*(1-b/a),
   'paired_reductions_percent':[100*(1-out[bk]['total_median_s']/out[ak]['total_median_s']) for ak,bk in [('A1','B1'),('A2','B2')]]}
s=(root/'logs'/'flock-restart.log').read_text()
m=re.search(r'Median latency: `([0-9.]+) s`',s)
if m:
 f=float(m[1]);out['flock']={'median_s':f,'target_1_5x_throughput_s':f/1.5,'measured_trials':20,
 'largest_proof_bytes':int(re.search(r'Largest proof: `(\d+)`',s)[1]),'trusted_verified':'Trusted verification: `passed`' in s}
 if 'comparison' in out: out['comparison'].update(candidate_over_flock=b/f,remaining_time_reduction_for_target_percent=100*(1-f/1.5/b))
print(json.dumps(out,indent=2))
