"""Direct unchanged-worker diagnostic; phase output, not ranked timing."""
import os, pathlib, subprocess, sys, time, json
worker, out = sys.argv[1:3]
out=pathlib.Path(out).resolve();out.mkdir(parents=True,exist_ok=False)
ready=out/'ready'; proof=out/'proof.bin'
env={'PATH':os.environ['PATH'],'TMPDIR':str(out),'RAYON_NUM_THREADS':'6',
     'FLOCK_PHASE_TIMING':'1','FLOCK_ZC_TIMING':'1'}
with (out/'phases.txt').open('w') as log:
 p=subprocess.Popen([worker,'18',str(ready),str(proof)],stdin=subprocess.PIPE,stdout=log,stderr=log,env=env,start_new_session=True)
 try:
  limit=time.monotonic()+300
  while not ready.exists():
   if p.poll() is not None: raise RuntimeError('worker exited: '+str(p.returncode))
   if time.monotonic()>limit: raise TimeoutError('readiness')
   time.sleep(.01)
  log.write('\n=== PRIVATE-SEED TIMED WORK BEGINS ===\n');log.flush()
  start=time.perf_counter();p.stdin.write(b'140737488355329\n');p.stdin.flush()
  while not proof.exists():
   if p.poll() is not None: raise RuntimeError('worker exited: '+str(p.returncode))
   if time.perf_counter()-start>300: raise TimeoutError('proof')
   time.sleep(.001)
  result={'diagnostic_seconds':time.perf_counter()-start,'proof_bytes':proof.stat().st_size}
  (out/'diagnostic.json').write_text(json.dumps(result,indent=2));print(result)
 finally:
  import signal
  try: os.killpg(p.pid,signal.SIGKILL)
  except ProcessLookupError: pass
  p.wait()
