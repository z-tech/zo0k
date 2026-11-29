#!/usr/bin/env python3
"""Serial default-settings comparison; verification exits before the next worker.

Diagnostic timing, not the checksum-pinned challenge judge. All runs use full
2^18 inputs, a fresh worker, and that worker's one fixed-seed warmup. The clock
starts before stdin seed delivery and ends after proof capture (not teardown).
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import stat
import statistics
import subprocess
import time

HERE = Path(__file__).resolve().parent


def snapshot():
    return subprocess.check_output(['/usr/bin/vm_stat'], text=True)


def stop(proc):
    # Match challenge boundary: stop/reap before any verification allocation.
    if proc.poll() is None:
        try:
            proc.kill()
        except ProcessLookupError:
            pass
    proc.wait()


def capture(path):
    try:
        fd = os.open(path, os.O_RDONLY | os.O_NONBLOCK | os.O_NOFOLLOW)
    except FileNotFoundError:
        return None
    with os.fdopen(fd, 'rb') as f:
        before = os.fstat(f.fileno())
        assert stat.S_ISREG(before.st_mode), 'proof must be a regular file'
        assert 0 < before.st_size <= 500_000, before.st_size
        data = f.read(500_001)
        assert os.fstat(f.fileno()).st_size == before.st_size == len(data)
        return data


def trial(args, tag, kind, seed, measured):
    dest = args.out / tag
    dest.mkdir(parents=True, exist_ok=False)
    ready, proof = dest / 'ready', dest / 'proof.bin'
    env = {'RAYON_NUM_THREADS': str(args.threads), 'TMPDIR': str(dest)}
    if kind == 'zook':
        env.update(Q_FRONT_THREADS=str(args.threads), FLOCK_WIDE_M='30',
                   Q_SKIP_L0_COMMIT='1')
        if args.diagnostics:
            env.update(FLOCK_ZC_GPU_DEBUG='1', FLOCK_ZC_AB_GPU_DEBUG='1',
                       FLOCK_LINCHECK_GPU_DEBUG='1', FLOCK_ZC_K_GPU_DEBUG='1',
                       FLOCK_ZC_R2_GPU_DEBUG='1', Q_ZFOLD_CHECK='1')
        command = [str(args.zook), 'worker', '18', str(ready), str(proof)]
    else:
        command = [str(args.stock), '18', str(ready), str(proof)]
    (dest / 'env.json').write_text(json.dumps(env, indent=2) + '\n')
    (dest / 'vm-before-start.txt').write_text(snapshot())
    startup = time.perf_counter()
    with (dest / 'worker.log').open('wb') as log:
        proc = subprocess.Popen(command, stdin=subprocess.PIPE, stdout=log,
                                stderr=log, env=env, start_new_session=True)
        try:
            while not ready.is_file():
                if proc.poll() is not None:
                    raise RuntimeError(f'{tag}: worker exited before ready: {proc.returncode}')
                if time.perf_counter() - startup > 300:
                    raise TimeoutError(f'{tag}: readiness timeout')
                time.sleep(.0001)
            ready_seconds = time.perf_counter() - startup
            if seed is None:
                seed = int.from_bytes(os.urandom(8), 'little')
            start = time.perf_counter()
            proc.stdin.write(f'{seed}\n'.encode())
            proc.stdin.flush()
            proc.stdin.close()
            while True:
                data = capture(proof)
                if data is not None:
                    break
                if proc.poll() is not None:
                    data = capture(proof)
                    if data is None:
                        raise RuntimeError(f'{tag}: worker exited without proof: {proc.returncode}')
                    break
                if time.perf_counter() - start > 900:
                    raise TimeoutError(f'{tag}: proof timeout')
                time.sleep(.0001)
            seconds = time.perf_counter() - start
        finally:
            stop(proc)
    (dest / 'vm-proof.txt').write_text(snapshot())
    # Save the immutable copy now; defer all verification until timing finishes.
    # This also avoids each verifier's cache/paging footprint affecting timings.
    proof.write_bytes(data)
    row = dict(tag=tag, kind=kind, measured=measured, seed=seed, seconds=seconds,
               ready_seconds=ready_seconds, proof_bytes=len(data),
               proof_sha256=hashlib.sha256(data).hexdigest(), verified=None)
    (dest / 'result.json').write_text(json.dumps(row, indent=2) + '\n')
    with (args.out / 'results.jsonl').open('a') as f:
        f.write(json.dumps(row) + '\n')
    print(json.dumps(row), flush=True)
    return seed


def verify_saved(args, row):
    tag, kind, seed = row['tag'], row['kind'], row['seed']
    dest = args.out / tag
    proof = dest / 'proof.bin'
    env = json.loads((dest / 'env.json').read_text())
    assert hashlib.sha256(proof.read_bytes()).hexdigest() == row['proof_sha256']
    verifier = ([str(args.zook), 'verify', '18', str(seed), str(proof)]
                if kind == 'zook' else
                [str(args.stock_verify), '18', str(seed), str(proof)])
    verify_start = time.perf_counter()
    with (dest / 'verify.log').open('wb') as log:
        result = subprocess.run(verifier, stdout=log, stderr=log, env=env, timeout=300)
    row.update(verified=result.returncode == 0,
               verify_seconds=time.perf_counter()-verify_start)
    (dest / 'result.json').write_text(json.dumps(row, indent=2) + '\n')
    print(f'{tag}: verified={row["verified"]}', flush=True)
    if result.returncode:
        raise RuntimeError(f'{tag}: proof verification failed; see {dest / "verify.log"}')


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--stock', type=Path, required=True)
    p.add_argument('--zook', type=Path, required=True)
    p.add_argument('--stock-verify', type=Path, required=True)
    p.add_argument('--out', type=Path, required=True)
    p.add_argument('--threads', type=int, default=6)
    p.add_argument('--warm-pairs', type=int, default=2)
    p.add_argument('--pairs', type=int, default=8)
    p.add_argument('--only', choices=['stock', 'zook'])
    p.add_argument('--diagnostics', action='store_true',
                   help='Zook GPU debug logging and CPU z-fold oracle; not a timing run')
    args = p.parse_args()
    args.out = args.out.resolve()
    args.out.mkdir(parents=True, exist_ok=False)
    for key in ('stock', 'zook', 'stock_verify'):
        value = getattr(args, key).resolve()
        setattr(args, key, value)
        assert value.is_file(), value
    metadata = dict(threads=args.threads, warm_pairs=args.warm_pairs,
                    pairs=args.pairs, poll_seconds=.0001, sandbox=False,
                    diagnostics=args.diagnostics,
                    log2=18, timing='before seed delivery through immutable proof capture',
                    binaries={key: {'path':str(getattr(args,key)), 'sha256':hashlib.sha256(getattr(args,key).read_bytes()).hexdigest()}
                              for key in ('stock','zook','stock_verify')})
    (args.out / 'metadata.json').write_text(json.dumps(metadata, indent=2) + '\n')
    for pair in range(args.warm_pairs + args.pairs):
        order = ('stock', 'zook') if pair % 2 == 0 else ('zook', 'stock')
        seed = None
        for kind in order:
            if args.only and kind != args.only:
                continue
            seed = trial(args, f'{pair:02}-{kind}', kind, seed, pair >= args.warm_pairs)
    rows = [json.loads(s) for s in (args.out / 'results.jsonl').read_text().splitlines()]
    for row in rows:
        verify_saved(args, row)
    (args.out / 'results.jsonl').write_text(''.join(json.dumps(row) + '\n' for row in rows))
    for kind in ('stock', 'zook'):
        values = [r['seconds'] for r in rows if r['measured'] and r['kind'] == kind]
        if values:
            print(f'{kind}: n={len(values)}, median={statistics.median(values):.6f}, min={min(values):.6f}, max={max(values):.6f}', flush=True)


if __name__ == '__main__':
    main()
