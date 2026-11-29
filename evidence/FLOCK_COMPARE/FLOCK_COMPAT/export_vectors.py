"""Export actual Design Q triple witnesses for the original-Flock replay check.

No Flock implementation is reimplemented here: circuit_q.make_witness supplies
the compact witness; Rust compares reconstructed buffers to pristine Flock.
"""
from pathlib import Path
import importlib.util
import random
import struct
import sys

sys.dont_write_bytecode = True
SOURCE = Path(__file__).resolve().parents[1] / 'DESIGN_Q/prover/circuit_q.py'
spec = importlib.util.spec_from_file_location('circuit_q', SOURCE)
q = importlib.util.module_from_spec(spec)
spec.loader.exec_module(q)

def main():
    out = Path(sys.argv[1])
    rng = random.Random(0x51A7E)
    blocks = []
    for i in range(320):
        cv = [rng.getrandbits(32) for _ in range(8)]
        msg = [rng.getrandbits(32) for _ in range(16)]
        counter = rng.getrandbits(64)
        length, flags = (64, 11) if i < 256 else (rng.getrandbits(32), rng.getrandbits(32))
        if i == 0: cv, msg, counter = [0]*8, [0]*16, 0
        if i == 1: cv, msg, counter = [0xffffffff]*8, [0xffffffff]*16, 0xffffffffffffffff
        blocks.append((cv, msg, counter, length, flags))
    with out.open('wb') as f:
        f.write(b'QREPLAY1')
        f.write(struct.pack('<I', len(blocks)))
        for cv, msg, counter, length, flags in blocks:
            f.write(struct.pack('<28I', *(cv + msg + [counter & 0xffffffff, counter >> 32, length, flags])))
        for i in range(0, len(blocks), 4):
            z, _ = q.make_witness(blocks[i:i+4])
            f.write(q.bits_to_int(z).to_bytes(3*q.K//8, 'little'))
    print(f'Exported {len(blocks)} compressions in {len(blocks)//4} Design Q triples: {out}')

if __name__ == '__main__':
    main()
