#!/usr/bin/env python3
"""KS5/6/7 arithmetic with current pipeline UD profile. No benchmarks.

This retains the prior unproved ledger/serializer model, changing only the
front-end formula from PROTOCOL_Q.md section 7 and its carried row count.
It is not a packed-protocol, HVZK, Fiat-Shamir, or implementation proof.
Run: python3 -I -B skip_model.py > output.json
"""
from pathlib import Path
import json

base = Path(__file__).with_name('base_model.py').read_text().split('\nbaseline =')[0]
model = {}
exec(compile(base, 'base_model.py', 'exec'), model)
Level, W2 = model['Level'], model['W2']
profiles = []
for ks in [5, 6, 7]:
    ml_rounds = 32 - ks
    coins = 2**ks + 3 * ml_rounds + 3 + 18
    carried = (coins + 31) // 32
    levels = [
        Level(5, 786432, carried, 320, 320, 1179648, 786432 + carried + 320),
        Level(4, 49152, 21, 112, 112, 262144, 49285),
        Level(4, 3072, 9, 114, 114, 16384, 3195),
        Level(4, 192, 8, 111, 111, 2048, 367),
    ]
    model['FRONT'] = ((ml_rounds - 7) + (2**(ks + 1) - 1) + 3 * ml_rounds
                      + 16 + 2 + 1 + 1 + 18 + 1 + 127 + 2)
    model['FRONT_CELLS'] = coins
    result = model['record']('KS' + str(ks), levels, W2(265, 2048, 102))
    result.update(ks=ks, vh=7-ks, multilinear_rounds=ml_rounds, lincheck_rounds=9,
                  front_coins=coins, front_cells=coins,
                  front_error_numerator=model['FRONT'],
                  naive_inverse_table_bytes=(2**ks // 8) * 256 * 2**ks,
                  collapsed_single_table_bytes=256 * 2**ks,
                  two_image_collapsed_table_bytes=2 * 256 * 2**ks,
                  initial_full_field_table_cells_per_AB=2**(32-ks))
    profiles.append(result)
print(json.dumps(dict(status='unproved sizing model; no performance measured',
                      pow_bits_per_query_round=19, profiles=profiles), indent=2))
