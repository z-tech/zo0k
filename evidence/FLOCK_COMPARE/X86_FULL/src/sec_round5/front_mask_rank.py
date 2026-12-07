#!/usr/bin/env python3
"""T4 (SEC_AG_MASK.md, Lemma M2): the map from the front-end coins to the additive masks of the front-end messages.

Replicates the index maps of src/zx6-comb/qe2e_fe_x86.rs (Coins::{g,zcm,gad,lcm}, zs, ls, Zc::emit, tail_with_dummy's
lincheck loop, step 8's z_sq) and zfront.rs Zc::skip_ag, for the AG profile (nmsg = 158, L = 26, L2 = 9), and checks that
the coefficient matrix (entries 0/1, independent of every challenge) is invertible over GF(2). Rank over GF(2) of a 0/1
matrix equals its rank over GF(2^128) (rank is invariant under field extension), so this is the statement used.
Run: python3 -I -B front_mask_rank.py
"""
NMSG, L, L2 = 158, 26, 9
# coin vector: g[0..158) | zcm[0..3L) | rho1 | rho2 | lcm[0..2L2) | rho_sq    (pi = rho1*rho2 is not a coin)
OFF_G, OFF_Z = 0, NMSG
OFF_R1 = OFF_Z + 3 * L
OFF_R2 = OFF_R1 + 1
OFF_LC = OFF_R2 + 1
OFF_SQ = OFF_LC + 2 * L2
N = OFF_SQ + 1

def zs(j, e):  # qe2e_fe_x86.rs fn zs: list of zcm indices whose sum is the coefficient
    if j == 1:
        return {1: [0, 1], 2: [0], 3: [1]}[e]
    return [2 + 3 * (j - 2) + (e - 1)]

def ls(j, e):  # fn ls
    return [0] if j == 1 else [1 + 2 * (j - 2) + (e - 1)]

rows = []
def row(idx):
    v = 0
    for i in idx:
        v ^= 1 << i
    rows.append(v)

for t in range(NMSG):                     # skip_ag: skip[t] = S[t] + g[t]
    row([OFF_G + t])
for j in range(1, L + 1):                 # Zc::emit: [p0 + nxt, p2 + zs(j,2), p3 + zs(j,3)]
    nxt = (zs(j + 1, 1) + zs(j + 1, 2) + zs(j + 1, 3)) if j < L else [3 * L - 1]
    row([OFF_Z + i for i in nxt])
    row([OFF_Z + i for i in zs(j, 2)])
    row([OFF_Z + i for i in zs(j, 3)])
row([OFF_R1]); row([OFF_R2])              # step 5: T = rho1 + lam a, U = rho2 + lam b
for j in range(1, L2 + 1):                # step 6: [c0 + nxt, c2 + (lcm[0] | ls(j,2))]
    nxt = (ls(j + 1, 1) + ls(j + 1, 2)) if j < L2 else [2 * L2 - 1]
    row([OFF_LC + i for i in nxt])
    row([OFF_LC + i for i in ([0] if j == 1 else ls(j, 2))])
row([OFF_SQ])                             # step 8: z_sq = rho_sq + sum mu^k h_k

def rank_gf2(rs):
    rs, r = list(rs), 0
    for bit in range(N):
        piv = next((i for i in range(r, len(rs)) if rs[i] >> bit & 1), None)
        if piv is None:
            continue
        rs[r], rs[piv] = rs[piv], rs[r]
        for i in range(len(rs)):
            if i != r and rs[i] >> bit & 1:
                rs[i] ^= rs[r]
        r += 1
    return r

msgs = len(rows)
print(f"front messages {msgs} (= front_cells 257: 158 skip + {3*L} zc + 2 + {2*L2} lc + 1 z_sq); coins {N} "
      f"(158 g + {3*L} zcm + rho1, rho2 + {2*L2} lcm + rho_sq); pi excluded")
rk = rank_gf2(rows)
print(f"GF(2) rank {rk} of {msgs} x {N}: {'INVERTIBLE' if rk == msgs == N else 'NOT INVERTIBLE'}")
# negative control: the RS-era layout used 64 g coins; dropping one g coin must lose rank
ctrl = [r & ~(1 << OFF_G) for r in rows]
print(f"negative control (g[0] removed from the coin set): rank {rank_gf2(ctrl)} (expect {msgs - 1})")
assert rk == msgs == N == 257
