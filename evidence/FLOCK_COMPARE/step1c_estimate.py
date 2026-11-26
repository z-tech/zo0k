"""STEP 1c (3): T44/T88 estimates re-based on the Apple-silicon tree (Layr-Labs/flock-challenge @ 13f9c4b2). ESTIMATES.
Flock-Apple phases are MEASURED (raw/b_1t_secure.txt via step1c_parse.py, Secure profile, 1 thread, no GPU, M1 Pro).
Bizook rows apply the ratios MEASURED against the x86-track tree in STEP1B/PROTO (zero-check 0.708/0.854, commit 0.874, bytes 0.688,
lines 21/32) to the Apple-tree components, and the PROTO/STEP1B counted rows for the open side. Packed Bizook, tight layout, zero-column
commitment, masked-C opening: UNPROVED.  Run: python3 -B evidence/FLOCK_COMPARE/step1c_estimate.py
"""
# Flock-Apple Secure, 1 thread, medians of 7 (raw/b_1t_secure.txt): seconds
A = dict(witness=0.131, commit=0.860, ab=0.358, zc=0.553, lc=0.119, open=0.097)
FLOCK_TOTAL_MIN = {"Secure": 2.076, "Fast": 2.120}       # fastest single-thread run, pooled (raw/a18_*, raw/b_1t_*)
FLOCK_TOTAL_MED = {"Secure": 2.114, "Fast": 2.360}       # median of the stable 7-run session (raw/b_1t_*)
print("# step1c_estimate.py (ESTIMATES; packed Bizook UNPROVED)\n")
print("Flock Apple tree phases [M]:", A, "sum %.3f" % sum(A.values()))
for k in FLOCK_TOTAL_MIN:
    print("threshold 0.80x Flock %s: fastest-run %.3f s, stable-session median %.3f s" % (k, 0.8 * FLOCK_TOTAL_MIN[k], 0.8 * FLOCK_TOTAL_MED[k]))
# measured ratios carried over from the x86-track tree
R_ZC, R_ZC_PROD, R_COMMIT, R_BYTES, R_LINES = 0.708, 0.854, 1.177 / 1.346, 0.688, 21 / 32
GEN_SCALAR = 0.234                                   # PROTO ck1, own scalar generator (z, a, b, c), 2^18 blocks [M]
OPEN_BIZOOK = {"T44": 0.218 + 0.044 + 0.170 + 0.110 + 0.017, "T88": 0.218 + 0.044 + 0.172 + 0.055 + 0.009}   # STEP1B counted rows
R_OPEN_APPLE = 0.097 / (0.316 + 0.205)               # Apple Flock open / x86 Flock (combine + recursive), measured both
COMMIT_T88 = 0.97                                    # T88 commit / T44 commit (STEP1 rows)
def total(tag, wit, ab, zc, lc, openv):
    commit = A["commit"] * R_COMMIT * (COMMIT_T88 if tag == "T88" else 1.0)
    return dict(witness=wit, ab=ab, commit=commit, zc=zc, lc=lc, open=openv)
sc = {}
for tag in ("T44", "T88"):
    o = OPEN_BIZOOK[tag]
    sc[tag] = {
      "central (own scalar generator, AB arm skips dead lines, zc 0.708, open at generic units)": total(tag, GEN_SCALAR, A["ab"] * R_LINES, A["zc"] * R_ZC, A["lc"] * R_BYTES, o),
      "optimistic (NEON generator x0.688, open at Apple-tree efficiency x0.186)": total(tag, A["witness"] * R_BYTES, A["ab"] * R_LINES, A["zc"] * R_ZC, A["lc"] * R_BYTES, o * R_OPEN_APPLE),
      "pessimistic (AB arm as shipped, zc 0.854, lincheck unchanged, open generic)": total(tag, GEN_SCALAR, A["ab"], A["zc"] * R_ZC_PROD, A["lc"], o),
      "mixed (NEON generator, AB lines, zc 0.708, open generic)": total(tag, A["witness"] * R_BYTES, A["ab"] * R_LINES, A["zc"] * R_ZC, A["lc"] * R_BYTES, o),
    }
for tag, d in sc.items():
    print("\n## %s" % tag)
    for name, r in d.items():
        t = sum(r.values())
        print("  %-92s %.3f s | vs Flock-Apple Secure %.3f (fastest) / %.3f (median) | vs Fast %.3f / %.3f" % (
            name, t, t / FLOCK_TOTAL_MIN["Secure"], t / FLOCK_TOTAL_MED["Secure"], t / FLOCK_TOTAL_MIN["Fast"], t / FLOCK_TOTAL_MED["Fast"]))
        print("      " + ", ".join("%s %.3f" % (k, v) for k, v in r.items()))
print("\n## Flock (Apple tree) re-arithmetized with the same tight circuit, own 2^25-cell commitment [E]")
for lab, w, ab, zc in (("NEON generator x0.688, AB lines 21/32, zc 0.708", A["witness"] * R_BYTES, A["ab"] * R_LINES, A["zc"] * R_ZC), ("zc 0.708 only", A["witness"], A["ab"], A["zc"] * R_ZC)):
    t = w + ab + A["commit"] + zc + A["lc"] * R_BYTES + A["open"]
    print("  %-52s %.3f s = %.3f of Flock-Apple Secure (fastest 2.076)" % (lab, t, t / 2.076))
