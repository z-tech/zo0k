# Adds one diagnostic line (printed only under FLOCK_ZC_TIMING) to the leader-based tree's zero-check driver: which
# packed-row layout arrived and which round-two / rounds 3-5 readers therefore run. No effect on the proof.
import sys
p = sys.argv[1]
s = open(p).read()
anchor = "    // zx9-lead diagnostic (Round 7 leader port"
assert s.count(anchor) == 1
add = '''    if zc_timing {
        eprintln!(
            "[zc-timing] zx11-lead route: packed rows {}; round two and rounds 3-5 readers: {}; live quarters {}",
            if octa_blocks.is_some() { "octa-major" } else { "canonical" },
            if octa_blocks.is_some() && !octa_r2_canon { "octa (leader kernels)" } else { "canonical-row (control kernels)" },
            crate::ZOOK_LIVE_QUARTERS.load(core::sync::atomic::Ordering::Relaxed),
        );
    }
'''
open(p, "w").write(s.replace(anchor, add + anchor))
