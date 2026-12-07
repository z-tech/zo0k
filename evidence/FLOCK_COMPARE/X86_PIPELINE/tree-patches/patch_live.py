import sys, re
root = sys.argv[1]
def sub(path, pairs):
    p = root + "/" + path
    s = open(p).read()
    for old, new, cnt in pairs:
        assert s.count(old) == cnt, (path, old[:70], s.count(old))
        s = s.replace(old, new)
    open(p, "w").write(s)

# lib.rs: the live-quarter setting
p = root + "/crates/flock-core/src/lib.rs"
s = open(p).read()
assert "ZOOK_LIVE_QUARTERS" not in s
s += '''
/// Zook x86 port: number of live quarters of the outer (block) index at the stacked m = 32 shape (4: all). With 3, the big
/// zero-check passes (round one's AB accumulation and identity-C fold, round two's sweep, the rounds 3+4+5 pass) skip the last
/// quarter, for which the caller guarantees: A and z are zero, B is the same in every chunk. Their contributions to every
/// message are zero (every term has a factor from A or z); the rounds 3+4+5 pass computes one chunk of the quarter and
/// replicates its folded output, so all later rounds see the tables they would have seen.
pub static ZOOK_LIVE_QUARTERS: core::sync::atomic::AtomicUsize = core::sync::atomic::AtomicUsize::new(4);
/// The live prefix of `n` outer chunks (`n` when all quarters are live or `m != 32`).
#[inline]
pub fn zook_live(n: usize, m: usize) -> usize {
    let q = ZOOK_LIVE_QUARTERS.load(core::sync::atomic::Ordering::Relaxed);
    if q >= 4 || m != 32 || n % 4 != 0 { n } else { n / 4 * q }
}
'''
open(p, "w").write(s)

# (a) round-one AB bands
sub("crates/flock-core/src/zerocheck/univariate_skip_optimized.rs", [
("""                let x_hi = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                if x_hi >= hi_size {
                    break;
                }
                band(state.get_or_insert_with(WorkerStateAbOnly::new), x_hi);""",
"""                let x_hi = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                if x_hi >= hi_live {
                    break;
                }
                band(state.get_or_insert_with(WorkerStateAbOnly::new), x_hi);""", 1),
("""        (0..hi_size)
            .into_par_iter()
            .fold(WorkerStateAbOnly::new, |mut state, x_hi| {
                band(&mut state, x_hi);
                state
            })""",
"""        (0..hi_live)
            .into_par_iter()
            .fold(WorkerStateAbOnly::new, |mut state, x_hi| {
                band(&mut state, x_hi);
                state
            })""", 1),
("""    let ab1_layout = if ab_inner.ab1_hole_layout { 33 } else { ab1_probe_layout() };
    let ab_inner_bytes = ab_inner.as_bytes();
""",
"""    let ab1_layout = if ab_inner.ab1_hole_layout { 33 } else { ab1_probe_layout() };
    let ab_inner_bytes = ab_inner.as_bytes();
    // Zook: bands of the zero quarter are not read (their A is zero, so is their projection).
    let hi_live = crate::zook_live(hi_size, m);
    assert!(hi_live == hi_size || (!tc_bands && !tc2), "live-quarter skip needs the plain band layout");
""", 1),
])

# (b) identity-C fold: tiles of the zero quarter
sub("crates/flock-core/src/lincheck.rs", [
("""    let n_stripes = n_outer / 8;
    let n_tiles = n_stripes.div_ceil(DIRECT_FOLD_TILE_STRIPES);
    let p = rayon::current_num_threads().max(1);
    let tiles_per_worker = n_tiles.div_ceil(p);
    let n_workers = n_tiles.div_ceil(tiles_per_worker);
    let useful_chunks = useful_bits.div_ceil(128);
    // Dynamic tile claiming: workers grab `TILE_GRAB` tiles at a time from a""",
"""    let n_stripes = n_outer / 8;
    let n_tiles = n_stripes.div_ceil(DIRECT_FOLD_TILE_STRIPES);
    // Zook: the ranked identity-C fold of the stacked instance does not read the tiles of the zero quarter.
    let n_tiles = if ranked_one_rows && source_stride.is_none() && n_stripes % DIRECT_FOLD_TILE_STRIPES == 0 { crate::zook_live(n_tiles, m) } else { n_tiles };
    let p = rayon::current_num_threads().max(1);
    let tiles_per_worker = n_tiles.div_ceil(p);
    let n_workers = n_tiles.div_ceil(tiles_per_worker);
    let useful_chunks = useful_bits.div_ceil(128);
    // Dynamic tile claiming: workers grab `TILE_GRAB` tiles at a time from a""", 1),
])

# (c) round two
sub("crates/flock-core/src/zerocheck/multilinear.rs", [
("""    let r2_vec = r2_vec_sums_enabled() && r4_fast;
    crate::rstrace::ev("r2:par0", hi_size as u32);
""",
"""    let r2_vec = r2_vec_sums_enabled() && r4_fast;
    // Zook: chunks of the zero quarter contribute zero to every sum of this sweep (A is zero there).
    let hi_live = crate::zook_live(hi_size, m);
    crate::rstrace::ev("r2:par0", hi_size as u32);
""", 1),
("""                crate::flat_par::map_reduce_idle(hi_size, leaf, id, op, || {
                    early_d = Some(round2_canonical_window_deltas(table, mlv_challenges, rows));""",
"""                crate::flat_par::map_reduce_idle(hi_live, leaf, id, op, || {
                    early_d = Some(round2_canonical_window_deltas(table, mlv_challenges, rows));""", 1),
("""            } else {
                crate::flat_par::map_reduce(hi_size, leaf, id, op)
            }
        } else {
            (0..hi_size).into_par_iter().map(leaf).reduce(id, op)
        };
    crate::rstrace::ev("r2:par1", 0);""",
"""            } else {
                crate::flat_par::map_reduce(hi_live, leaf, id, op)
            }
        } else {
            (0..hi_live).into_par_iter().map(leaf).reduce(id, op)
        };
    crate::rstrace::ev("r2:par1", 0);""", 1),
])

# (d) rounds 3+4+5 from the packed witness: one chunk of the quarter, replicated
sub("crates/flock-core/src/zerocheck/multilinear/three_var.rs", [
("""    let b_len = b_out.len() / chunk_out * chunk_b;
    let b_out = &mut b_out[..b_len];
    let a_len = a_out.len() / chunk_out * chunk_a;
    let a_out = &mut a_out[..a_len];
    let (sum1_even, sum_inf_even, agg, la7_acc) =
        if crate::flat_par::enabled() && rayon::current_thread_index().is_some() {
            super::flat_chunks2(a_out, chunk_a, b_out, chunk_b, leaf, id, op)
        } else {
            a_out
                .par_chunks_mut(chunk_a)
                .zip(b_out.par_chunks_mut(chunk_b))
                .enumerate()
                .map(leaf)
                .reduce(id, op)
        };
""",
"""    let b_len = b_out.len() / chunk_out * chunk_b;
    let b_out = &mut b_out[..b_len];
    let a_len = a_out.len() / chunk_out * chunk_a;
    let a_out = &mut a_out[..a_len];
    // Zook: of the zero quarter only its first chunk is computed (A zero, B the same in every chunk, so every chunk of the
    // quarter folds to the same output and adds zero to the sums); its output is replicated below.
    let hi_live = crate::zook_live(hi_size, m);
    let n_run = if hi_live < hi_size { hi_live + 1 } else { hi_size };
    let (a_out, a_rest) = a_out.split_at_mut(n_run * chunk_a);
    let (b_out, b_rest) = b_out.split_at_mut(n_run * chunk_b);
    let (sum1_even, sum_inf_even, agg, la7_acc) =
        if crate::flat_par::enabled() && rayon::current_thread_index().is_some() {
            super::flat_chunks2(a_out, chunk_a, b_out, chunk_b, leaf, id, op)
        } else {
            a_out
                .par_chunks_mut(chunk_a)
                .zip(b_out.par_chunks_mut(chunk_b))
                .enumerate()
                .map(leaf)
                .reduce(id, op)
        };
    if hi_live < hi_size {
        #[cfg(target_arch = "x86_64")]
        unsafe { core::arch::x86_64::_mm_sfence(); }
        let a_rep = &a_out[hi_live * chunk_a..];
        let b_rep = &b_out[hi_live * chunk_b..];
        rayon::join(
            || a_rest.par_chunks_mut(chunk_a).for_each(|c| c.copy_from_slice(a_rep)),
            || b_rest.par_chunks_mut(chunk_b).for_each(|c| c.copy_from_slice(b_rep)),
        );
    }
""", 1),
])
print("patched")
