// REGEN screen (X86_FULL track 4, ~/zx6-regen). Included into qe2e_x86.rs; mode `regen-screen [reps]`.
// Measures, at the prover's thread count, on the ranked shape (2^16 triples, 3 live sub-instances, 2^25-cell stacked buffers):
//   read_ab / read_a   : parallel XOR-reduce of the stored live packed arms (what a regenerating pass would no longer read)
//   gen_full           : the incumbent generator (z, a, b with NT copy-out; no pass-1 fusion) for reference
//   regen<M>           : blockwise regeneration into thread-local staging, streams M (zab / ab / a), closed input source and slice
//   ag_stored          : the incumbent AG kernel over the stored live arms (the round-one AB arm)
//   ag_regen_ab/_a     : the same weighted sum with a, b (or only a) regenerated per 8-triple tile and consumed from cache
// Each AG variant's 158 outputs are compared with ag_stored (F128 sums are exact, so order does not matter).
mod regen_screen {
    use super::*;
    use flock_prover::seed_pipe::BlockSource;
    use rayon::prelude::*;
    const W: usize = q4::W;
    const ST: usize = q4::regen8::STAGE;
    fn tile(src: BlockSource<'_>, i0: usize) -> [Compression; 32] {
        let pad: Compression = ([0; 8], [0; 16], 0, 0, 0);
        std::array::from_fn(|i| src.with_block(4 * i0 + i, &pad, |x| *x))
    }
    fn xr(x: &[u64]) -> u64 { x.par_chunks(1 << 15).map(|c| c.iter().fold(0u64, |a, &y| a ^ y)).reduce(|| 0, |a, b| a ^ b) }
    /// Regenerate every tile; the consumer XORs every enabled staging word (a cache-resident read of the tile).
    fn regen<const M: u8>(src: BlockSource<'_>, n: usize) -> u64 {
        (0..n / 8).into_par_iter().fold(|| (vec![0u64; 3 * ST], 0u64), |(mut s, mut acc), g| {
            let v = tile(src, g * 8);
            let (sz, rest) = s.split_at_mut(ST); let (sa, sb) = rest.split_at_mut(ST);
            unsafe { q4::regen8::oct::<M>(&v, sz.as_mut_ptr(), sa.as_mut_ptr(), sb.as_mut_ptr()); }
            for (bit, st) in [(1u8, &*sz), (2, &*sa), (4, &*sb)] { if M & bit != 0 { acc ^= st.iter().fold(0u64, |a, &y| a ^ y); } }
            (s, acc)
        }).map(|x| x.1).reduce(|| 0, |a, b| a ^ b)
    }
    /// Checks that regen<M> equals the stored witness for every live block; returns mismatching blocks.
    fn check<const M: u8>(src: BlockSource<'_>, n: usize, z: &[u64], a: &[u64], b: &[u64]) -> usize {
        (0..n / 8).into_par_iter().map_init(|| vec![0u64; 3 * ST], |s, g| {
            let v = tile(src, g * 8);
            let (sz, rest) = s.split_at_mut(ST); let (sa, sb) = rest.split_at_mut(ST);
            unsafe { q4::regen8::oct::<M>(&v, sz.as_mut_ptr(), sa.as_mut_ptr(), sb.as_mut_ptr()); }
            let mut bad = 0;
            for l in 0..8 { for j in 0..3 {
                let (so, go) = ((3 * l + j) * W, (j * n + g * 8 + l) * W);
                for (bit, st, gl) in [(1u8, &*sz, z), (2, &*sa, a), (4, &*sb, b)] {
                    if M & bit != 0 && st[so..so + W] != gl[go..go + W] { bad += 1; }
                }
            } }
            bad
        }).sum()
    }
    /// AG weighted suffix sum with regenerated a (and b, unless `bs` gives the stored b).
    fn ag_regen<const M: u8>(src: BlockSource<'_>, n: usize, w: &[F128], bs: Option<&[u64]>) -> Vec<F128> {
        let k = ag_kernel::kconst();
        (0..n / 8).into_par_iter().fold(|| (vec![0u64; 3 * ST], vec![F128::ZERO; ag_kernel::NS]), |(mut s, mut acc), g| {
            let v = tile(src, g * 8);
            let (sz, rest) = s.split_at_mut(ST); let (sa, sb) = rest.split_at_mut(ST);
            unsafe { q4::regen8::oct::<M>(&v, sz.as_mut_ptr(), sa.as_mut_ptr(), sb.as_mut_ptr()); }
            let mut vv = [F128::ZERO; ag_kernel::NS];
            for l in 0..8 { for j in 0..3 {
                let blk = j * n + g * 8 + l;
                let so = (3 * l + j) * W;
                for h in 0..2 {
                    let gi = 2 * blk + h;
                    let aa = &sa[so + 128 * h..so + 128 * h + 128];
                    let bb = match bs { Some(x) => &x[gi * 128..gi * 128 + 128], None => &sb[so + 128 * h..so + 128 * h + 128] };
                    ag_kernel::group_v(k, aa, bb, &mut vv);
                    flock_core::ntt::AdditiveNttF128::zook_add_scaled(&mut acc, &vv, w[gi]);
                }
            } }
            (s, acc)
        }).map(|x| x.1).reduce(|| vec![F128::ZERO; ag_kernel::NS], |mut x, y| { for i in 0..x.len() { x[i] = F128 { lo: x[i].lo ^ y[i].lo, hi: x[i].hi ^ y[i].hi }; } x })
    }
    fn stats(v: &mut Vec<f64>) -> (f64, f64) { v.sort_by(f64::total_cmp); (v[v.len() / 2] * 1e3, v[0] * 1e3) }
    pub fn run(reps: usize) -> bool {
        let n = 1usize << LG;
        let cells1 = 1usize << 23;
        let src = BlockSource::closed(LG as u32 + 2, 0x5EED_0000_1234_5678);
        let mat = src.to_vec();
        let sl = BlockSource::Slice(&mat);
        let mut z = flock_core::scratch::take_f128(4 * cells1);
        let mut a = flock_core::scratch::take_f128(4 * cells1);
        let mut b = flock_core::scratch::take_f128(4 * cells1);
        flock_core::in_pool(|| q4::generate_stacked_fast_source(src, &mut z, &mut a, &mut b, None, None, true));
        let live = 3 * cells1 * 2; // live u64 words per arm
        // raw views (screen only; no view is used while the generator rewrites the buffers)
        let (zp, ap, bp) = (z.as_mut_ptr() as usize, a.as_mut_ptr() as usize, b.as_mut_ptr() as usize);
        let v64 = |p: usize| -> &'static [u64] { unsafe { std::slice::from_raw_parts(p as *const u64, live) } };
        let vf = |p: usize| -> &'static mut [F128] { unsafe { std::slice::from_raw_parts_mut(p as *mut F128, 4 * cells1) } };
        let (zw, aw, bw) = (v64(zp), v64(ap), v64(bp));
        println!("threads {} live words per arm {} ({} MiB)", flock_core::in_pool(rayon::current_num_threads), live, live * 8 >> 20);
        // correctness of the masked generator against the stored witness
        let c7 = flock_core::in_pool(|| check::<7>(src, n, zw, aw, bw));
        let c6 = flock_core::in_pool(|| check::<6>(src, n, zw, aw, bw));
        let c2 = flock_core::in_pool(|| check::<2>(src, n, zw, aw, bw));
        println!("check regen8 vs stored (mismatching blocks): zab {c7} ab {c6} a {c2}");
        // AG weights: deterministic pseudo-random group weights (3 << 17 live groups)
        let mut x = 0x9E37_79B9_7F4A_7C15u64;
        let mut nx = || { x = x.wrapping_add(0x9E3779B97F4A7C15); let mut t = x; t = (t ^ (t >> 30)).wrapping_mul(0xBF58476D1CE4E5B9); t = (t ^ (t >> 27)).wrapping_mul(0x94D049BB133111EB); t ^ (t >> 31) };
        let w: Vec<F128> = (0..3 << 17).map(|_| F128 { lo: nx(), hi: nx() }).collect();
        let ref_s = flock_core::in_pool(|| ag_kernel::ag_suffix(aw, bw, &w));
        let r6 = flock_core::in_pool(|| ag_regen::<6>(src, n, &w, None));
        let r2 = flock_core::in_pool(|| ag_regen::<2>(src, n, &w, Some(bw)));
        let ok = c7 == 0 && c6 == 0 && c2 == 0 && r6 == ref_s && r2 == ref_s;
        println!("check AG regen == AG stored: ab {} a-only {}", r6 == ref_s, r2 == ref_s);
        let names = ["read_ab", "read_a", "gen_full", "regen_zab_closed", "regen_ab_closed", "regen_a_closed", "regen_ab_slice", "ag_stored", "ag_regen_ab", "ag_regen_a"];
        let mut t: Vec<Vec<f64>> = vec![Vec::new(); names.len()];
        let mut sink = 0u64;
        for rep in 0..reps + 2 {
            for i in 0..names.len() {
                let t0 = Instant::now();
                match i {
                    0 => { sink ^= flock_core::in_pool(|| xr(aw) ^ xr(bw)); }
                    1 => { sink ^= flock_core::in_pool(|| xr(aw)); }
                    2 => { flock_core::in_pool(|| q4::generate_stacked_fast_source(src, vf(zp), vf(ap), vf(bp), None, None, true)); }
                    3 => { sink ^= flock_core::in_pool(|| regen::<7>(src, n)); }
                    4 => { sink ^= flock_core::in_pool(|| regen::<6>(src, n)); }
                    5 => { sink ^= flock_core::in_pool(|| regen::<2>(src, n)); }
                    6 => { sink ^= flock_core::in_pool(|| regen::<6>(sl, n)); }
                    7 => { sink ^= flock_core::in_pool(|| ag_kernel::ag_suffix(aw, bw, &w))[0].lo; }
                    8 => { sink ^= flock_core::in_pool(|| ag_regen::<6>(src, n, &w, None))[0].lo; }
                    _ => { sink ^= flock_core::in_pool(|| ag_regen::<2>(src, n, &w, Some(bw)))[0].lo; }
                }
                if rep >= 2 { t[i].push(t0.elapsed().as_secs_f64()); }
            }
        }
        for i in 0..names.len() { let (m, lo) = stats(&mut t[i]); println!("TIME {:<18} median {:7.2} ms  min {:7.2} ms  (n={})", names[i], m, lo, reps); }
        println!("sink {sink:x}");
        ok
    }
}
