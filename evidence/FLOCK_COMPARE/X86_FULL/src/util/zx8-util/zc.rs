// zc: x86 compatibility layer for the Zook (Design Q) harness on the x86 leaderboard Flock tree.
// Replaces Apple-tree-only helpers with x86-tree equivalents. No protocol change: every wrapper computes the same values.
#[allow(dead_code)]
pub mod zc {
    use flock_core::field::F128;
    use flock_core::merkle::Hash;
    use flock_core::zerocheck::{self, PaddingSpec};
    use flock_core::zerocheck::univariate_skip_optimized::Round1AbInner;
    use flock_core::challenger::Challenger;

    // Apple tree kept per-subinstance scratch arenas; the x86 tree has one global pool. Arena selection is a no-op here.
    pub fn set_thread_arena(_i: usize) -> usize { 0 }
    pub fn touch_parked() -> usize { 0 }
    pub fn take_u8(n: usize) -> Vec<u8> { let mut v = Vec::with_capacity(n); unsafe { v.set_len(n); } v }
    pub fn give_u8(_v: Vec<u8>) {}
    pub fn ranked_m(m: usize) -> bool { m == 30 || m == 32 }
    pub fn open_classes() {}
    /// T12 utilization audit: section mark (ZC_UTIL=1; see flock_core::zook_util). No effect on the proof.
    #[inline]
    pub fn um(label: &str) { flock_core::zook_util::mark(label) }
    #[inline]
    pub fn uctx(prefix: &str) { flock_core::zook_util::ctx(prefix) }

    /// Apple `precompute_round1_ab_inner_packed_padded_with_tail(.., None, None)` == x86 `precompute_round1_ab_inner_packed_padded`.
    pub fn precompute_ab(a: &[u8], b: &[u8], m: usize, k_skip: usize, padding: &PaddingSpec) -> Round1AbInner {
        zerocheck::univariate_skip_optimized::precompute_round1_ab_inner_packed_padded(a, b, m, k_skip, zerocheck::shared_urm_inv_table(), padding)
    }

    /// Apple `..._with_precomputed_ab_and_lincheck_c` only reuses the lincheck stripe as an optional C-fold buffer; the x86
    /// `..._with_precomputed_ab` computes the identical messages and claim without it.
    pub fn prove_zc<C: Challenger>(a: &[u8], b: &[u8], z: &[u8], _stripe: &[u8], m: usize, padding: &PaddingSpec, ab: Round1AbInner, ch: &mut C)
        -> (zerocheck::ZerocheckProof, zerocheck::ZerocheckClaim, zerocheck::CapturedSHatVC) {
        // C = z (identity), exactly as Flock's ranked route: the identity-C fold produces the 64-bank fold8 capture Zook's tail reads.
        let zf: &[F128] = unsafe { std::slice::from_raw_parts(z.as_ptr() as *const F128, z.len() / 16) };
        zerocheck::prove_packed_padded_capture_s_hat_v_c_with_precomputed_ab_and_identity_c(a, b, z, zf, m, padding, ab, ch)
    }

    pub fn fold_z(stripe: &[u8], m: usize, k_log: usize, useful: usize, eq: &[F128]) -> Vec<F128> {
        flock_core::lincheck::partial_fold_packed_z_fast_padded(stripe, m, k_log, useful, eq)
    }

    /// `n` cells with unspecified contents (every cell must be written before it is read). Recycled by the allocator across proofs.
    pub fn uninit_cells(n: usize) -> Vec<F128> { let mut v = Vec::with_capacity(n); unsafe { v.set_len(n); } v }
    pub fn par_zero(x: &mut [F128]) { use rayon::prelude::*; x.par_chunks_mut(1 << 14).for_each(|c| c.fill(F128::ZERO)); }
    pub fn par_copy(d: &mut [F128], s: &[F128]) { use rayon::prelude::*; assert_eq!(d.len(), s.len()); d.par_chunks_mut(1 << 14).zip(s.par_chunks(1 << 14)).for_each(|(a, b)| a.copy_from_slice(b)); }
    pub fn zeroed_cells(n: usize) -> Vec<F128> { let mut v = uninit_cells(n); par_zero(&mut v); v }
    pub struct SendPtr<T>(pub *mut T);
    unsafe impl<T> Send for SendPtr<T> {}
    unsafe impl<T> Sync for SendPtr<T> {}

    /// A logical cell array `a || b || zeros` (the level-0 message: the stacked witness body, then the pad and carried rows).
    #[derive(Clone, Copy)]
    pub struct Src<'a> { pub a: &'a [F128], pub b: &'a [F128] }
    impl<'a> Src<'a> {
        pub fn one(a: &'a [F128]) -> Self { Src { a, b: &[] } }
        #[inline]
        pub fn get(&self, e: usize) -> F128 {
            if e < self.a.len() { self.a[e] } else if e - self.a.len() < self.b.len() { self.b[e - self.a.len()] } else { F128::ZERO }
        }
        /// `d = cells [st, st + d.len())`
        #[inline]
        pub fn load(&self, d: &mut [F128], st: usize) {
            let (la, lb) = (self.a.len(), self.b.len());
            let end = st + d.len();
            if end <= la { d.copy_from_slice(&self.a[st..end]); return; }
            if st >= la + lb { d.fill(F128::ZERO); return; }
            for (i, x) in d.iter_mut().enumerate() { *x = self.get(st + i); }
        }
    }

    const IV: [u32; 8] = [0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19];

    // ---------------------------------------------------------------------------------------------------------------------------
    // HASH_GEOM (zx6-hg): 28-byte Merkle nodes (X86_FULL/HASH_GEOM.md section 2). Every node of every Zook oracle tree is
    //   leaf(row, salt)   = T28( BLAKE3-keyed non-root chunk CV of (row || salt), key K )      flags KEYED_HASH | CHUNK_START/END
    //   parent(l, r)      = T28( BLAKE3-keyed parent CV of (l || 0^4 || r || 0^4), key K )   flags KEYED_HASH | PARENT
    // K = blake3::derive_key(NODE_CONTEXT, b""); T28 keeps bytes 0..28 and the in-memory [u8; 32] node has bytes 28..32 = 0.
    // Specification: `leaf28` / `parent28` below (public blake3 hazmat API); the batched paths must agree bit for bit.
    // On the wire a node is its 28 bytes; Fiat-Shamir absorbs root28 || 0^4 (the in-memory form), an injective encoding.
    // ---------------------------------------------------------------------------------------------------------------------------
    pub const NODE_BYTES: usize = 28;
    pub const NODE_CONTEXT: &str = "zook x86 opening merkle nodes, 28-byte truncated keyed BLAKE3, v1 2026-11-30";
    pub const F_KEYED: u8 = 16;
    pub fn node_key() -> &'static [u8; 32] {
        static K: std::sync::LazyLock<[u8; 32]> = std::sync::LazyLock::new(|| blake3::derive_key(NODE_CONTEXT, b""));
        &K
    }
    pub fn node_key_words() -> &'static [u32; 8] {
        static W: std::sync::LazyLock<[u32; 8]> = std::sync::LazyLock::new(|| std::array::from_fn(|i| u32::from_le_bytes(node_key()[4 * i..4 * i + 4].try_into().unwrap())));
        &W
    }
    #[inline(always)]
    pub fn trunc(h: &mut Hash) { h[NODE_BYTES..].fill(0); }
    /// Specification of a leaf (any length up to one chunk).
    pub fn leaf28(data: &[u8]) -> Hash {
        use blake3::hazmat::HasherExt;
        assert!(!data.is_empty() && data.len() <= 1024, "leaf must be one BLAKE3 chunk");
        let mut h = blake3::Hasher::new_keyed(node_key()).update(data).finalize_non_root();
        trunc(&mut h);
        h
    }
    /// Specification of a parent: the children are 28-byte nodes stored with zero tails.
    pub fn parent28(l: &Hash, r: &Hash) -> Hash {
        debug_assert!(l[NODE_BYTES..] == [0; 4] && r[NODE_BYTES..] == [0; 4]);
        let mut h = blake3::hazmat::merge_subtrees_non_root(l, r, blake3::hazmat::Mode::KeyedHash(node_key()));
        trunc(&mut h);
        h
    }

    /// Salted-leaf BLAKE3 Merkle tree (flat layout of flock_core::merkle::merkle_tree): leaf i = chunk CV of `row_i || salt_i`
    /// (CHUNK_START on block 0, CHUNK_END on the 16-byte salt block, no ROOT), i.e. merkle::hash_leaf of the concatenation.
    /// Rows: AVX-512 16-way hash_many over the full 64-byte blocks; salt block: one short compression per leaf.
    const PERM: [usize; 16] = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8];

    /// The salt block of sixteen leaves at once: `cvs[j]` (the chaining value after the row blocks) becomes the chunk CV after the
    /// final 16-byte block `salts[16 j..16 j + 16]` (block length 16, CHUNK_END, counter 0). Sixteen-way BLAKE3 compression.
    #[cfg(target_arch = "x86_64")]
    #[inline(never)]
    fn salt16(cvs: &mut [Hash], salts: &[u8]) {
        use core::arch::x86_64::*;
        assert!(cvs.len() == 16 && salts.len() == 256);
        #[inline(always)]
        unsafe fn g(v: &mut [__m512i; 16], a: usize, b: usize, c: usize, d: usize, mx: __m512i, my: __m512i) {
            unsafe {
                v[a] = _mm512_add_epi32(_mm512_add_epi32(v[a], v[b]), mx);
                v[d] = _mm512_ror_epi32::<16>(_mm512_xor_si512(v[d], v[a]));
                v[c] = _mm512_add_epi32(v[c], v[d]);
                v[b] = _mm512_ror_epi32::<12>(_mm512_xor_si512(v[b], v[c]));
                v[a] = _mm512_add_epi32(_mm512_add_epi32(v[a], v[b]), my);
                v[d] = _mm512_ror_epi32::<8>(_mm512_xor_si512(v[d], v[a]));
                v[c] = _mm512_add_epi32(v[c], v[d]);
                v[b] = _mm512_ror_epi32::<7>(_mm512_xor_si512(v[b], v[c]));
            }
        }
        // SAFETY: AVX-512F is part of the build's target features (target-cpu=native on the benchmark host; checked by the caller's
        // cfg); the gathers and scatters stay inside `cvs` (16 x 8 words) and `salts` (16 x 4 words).
        unsafe {
            let lane = _mm512_setr_epi32(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15);
            let cvp = cvs.as_mut_ptr() as *mut u8;
            let ci = |i: i32| _mm512_add_epi32(_mm512_slli_epi32::<3>(lane), _mm512_set1_epi32(i));
            let si = |i: i32| _mm512_add_epi32(_mm512_slli_epi32::<2>(lane), _mm512_set1_epi32(i));
            let z = _mm512_setzero_si512();
            let mut m = [z; 16];
            for i in 0..4 { m[i] = _mm512_i32gather_epi32::<4>(si(i as i32), salts.as_ptr().cast()); }
            let mut v = [z; 16];
            for i in 0..8 { v[i] = _mm512_i32gather_epi32::<4>(ci(i as i32), (cvp as *const u8).cast()); }
            let cv0: [__m512i; 8] = std::array::from_fn(|i| v[i]);
            let _ = cv0;
            for i in 0..4 { v[8 + i] = _mm512_set1_epi32(IV[i] as i32); }
            v[14] = _mm512_set1_epi32(16);
            v[15] = _mm512_set1_epi32(2 | F_KEYED as i32); // CHUNK_END | KEYED_HASH
            let mut idx: [usize; 16] = std::array::from_fn(|i| i);
            for _ in 0..7 {
                g(&mut v, 0, 4, 8, 12, m[idx[0]], m[idx[1]]);
                g(&mut v, 1, 5, 9, 13, m[idx[2]], m[idx[3]]);
                g(&mut v, 2, 6, 10, 14, m[idx[4]], m[idx[5]]);
                g(&mut v, 3, 7, 11, 15, m[idx[6]], m[idx[7]]);
                g(&mut v, 0, 5, 10, 15, m[idx[8]], m[idx[9]]);
                g(&mut v, 1, 6, 11, 12, m[idx[10]], m[idx[11]]);
                g(&mut v, 2, 7, 8, 13, m[idx[12]], m[idx[13]]);
                g(&mut v, 3, 4, 9, 14, m[idx[14]], m[idx[15]]);
                idx = std::array::from_fn(|i| idx[PERM[i]]);
            }
            for i in 0..8 { _mm512_i32scatter_epi32::<4>(cvp.cast(), ci(i as i32), _mm512_xor_si512(v[i], v[i + 8])); }
        }
    }

    /// out[i] = chunk CV of `data[i*row..(i+1)*row] || salts[16i..16i+16]` (= merkle::hash_leaf of the concatenation), serial:
    /// AVX-512 16-way hash_many over the row blocks, then the 16-way salt block; a scalar tail for fewer than 16 leaves.
    pub fn leaves_serial(data: &[u8], row: usize, salts: &[u8], out: &mut [Hash]) {
        let n = out.len();
        assert!(data.len() == n * row && salts.len() == n * 16 && row % 64 == 0 && row >= 64 && row + 64 <= 1024);
        let plat = blake3::platform::Platform::detect();
        let mut i = 0;
        while i < n {
            let k = (n - i).min(16);
            let og = &mut out[i..i + k];
            {
                let ob = unsafe { std::slice::from_raw_parts_mut(og.as_mut_ptr() as *mut u8, k * 32) };
                macro_rules! go { ($nb:literal) => {{
                    let refs: [&[u8; $nb * 64]; 16] = std::array::from_fn(|j| { let j = j.min(k - 1); <&[u8; $nb * 64]>::try_from(&data[(i + j) * row..(i + j + 1) * row]).unwrap() });
                    plat.hash_many(&refs[..k], node_key_words(), 0, blake3::IncrementCounter::No, F_KEYED, 1, 0, ob);
                }}}
                match row / 64 { 1 => go!(1), 2 => go!(2), 3 => go!(3), 4 => go!(4), 5 => go!(5), 6 => go!(6), 7 => go!(7), 8 => go!(8),
                                 9 => go!(9), 10 => go!(10), 11 => go!(11), 12 => go!(12), 13 => go!(13), 14 => go!(14), 15 => go!(15), x => panic!("row blocks {x}") }
            }
            #[cfg(target_arch = "x86_64")]
            if k == 16 { salt16(og, &salts[i * 16..(i + 16) * 16]); for h in og.iter_mut() { trunc(h); } i += 16; continue; }
            for j in 0..k {
                let mut cv = [0u32; 8];
                for w in 0..8 { cv[w] = u32::from_le_bytes(og[j][4 * w..4 * w + 4].try_into().unwrap()); }
                let mut block = [0u8; 64];
                block[..16].copy_from_slice(&salts[(i + j) * 16..(i + j + 1) * 16]);
                plat.compress_in_place(&mut cv, &block, 16, 0, 2 | F_KEYED);
                for w in 0..8 { og[j][4 * w..4 * w + 4].copy_from_slice(&cv[w].to_le_bytes()); }
                trunc(&mut og[j]);
            }
            i += k;
        }
    }
    /// Parallel `leaves_serial`.
    pub fn leaves_into(data: &[u8], row: usize, salts: &[u8], out: &mut [Hash]) {
        use rayon::prelude::*;
        let n = out.len();
        assert!(data.len() == n * row && salts.len() == n * 16);
        // once per process: the 16-way path against Flock's leaf hash
        static CHECKED: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
        if n >= 16 && !CHECKED.swap(true, std::sync::atomic::Ordering::Relaxed) {
            let mut got = [[0u8; 32]; 16];
            leaves_serial(&data[..16 * row], row, &salts[..256], &mut got);
            for j in 0..16 {
                let mut buf = data[j * row..(j + 1) * row].to_vec();
                buf.extend_from_slice(&salts[j * 16..(j + 1) * 16]);
                assert!(got[j] == leaf28(&buf), "16-way salted leaf differs from the leaf28 specification at leaf {j}");
            }
        }
        out.par_chunks_mut(256).enumerate().for_each(|(c, o)| {
            let i0 = c * 256;
            leaves_serial(&data[i0 * row..(i0 + o.len()) * row], row, &salts[i0 * 16..(i0 + o.len()) * 16], o);
        });
    }

    /// Parents of a flat tree (leaves in `tree[..n]`, then each level, root last; `tree.len() == 2n - 1`), level by level, in
    /// parallel with 16-way hash_many.
    pub fn tree_fill_parents(tree: &mut [Hash], n: usize) { tree_fill_parents_from(tree, n, 0) }

    /// T9c: up to 16 parents `o[j] = parent28(i[2j], i[2j+1])` with one 16-way hash_many; the pair references live on the stack
    /// (the incumbent collected them into a `Vec` per batch: one heap allocation per 16 parents).
    #[inline]
    pub fn parents16(i: &[Hash], o: &mut [Hash]) {
        let k = o.len();
        debug_assert!(k >= 1 && k <= 16 && i.len() == 2 * k);
        let plat = blake3::platform::Platform::detect();
        // SAFETY: two adjacent [u8; 32] are 64 contiguous bytes; indices are clamped to k - 1 (only the first k refs are used)
        let refs: [&[u8; 64]; 16] = std::array::from_fn(|j| { let j = j.min(k - 1); unsafe { &*(i[2 * j..2 * j + 2].as_ptr() as *const [u8; 64]) } });
        let mut buf = [0u8; 16 * 32];
        plat.hash_many(&refs[..k], node_key_words(), 0, blake3::IncrementCounter::No, 4 | F_KEYED, 0, 0, &mut buf[..k * 32]);
        for j in 0..k { o[j][..NODE_BYTES].copy_from_slice(&buf[j * 32..j * 32 + NODE_BYTES]); o[j][NODE_BYTES..].fill(0); }
    }
    /// Offset of level `k` (0 = leaves) in a flat tree of `n` leaves.
    #[inline]
    pub fn level_off(n: usize, k: usize) -> usize { (0..k).map(|j| n >> j).sum() }
    /// T9c: parents `[first, first + count)` of level `k >= 1` of the flat tree at `tree` (`n` leaves), serial, from level `k - 1`.
    /// SAFETY: the caller guarantees exclusive access to the written nodes and that the read children are written and published.
    pub unsafe fn parents_range(tree: *mut Hash, n: usize, k: usize, first: usize, count: usize) {
        let (ro, wo) = (level_off(n, k - 1), level_off(n, k));
        let read = unsafe { std::slice::from_raw_parts(tree.add(ro + 2 * first), 2 * count) };
        let write = unsafe { std::slice::from_raw_parts_mut(tree.add(wo + first), count) };
        for (o, i) in write.chunks_mut(16).zip(read.chunks(32)) { parents16(i, o); }
    }
    /// T9c: parents of every level above `k0` (levels `k0 + 1 ..`), given levels `0..=k0` already written (k0 = 0: the leaves).
    pub fn tree_fill_parents_from(tree: &mut [Hash], n: usize, k0: usize) {
        use rayon::prelude::*;
        assert!(n.is_power_of_two() && tree.len() == 2 * n - 1 && (n >> k0) >= 1);
        static CHECKED: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
        let check = (n >> k0) >= 2 && !CHECKED.swap(true, std::sync::atomic::Ordering::Relaxed);
        let (mut start, mut len) = (level_off(n, k0), n >> k0);
        while len > 1 {
            let (read, rest) = tree[start..].split_at_mut(len);
            let write = &mut rest[..len / 2];
            if len >= 2048 { write.par_chunks_mut(16).zip(read.par_chunks(32)).with_min_len(64).for_each(|(o, i)| parents16(i, o)); }
            else { for (o, i) in write.chunks_mut(16).zip(read.chunks(32)) { parents16(i, o); } }
            if check { for j in 0..(len / 2).min(64) { assert!(tree[start + len + j] == parent28(&tree[start + 2 * j], &tree[start + 2 * j + 1]), "batched parent differs from parent28 at node {j}"); } }
            start += len;
            len /= 2;
        }
    }

    /// T12 (opening trees only; the level-0 commitment keeps `HotTree`): parents by subtrees. One task per group of 2^10
    /// leaves builds the group's levels 1..=10 serially (its nodes stay in that core's cache), then the few top levels run
    /// serially: one parallel region instead of one per level. Same parent function and layout as `tree_fill_parents`.
    /// `ZC_TREE_SUB=0`: level by level.
    pub fn tree_fill_parents_sub(tree: &mut [Hash], n: usize) {
        use rayon::prelude::*;
        const G: usize = 10;
        static ON: std::sync::LazyLock<bool> = std::sync::LazyLock::new(|| std::env::var("ZC_TREE_SUB").map(|v| v != "0").unwrap_or(true));
        if !*ON || n < (1 << (G + 3)) { return tree_fill_parents(tree, n); }
        assert!(n.is_power_of_two() && tree.len() == 2 * n - 1);
        let p = SendPtr(tree.as_mut_ptr());
        let p = &p;
        // SAFETY: group `g` reads its own 2^G leaves and writes only the parents above them (disjoint between groups)
        (0..n >> G).into_par_iter().for_each(|g| for k in 1..=G { unsafe { parents_range(p.0, n, k, (g << G) >> k, (1 << G) >> k); } });
        tree_fill_parents_from(tree, n, G);
    }

    /// T9c: lower subtrees built while their leaf hashes are hot. Leaves arrive in aligned batches of at most `1 << G1` (any
    /// order, any thread); the batch completing a group of `2^G1` leaves builds that group's levels 1..=G1, and the group
    /// completing `2^(G2-G1)` such groups builds levels G1+1..=G2. `finish` builds the remaining levels (serial or parallel).
    pub struct HotTree { pub ptr: SendPtr<Hash>, pub n: usize, c1: Vec<std::sync::atomic::AtomicU32>, c2: Vec<std::sync::atomic::AtomicU32> }
    pub const HOT_G1: usize = 8;
    pub const HOT_G2: usize = 12;
    impl HotTree {
        pub fn new(tree: &mut [Hash], n: usize) -> Self {
            assert!(n.is_power_of_two() && tree.len() == 2 * n - 1 && n >= 1 << HOT_G2);
            let z = |m: usize| (0..m).map(|_| std::sync::atomic::AtomicU32::new(0)).collect::<Vec<_>>();
            HotTree { ptr: SendPtr(tree.as_mut_ptr()), n, c1: z(n >> HOT_G1), c2: z(n >> HOT_G2) }
        }
        /// Call after leaves `[r0, r0 + nr)` are written (nr divides 2^G1, r0 aligned to nr).
        pub fn leaves_done(&self, r0: usize, nr: usize) {
            use std::sync::atomic::Ordering::AcqRel;
            debug_assert!(nr >= 1 && (1usize << HOT_G1) % nr == 0 && r0 % nr == 0);
            let g = r0 >> HOT_G1;
            if self.c1[g].fetch_add(nr as u32, AcqRel) + nr as u32 != 1 << HOT_G1 { return; }
            // SAFETY: this thread alone completed group g (the counter's release sequence publishes every leaf of the group);
            // levels 1..=G1 of the group are written only here
            for k in 1..=HOT_G1 { unsafe { parents_range(self.ptr.0, self.n, k, (g << HOT_G1) >> k, (1 << HOT_G1) >> k); } }
            let g2 = r0 >> HOT_G2;
            if self.c2[g2].fetch_add(1, AcqRel) + 1 != 1 << (HOT_G2 - HOT_G1) { return; }
            for k in HOT_G1 + 1..=HOT_G2 { unsafe { parents_range(self.ptr.0, self.n, k, (g2 << HOT_G2) >> k, (1 << HOT_G2) >> k); } }
        }
        /// Levels above G2 (after every leaf batch has been reported, i.e. after the parallel transform returned).
        pub fn finish(self, tree: &mut [Hash]) {
            use std::sync::atomic::Ordering::Acquire;
            assert!(tree.as_mut_ptr() == self.ptr.0 && self.c2.iter().all(|c| c.load(Acquire) == 1 << (HOT_G2 - HOT_G1)), "HotTree: a leaf group is incomplete");
            tree_fill_parents_from(tree, self.n, HOT_G2);
        }
    }
    /// A flat tree buffer of `2n - 1` hashes with unspecified contents (the caller writes the leaves, then `tree_fill_parents`).
    pub fn tree_buf(n: usize) -> Vec<Hash> { let mut t: Vec<Hash> = Vec::with_capacity(2 * n - 1); unsafe { t.set_len(2 * n - 1); } t }
    pub fn tree_from_leaves(leaves: Vec<Hash>) -> Vec<Hash> {
        let n = leaves.len();
        let mut tree = tree_buf(n);
        tree[..n].copy_from_slice(&leaves);
        tree_fill_parents(&mut tree, n);
        tree
    }

    pub fn merkle_tree_leafn(data: &[u8], n: usize, salts: Option<&[u8]>) -> Vec<Hash> {
        let salts = salts.expect("salted only");
        assert!(n.is_power_of_two() && data.len() % n == 0);
        let mut tree = tree_buf(n);
        leaves_into(data, data.len() / n, salts, &mut tree[..n]);
        tree_fill_parents(&mut tree, n);
        tree
    }

    pub fn merkle_multi_proof_sorted(tree: &[Hash], n: usize, pos: &[usize]) -> Vec<Hash> {
        if pos.is_empty() { return Vec::new(); }
        flock_core::merkle::merkle_multi_proof(tree, n, pos)
    }

    #[inline(always)]
    fn bfly(lo: &mut [F128], hi: &mut [F128], t: F128) {
        // AVX-512 VPCLMULQDQ row-pair butterfly of the x86 tree (u += v t; v += u), exposed in the Zook tree copy only
        flock_core::ntt::AdditiveNttF128::zook_butterfly(lo, hi, t)
    }

    /// Layers `l..stop` on one block (absolute block index `abs` at layer `l`), depth-first, serial.
    fn block_dfs(ntt: &flock_core::ntt::AdditiveNttF128, blk: &mut [F128], lanes: usize, l: usize, stop: usize, abs: usize) {
        if l >= stop { return; }
        let half = blk.len() / 2;
        let t = ntt.twiddle(l, abs);
        { let (lo, hi) = blk.split_at_mut(half); bfly(lo, hi, t); }
        let (a, b) = blk.split_at_mut(half);
        block_dfs(ntt, a, lanes, l + 1, stop, 2 * abs);
        block_dfs(ntt, b, lanes, l + 1, stop, 2 * abs + 1);
    }

    /// Apple-tree `forward_transform_interleaved_block_range`: layers `start..stop` of the interleaved transform of `data`
    /// (log_d = log2(data.len()/lanes)) on the absolute layer-`start` blocks `[b0, b1)`; absolute twiddles.
    pub fn ntt_range(ntt: &flock_core::ntt::AdditiveNttF128, data: &mut [F128], lanes: usize, start: usize, stop: usize, b0: usize, b1: usize, _odd_tail: usize) {
        if std::env::var_os("ZC_OLD_NTT").is_none() {
            let log_d = (data.len() / lanes).trailing_zeros() as usize;
            let top = (1usize << (log_d - start)) * lanes;
            return ntt_fused(ntt, &mut data[b0 * top..b1 * top], lanes, log_d, start, stop, b0, None);
        }
        use rayon::prelude::*;
        let log_d = (data.len() / lanes).trailing_zeros() as usize;
        let top = (1usize << (log_d - start)) * lanes;
        let region = &mut data[b0 * top..b1 * top];
        let mut l = start;
        while l < stop {
            let bs = (1usize << (log_d - l)) * lanes; // elements per block at layer l
            let abs_first = b0 << (l - start);
            let nblocks = region.len() / bs;
            if bs * 16 <= (1 << 20) && nblocks >= 32 {
                region.par_chunks_mut(bs).enumerate().for_each(|(j, blk)| block_dfs(ntt, blk, lanes, l, stop, abs_first + j));
                return;
            }
            region.par_chunks_mut(bs).enumerate().for_each(|(j, blk)| {
                let t = ntt.twiddle(l, abs_first + j);
                let (lo, hi) = blk.split_at_mut(bs / 2);
                lo.par_chunks_mut(8192).zip(hi.par_chunks_mut(8192)).for_each(|(a, b)| bfly(a, b, t));
            });
            l += 1;
        }
    }

    /// Apple-tree `forward_transform_interleaved_deep_subtree_pairs(sub, lanes, s, s, dim, b)`: layers `s..dim` of block `b`.
    pub fn ntt_subtree(ntt: &flock_core::ntt::AdditiveNttF128, sub: &mut [F128], lanes: usize, s: usize, _n_top: usize, dim: usize, b: usize) {
        if std::env::var_os("ZC_OLD_NTT").is_none() { return ntt_fused(ntt, sub, lanes, dim, s, dim, b, None); }
        use rayon::prelude::*;
        // treat `sub` as layer-s block b: run layers on it with absolute block indices
        let mut l = s;
        while l < dim {
            let bs = (1usize << (dim - l)) * lanes;
            let abs_first = b << (l - s);
            let nblocks = sub.len() / bs;
            if bs * 16 <= (1 << 20) && nblocks >= 32 {
                sub.par_chunks_mut(bs).enumerate().for_each(|(j, blk)| block_dfs(ntt, blk, lanes, l, dim, abs_first + j));
                return;
            }
            sub.par_chunks_mut(bs).enumerate().for_each(|(j, blk)| {
                let t = ntt.twiddle(l, abs_first + j);
                let (lo, hi) = blk.split_at_mut(bs / 2);
                lo.par_chunks_mut(8192).zip(hi.par_chunks_mut(8192)).for_each(|(a, b)| bfly(a, b, t));
            });
            l += 1;
        }
    }

    /// One fused pass: layers `l..l+nl` on every layer-`l` block of `region` (block abs index = abs_first + j), working on
    /// cache-sized strips. With `src`, the block contents are first loaded from `src` (same offsets; zero past its end).
    fn fused_pass(ntt: &flock_core::ntt::AdditiveNttF128, region: &mut [F128], lanes: usize, log_d: usize, l: usize, nl: usize,
                  abs_first: usize, src: Option<Src>) {
        use rayon::prelude::*;
        let bs = (1usize << (log_d - l)) * lanes;
        let nblocks = region.len() / bs;
        let s_n = 1usize << nl;
        let strip = bs / s_n;
        let c = strip.min(64 * lanes);
        let per = strip / c;
        let base = region.as_mut_ptr() as usize;
        // twiddles per block: tw[b][t][sb]
        let tws: Vec<Vec<F128>> = (0..nblocks).map(|b| {
            let mut v = Vec::with_capacity(s_n);
            for t in 0..nl { for sb in 0..(1usize << t) { v.push(ntt.twiddle(l + t, ((abs_first + b) << t) + sb)); } }
            v
        }).collect();
        (0..nblocks * per).into_par_iter().for_each(|task| {
            let (b, o) = (task / per, (task % per) * c);
            let blk = base as *mut F128;
            let strip_at = |j: usize| -> &mut [F128] { unsafe { std::slice::from_raw_parts_mut(blk.add(b * bs + j * strip + o), c) } };
            if let Some(src) = src {
                for j in 0..s_n {
                    let st = b * bs + j * strip + o;
                    src.load(strip_at(j), st);
                }
            }
            let tw = &tws[b];
            let mut ti = 0;
            for t in 0..nl {
                let span = s_n >> t;
                let half = span >> 1;
                for sb in 0..(1usize << t) {
                    let w = tw[ti]; ti += 1;
                    for j in 0..half {
                        let lo = strip_at(sb * span + j);
                        let hi = strip_at(sb * span + j + half);
                        bfly(lo, hi, w);
                    }
                }
            }
        });
    }

    /// The 15 twiddles of a fused four-layer step at (layer `l`, absolute block `abs`), in the x86 tree's kernel order.
    fn tw15(ntt: &flock_core::ntt::AdditiveNttF128, l: usize, abs: usize) -> [F128; 15] {
        let mut tw = [F128::ZERO; 15];
        tw[0] = ntt.twiddle(l, abs);
        for s in 0..2 { tw[1 + s] = ntt.twiddle(l + 1, 2 * abs + s); }
        for s in 0..4 { tw[3 + s] = ntt.twiddle(l + 2, 4 * abs + s); }
        for s in 0..8 { tw[7 + s] = ntt.twiddle(l + 3, 8 * abs + s); }
        tw
    }

    /// Layers `l..stop` on one cache-resident block (absolute index `abs` at layer `l`), depth-first, serial: fused four-layer
    /// steps of the x86 tree's row kernel (single layers first while the count is not a multiple of four).
    fn dfs4(ntt: &flock_core::ntt::AdditiveNttF128, blk: &mut [F128], lanes: usize, l: usize, stop: usize, abs: usize) {
        let rem = stop - l;
        if rem == 0 { return; }
        if rem % 4 != 0 {
            let half = blk.len() / 2;
            let t = ntt.twiddle(l, abs);
            let (a, b) = blk.split_at_mut(half);
            bfly(a, b, t);
            dfs4(ntt, a, lanes, l + 1, stop, 2 * abs);
            dfs4(ntt, b, lanes, l + 1, stop, 2 * abs + 1);
            return;
        }
        let six = blk.len() / lanes / 16;
        let tw = tw15(ntt, l, abs);
        // SAFETY: the block holds 16 * six rows of `lanes` cells; rows 0..six of every sixteenth are inside it.
        unsafe { flock_core::ntt::AdditiveNttF128::zook_fused4_range(blk.as_mut_ptr(), &tw, six, lanes, 0, six); }
        if rem > 4 { let sub = blk.len() / 16; for (s, c) in blk.chunks_mut(sub).enumerate() { dfs4(ntt, c, lanes, l + 4, stop, 16 * abs + s); } }
    }

    /// One pass over memory: layers `l..l+4` on every layer-`l` block of `region` with the fused four-layer row kernel (each row
    /// group = 16 rows at a stride of one sixteenth of the block), in parallel over (block, row range). With `src`, the rows are
    /// first loaded from `src` (same offsets; zero past its end), so the load and the four layers share the pass.
    fn pass4(ntt: &flock_core::ntt::AdditiveNttF128, region: &mut [F128], lanes: usize, log_d: usize, l: usize, abs_first: usize, src: Option<Src>) {
        pass4x(ntt, region, lanes, log_d, l, abs_first, src, false)
    }
    /// `pass4`; with `per_block`, every block is loaded from the start of `src` (the same coefficients in every block).
    #[allow(clippy::too_many_arguments)]
    pub fn pass4x(ntt: &flock_core::ntt::AdditiveNttF128, region: &mut [F128], lanes: usize, log_d: usize, l: usize, abs_first: usize, src: Option<Src>, per_block: bool) {
        use rayon::prelude::*;
        let rows = 1usize << (log_d - l);
        let bs = rows * lanes;
        let nblocks = region.len() / bs;
        let six = rows / 16;
        let chunk = six.min(32);
        let per = six / chunk;
        let base = region.as_mut_ptr() as usize;
        let tws: Vec<[F128; 15]> = (0..nblocks).map(|b| tw15(ntt, l, abs_first + b)).collect();
        static HINT: std::sync::LazyLock<u8> = std::sync::LazyLock::new(|| std::env::var("ZC_NTT_HINT").ok().and_then(|s| s.parse().ok()).unwrap_or(0));
        let hint = *HINT;
        (0..nblocks * per).into_par_iter().for_each(|task| {
            let (b, r0) = (task / per, (task % per) * chunk);
            let blk = unsafe { (base as *mut F128).add(b * bs) };
            if let Some(src) = src {
                for i in 0..16 {
                    let st = if per_block { 0 } else { b * bs } + (i * six + r0) * lanes;
                    let c = chunk * lanes;
                    // SAFETY: rows [i * six + r0, i * six + r0 + chunk) of block b are owned by this task
                    let d = unsafe { std::slice::from_raw_parts_mut(blk.add((i * six + r0) * lanes), c) };
                    src.load(d, st);
                }
            }
            // SAFETY: row groups r0..r0+chunk of block b are owned by this task
            unsafe { flock_core::ntt::AdditiveNttF128::zook_fused4_range_h(blk, &tws[b], six, lanes, r0, r0 + chunk, hint); }
        });
    }

    /// Two four-layer steps on 256-row strips whose working set fits in
    /// private cache. The first step pairs across the sixteen children;
    /// the second completes four layers inside each child before eviction.
    fn pass8(ntt: &flock_core::ntt::AdditiveNttF128, region: &mut [F128], lanes: usize, log_d: usize, l: usize, abs_first: usize, src: Option<Src>) {
        use rayon::prelude::*;
        let rows = 1usize << (log_d - l);
        assert!(rows >= 256);
        let bs = rows * lanes;
        let nblocks = region.len() / bs;
        assert_eq!(region.len(), nblocks * bs);
        let span = rows / 256;
        // At 32 lanes, four offsets touch 512 KiB. Allow smaller/larger
        // tiles for a same-binary cache sensitivity check.
        static TILE_ROWS: std::sync::LazyLock<usize> = std::sync::LazyLock::new(||
            std::env::var("ZC_PASS8_ROWS").ok().and_then(|s| s.parse::<usize>().ok())
                .filter(|&n| n.is_power_of_two() && n <= 64).unwrap_or(4));
        let chunk = span.min(*TILE_ROWS);
        let per = span / chunk;
        let base = region.as_mut_ptr() as usize;
        let tws: Vec<[[F128; 15]; 17]> = (0..nblocks).map(|b| {
            let abs = abs_first + b;
            std::array::from_fn(|i| if i == 0 { tw15(ntt, l, abs) } else { tw15(ntt, l + 4, 16 * abs + i - 1) })
        }).collect();
        (0..nblocks * per).into_par_iter().for_each(|task| {
            let (b, r0) = (task / per, (task % per) * chunk);
            let blk = unsafe { (base as *mut F128).add(b * bs) };
            if let Some(src) = src {
                for i in 0..256 {
                    let st = b * bs + (i * span + r0) * lanes;
                    // SAFETY: task owns these offsets in each row span.
                    let d = unsafe { std::slice::from_raw_parts_mut(blk.add((i * span + r0) * lanes), chunk * lanes) };
                    src.load(d, st);
                }
            }
            // SAFETY: all rows in this tile are initialized by the prior
            // pass or source load; different tasks own disjoint offsets.
            unsafe { flock_core::ntt::AdditiveNttF128::zook_fused8_range(blk, &tws[b], span, lanes, r0, r0 + chunk); }
        });
    }

    /// Blocks at most this large are finished depth-first in cache.
    static DFS_BYTES: std::sync::LazyLock<usize> = std::sync::LazyLock::new(|| {
        let bytes: usize = std::env::var("ZC_DFS_BYTES").ok().and_then(|s| s.parse().ok()).unwrap_or(2 << 20);
        assert!(bytes >= 8192 && bytes.is_power_of_two(), "ZC_DFS_BYTES must be a power of two >= 8192");
        bytes
    });

    /// Layers `start..stop` of the interleaved transform (full transform dimension `log_d`) on `region`, which holds whole
    /// layer-`start` blocks with absolute indices `abs_first..`. Lead layers (count mod 4) by a strip pass, then fused four-layer
    /// passes over memory while blocks are large, then depth-first fused steps per block once a block fits in cache.
    /// `src`: initial contents (zero past its end), loaded inside the first pass.
    pub fn ntt_fused(ntt: &flock_core::ntt::AdditiveNttF128, region: &mut [F128], lanes: usize, log_d: usize, start: usize, stop: usize,
                     abs_first: usize, src: Option<Src>) {
        ntt_fused_post(ntt, region, lanes, log_d, start, stop, abs_first, src, None)
    }
    /// `ntt_fused` with a hook: `post(cell offset in region, finished block)` runs on every cache-resident block right after its
    /// last layer (the block is still in cache: the level-0 commitment hashes its Merkle leaves there).
    #[allow(clippy::too_many_arguments)]
    pub fn ntt_fused_post(ntt: &flock_core::ntt::AdditiveNttF128, region: &mut [F128], lanes: usize, log_d: usize, start: usize, stop: usize,
                     abs_first: usize, mut src: Option<Src>, post: Option<&(dyn Fn(usize, &[F128]) + Sync)>) {
        use rayon::prelude::*;
        let mut l = start;
        let lead = (stop - start) % 4;
        if lead > 0 { fused_pass(ntt, region, lanes, log_d, l, lead, abs_first, src.take()); l += lead; }
        while l < stop {
            let bs = (1usize << (log_d - l)) * lanes;
            let abs = abs_first << (l - start);
            if src.is_none() && bs * 16 <= *DFS_BYTES {
                region.par_chunks_mut(bs).enumerate().for_each(|(j, blk)| { dfs4(ntt, blk, lanes, l, stop, abs + j); if let Some(p) = post { p(j * bs, blk); } });
                return;
            }
            static PASS8: std::sync::LazyLock<bool> = std::sync::LazyLock::new(|| std::env::var_os("ZC_PASS8").as_deref() == Some(std::ffi::OsStr::new("1")));
            if *PASS8 && stop - l >= 8 && (stop - l > 8 || post.is_none()) {
                pass8(ntt, region, lanes, log_d, l, abs, src.take());
                l += 8;
            } else {
                pass4(ntt, region, lanes, log_d, l, abs, src.take());
                l += 4;
            }
        }
        assert!(post.is_none(), "post hook needs a depth-first stage");
        if let Some(src) = src {
            // no layers requested: plain load
            src.load(region, 0);
        }
    }

    // -----------------------------------------------------------------------------------------------------------------------------
    // Two-pass level-0 commitment (x86). Pass 1 applies the top layers on groups of witness blocks that are closed under them, in
    // cache, and publishes every row once with non-temporal stores; pass 2 finishes each block depth-first and hashes its leaves
    // while they are in the first-level cache. Same codeword and trees as `ntt_fused_post` (checked by the fixed-vector mode).
    // -----------------------------------------------------------------------------------------------------------------------------
    /// 64-byte aligned per-thread staging of `n` cells (contents unspecified).
    pub fn with_stage<R>(slot: usize, n: usize, f: impl FnOnce(&mut [F128]) -> R) -> R {
        use std::cell::RefCell;
        thread_local! { static ST: RefCell<[Vec<F128>; 4]> = const { RefCell::new([Vec::new(), Vec::new(), Vec::new(), Vec::new()]) }; }
        let mut v = ST.with(|c| std::mem::take(&mut c.borrow_mut()[slot]));
        if v.len() < n + 4 { v = Vec::with_capacity(n + 4); unsafe { v.set_len(n + 4); } for x in v.iter_mut() { *x = F128::ZERO; } }
        let off = v.as_ptr().align_offset(64);
        assert!(off < 4);
        let r = f(&mut v[off..off + n]);
        ST.with(|c| c.borrow_mut()[slot] = v);
        r
    }
    /// `n` cells from `src` to `dst`, non-temporal when `dst` is 64-byte aligned (n a multiple of 4).
    #[inline(always)]
    pub unsafe fn nt_cells(src: *const F128, dst: *mut F128, n: usize) {
        unsafe {
            #[cfg(target_arch = "x86_64")]
            if (dst as usize) % 64 == 0 {
                use core::arch::x86_64::*;
                let mut i = 0;
                while i < n { _mm512_stream_si512(dst.add(i).cast(), _mm512_loadu_si512(src.add(i).cast())); i += 4; }
                return;
            }
            std::ptr::copy_nonoverlapping(src, dst, n);
        }
    }
    #[inline(always)]
    pub fn sfence() { #[cfg(target_arch = "x86_64")] unsafe { core::arch::x86_64::_mm_sfence(); } }

    /// Cells of one witness block as level-0 rows: 4 rows of 32 lanes.
    pub const BLK: usize = 128;
    /// Pass 1 geometry: the level-0 message has 2^18 rows per quarter (4 per witness block, 2^16 blocks per quarter); a group is
    /// the 2^sb blocks of every quarter at a stride of 2^(16 - sb) blocks, which is closed under layers 1..=2+sb.
    pub struct P1 { pub sb: usize, pub lanes: usize, t11: F128, s2: F128, s3: F128, s23: F128 }
    impl P1 {
        pub fn new(ntt: &flock_core::ntt::AdditiveNttF128, sb: usize, lanes: usize, log_d: usize) -> Self {
            assert!(log_d == 21 && lanes == 32 && (4..=7).contains(&sb));
            assert!(ntt.twiddle(1, 0) == F128::ZERO, "layer-1 twiddle of block 0 is zero");
            let s2 = F128::ONE + ntt.twiddle(2, 1);
            let s3 = F128::ONE + ntt.twiddle(3, 3);
            P1 { sb, lanes, t11: ntt.twiddle(1, 1), s2, s3, s23: s2 * s3 }
        }
        #[inline] pub fn slots(&self) -> usize { 1 << self.sb }
        #[inline] pub fn groups(&self) -> usize { 1 << (16 - self.sb) }
        /// staging cells of the upper half (four quarters) and of the committed lower sixteenth
        #[inline] pub fn u_cells(&self) -> usize { 4 * self.slots() * BLK }
        #[inline] pub fn l_cells(&self) -> usize { self.slots() / 2 * BLK }
        /// first layer of pass 2
        #[inline] pub fn next_layer(&self) -> usize { 3 + self.sb }
        /// Group `g` from the stacked body `z` (quarter j at block offset j * 2^16): u = [Q0 | Q1 | Q2 | unspecified] by slot.
        pub fn load_mem(&self, g: usize, z: &[F128], u: &mut [F128]) {
            let (ns, stride) = (self.slots(), self.groups());
            assert!(u.len() == self.u_cells() && z.len() == (3 << 16) * BLK);
            for i in 0..ns {
                let t = g + i * stride;
                for q in 0..3 { u[(q * ns + i) * BLK..][..BLK].copy_from_slice(&z[((q << 16) + t) * BLK..][..BLK]); }
            }
        }
        /// Layers 1..=2+sb of the upper half and of the committed lower sixteenth for a loaded group (`u` = [Q0 | Q1 | Q2 | -];
        /// `tail`: the first rows of the fourth quarter, zero beyond), then the rows are published to `data` (ambient buffer of
        /// 2^21 rows) with non-temporal stores.
        /// SAFETY: `data` is the ambient buffer; group `g` owns rows {slot base + 4g + r, r < 4} of sixteenths 7..15.
        pub unsafe fn finish(&self, ntt: &flock_core::ntt::AdditiveNttF128, g: usize, u: &mut [F128], l: &mut [F128], tail: &[F128], data: *mut F128) {
            use flock_core::ntt::AdditiveNttF128 as N;
            let (ns, lanes) = (self.slots(), self.lanes);
            let h = ns / 2;
            assert!(u.len() == self.u_cells() && l.len() == self.l_cells());
            // the fourth quarter's rows of this group: slot 0 only (rows 4g..4g+4), and only while 4g is inside the tail
            let t0 = 4 * g * lanes;
            let tl: &[F128] = if t0 < tail.len() { &tail[t0..(t0 + BLK).min(tail.len())] } else { &[] };
            static MODE: std::sync::LazyLock<u8> = std::sync::LazyLock::new(|| std::env::var("ZC_P1_MODE").ok().and_then(|s| s.parse().ok()).unwrap_or(1));
            if *MODE == 9 { return; } // diagnostics: generator only (the proof is not valid)
            {
                // lower half: layer-1 twiddle 0, so layer-2 block 1 is [Q0 + Q2 | Q1 + Q3]; layer-3 block 3 is its
                // lo + (1 + t2) hi, and the committed sixteenth 7 is that block's lo + (1 + t3) hi after layer 3.
                // The fourth staging quarter is free until the upper half starts: it holds (Q0 + Q2) of the high slots.
                let (q012, q3) = u.split_at_mut(3 * ns * BLK);
                let (q0, q1, q2) = (&q012[..ns * BLK], &q012[ns * BLK..2 * ns * BLK], &q012[2 * ns * BLK..]);
                let x = &mut q3[..h * BLK];
                for k in 0..h * BLK { l[k] = q0[k] + q2[k]; x[k] = q0[h * BLK + k] + q2[h * BLK + k]; }
                N::zook_add_scaled(l, &q1[..h * BLK], self.s2);
                if !tl.is_empty() { N::zook_add_scaled(&mut l[..tl.len()], tl, self.s2); }
                N::zook_add_scaled(l, x, self.s3);
                N::zook_add_scaled(l, &q1[h * BLK..], self.s23);
            }
            dfs4(ntt, l, lanes, 4, 3 + self.sb, 7);
            if *MODE == 1 {
                // upper half (layer-1 block 1) with the fourth quarter (zero outside the tail) in place: whole fused steps
                let q3 = &mut u[3 * ns * BLK..];
                q3.fill(F128::ZERO);
                q3[..tl.len()].copy_from_slice(tl);
                dfs4(ntt, u, lanes, 1, 3 + self.sb, 1);
            } else {
                // upper half (layer-1 block 1): layer 1 pairs (Q0, Q2) and (Q1, Q3); Q3 is zero outside the tail
                let (lo, hi) = u.split_at_mut(2 * ns * BLK);
                {
                    let (q0, q1) = lo.split_at_mut(ns * BLK);
                    let (q2, q3) = hi.split_at_mut(ns * BLK);
                    bfly(q0, q2, self.t11);
                    if tl.is_empty() { q3.copy_from_slice(q1); }
                    else {
                        q3.fill(F128::ZERO);
                        q3[..tl.len()].copy_from_slice(tl);
                        bfly(q1, q3, self.t11);
                    }
                }
                dfs4(ntt, lo, lanes, 2, 3 + self.sb, 2);
                dfs4(ntt, hi, lanes, 2, 3 + self.sb, 3);
            }
            let step = 1usize << (18 - self.sb); // rows between consecutive slots
            unsafe {
                for q in 0..4 { for i in 0..ns {
                    let row = (1usize << 20) + (q << 18) + i * step + 4 * g;
                    nt_cells(u.as_ptr().add((q * ns + i) * BLK), data.add(row * lanes), BLK);
                } }
                for i in 0..h {
                    let row = (7usize << 17) + i * step + 4 * g;
                    nt_cells(l.as_ptr().add(i * BLK), data.add(row * lanes), BLK);
                }
            }
        }
    }
    /// Pass 1 from the stacked witness in memory (the witness generator runs the same `finish` on its staging when it is fused).
    pub fn p1_from_memory(ntt: &flock_core::ntt::AdditiveNttF128, p1: &P1, z: &[F128], tail: &[F128], data: &mut [F128]) {
        use rayon::prelude::*;
        assert!(data.len() == (1usize << 21) * p1.lanes);
        let dp = SendPtr(data.as_mut_ptr());
        let dp = &dp;
        (0..p1.groups()).into_par_iter().with_min_len(2).for_each(|g| {
            with_stage(0, p1.u_cells(), |u| with_stage(1, p1.l_cells(), |l| {
                p1.load_mem(g, z, u);
                // SAFETY: groups own disjoint rows of `data`
                unsafe { p1.finish(ntt, g, u, l, tail, dp.0); }
            }));
            sfence();
        });
    }

    /// As `dfs4`; `post(cell offset of the block in the region, block)` runs on every block right after its last layer (blocks
    /// of 16 rows when the layer count from `l` is a multiple of four at that depth). Sub-blocks of `par` cells are offered to
    /// idle workers.
    #[allow(clippy::too_many_arguments)]
    pub fn dfs4_post(ntt: &flock_core::ntt::AdditiveNttF128, blk: &mut [F128], lanes: usize, l: usize, stop: usize, abs: usize, off: usize, par: usize,
                 post: &(dyn Fn(usize, &[F128]) + Sync)) {
        use rayon::prelude::*;
        let rem = stop - l;
        if rem == 0 { post(off, blk); return; }
        if rem % 4 != 0 {
            let half = blk.len() / 2;
            let t = ntt.twiddle(l, abs);
            let (a, b) = blk.split_at_mut(half);
            bfly(a, b, t);
            if half == par { rayon::join(|| dfs4_post(ntt, a, lanes, l + 1, stop, 2 * abs, off, par, post), || dfs4_post(ntt, b, lanes, l + 1, stop, 2 * abs + 1, off + half, par, post)); }
            else { dfs4_post(ntt, a, lanes, l + 1, stop, 2 * abs, off, par, post); dfs4_post(ntt, b, lanes, l + 1, stop, 2 * abs + 1, off + half, par, post); }
            return;
        }
        let six = blk.len() / lanes / 16;
        let tw = tw15(ntt, l, abs);
        // the first step of a block reads rows that pass 1 published non-temporally (not in any cache): software prefetch of
        // the next row group (ZC_P2_HINT: 0 none, 1 T0, 2 T1)
        static HINT: std::sync::LazyLock<u8> = std::sync::LazyLock::new(|| std::env::var("ZC_P2_HINT").ok().and_then(|s| s.parse().ok()).unwrap_or(0));
        let hint = if blk.len() * 16 >= (1 << 20) { *HINT } else { 0 };
        // SAFETY: the block holds 16 * six rows of `lanes` cells
        unsafe { flock_core::ntt::AdditiveNttF128::zook_fused4_range_h(blk.as_mut_ptr(), &tw, six, lanes, 0, six, hint); }
        if rem == 4 { post(off, blk); return; }
        let sub = blk.len() / 16;
        if sub == par { blk.par_chunks_mut(sub).enumerate().for_each(|(s, c)| dfs4_post(ntt, c, lanes, l + 4, stop, 16 * abs + s, off + s * sub, par, post)); }
        else { for (s, c) in blk.chunks_mut(sub).enumerate() { dfs4_post(ntt, c, lanes, l + 4, stop, 16 * abs + s, off + s * sub, par, post); } }
    }
    /// Pass 2: layers `l0..log_d` on every layer-`l0` block of `region` (absolute indices `abs_first..`), each block depth-first.
    #[allow(clippy::too_many_arguments)]
    pub fn p2(ntt: &flock_core::ntt::AdditiveNttF128, region: &mut [F128], lanes: usize, log_d: usize, l0: usize, abs_first: usize, par: usize,
              post: &(dyn Fn(usize, &[F128]) + Sync)) {
        use rayon::prelude::*;
        let bs = (1usize << (log_d - l0)) * lanes;
        assert!(region.len() % bs == 0);
        region.par_chunks_mut(bs).enumerate().for_each(|(j, blk)| dfs4_post(ntt, blk, lanes, l0, log_d, abs_first + j, j * bs, par, post));
    }

    /// Level-0 lower quarter shortcut: rows [3q, 4q) (q = 2^(log_d-3)) after layer 1 on layer-1 block 0 and layer 2 on
    /// layer-2 block 1, computed directly from the coefficient array `msg` (rows past its end are zero).
    pub fn l0_lower_block3(ntt: &flock_core::ntt::AdditiveNttF128, data: &mut [F128], msg: Src, lanes: usize, log_d: usize) {
        use rayon::prelude::*;
        let q = 1usize << (log_d - 3);
        let t1 = ntt.twiddle(1, 0);
        let t2 = ntt.twiddle(2, 1);
        static VEC: std::sync::LazyLock<bool> = std::sync::LazyLock::new(|| std::env::var("ZC_LOWER_VEC").map(|v| v == "1").unwrap_or(false));
        if *VEC && t1 == F128::ZERO && msg.a.len() == 3 * q * lanes && msg.b.len() <= q * lanes {
            // With t1=0, the scalar formula is x0+x2+(1+t2)*(x1+x3).
            // Three full body quarters and only a short pad/coin tail are read.
            let width = q * lanes;
            let scale = F128::ONE + t2;
            data[3 * width..4 * width].par_chunks_mut(16384).enumerate().for_each(|(ci, out)| {
                let st = ci * 16384;
                let len = out.len();
                let (x0, x1, x2) = (&msg.a[st..st+len], &msg.a[width+st..width+st+len], &msg.a[2*width+st..2*width+st+len]);
                for i in 0..len { out[i] = x0[i] + x2[i]; }
                flock_core::ntt::AdditiveNttF128::zook_add_scaled(out, x1, scale);
                if st < msg.b.len() {
                    let take = len.min(msg.b.len() - st);
                    flock_core::ntt::AdditiveNttF128::zook_add_scaled(&mut out[..take], &msg.b[st..st+take], scale);
                }
            });
            return;
        }
        let get = |e: usize| -> F128 { msg.get(e) };
        data[3 * q * lanes..4 * q * lanes].par_chunks_mut(64 * lanes).enumerate().for_each(|(ci, out)| {
            let e0 = ci * 64 * lanes;
            for (k, o) in out.iter_mut().enumerate() {
                let e = e0 + k;
                let (x0, x1, x2, x3) = (get(e), get(e + q * lanes), get(e + 2 * q * lanes), get(e + 3 * q * lanes));
                let v0 = x2 + x0 + x2 * t1;
                let v1 = x3 + x1 + x3 * t1;
                let u = v0 + v1 * t2;
                *o = v1 + u;
            }
        });
    }
}
