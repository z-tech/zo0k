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
    // T11 (X86_FULL/COMMIT_EFF.md): in-situ measurement of the level-0 commitment's pass 2. Everything here is off by default.
    //   ZC_P2_PROF=1   per-thread TSC accounting of pass 2 by sub-step (valid proofs; one `P2PROF` line per proof)
    //   ZC_P2_MODE=n   timing stubs that produce INVALID proofs: 1 transform only (no leaf/parent hashing), 2 hashing only (no
    //                  butterflies), 3 first fused step only, 4 everything except the first fused step, 5 load+store sweep of
    //                  every block instead of the first step and nothing else (memory floor of one read+write sweep)
    //   ZC_PERF_CTL=p  `perf stat --control fifo:p.ctl,p.ack` window (ZC_PERF_WIN = p2 | wit | commit | prove)
    // ---------------------------------------------------------------------------------------------------------------------------
    pub mod prof {
        use std::cell::Cell;
        pub const NCAT: usize = 8;
        pub const NAMES: [&str; NCAT] = ["step1", "step2", "step3", "leaves", "parents", "wait", "aux6", "aux7"];
        thread_local! { static ACC: Cell<[u64; NCAT]> = const { Cell::new([0; NCAT]) }; }
        #[inline(always)]
        pub fn on() -> bool {
            static ON: std::sync::LazyLock<bool> = std::sync::LazyLock::new(|| std::env::var("ZC_P2_PROF").map(|v| v != "0").unwrap_or(false));
            *ON
        }
        #[inline(always)]
        pub fn tsc() -> u64 { #[cfg(target_arch = "x86_64")] unsafe { core::arch::x86_64::_rdtsc() } #[cfg(not(target_arch = "x86_64"))] { 0 } }
        #[inline(always)]
        pub fn t0() -> u64 { if on() { tsc() } else { 0 } }
        #[inline(always)]
        pub fn add(cat: usize, t0: u64) { if on() { let d = tsc().wrapping_sub(t0); ACC.with(|c| { let mut a = c.get(); a[cat] += d; c.set(a); }); } }
        /// Per-worker accumulators of the global pool (index = rayon worker = pinned logical CPU), reset to zero.
        pub fn take_all() -> Vec<[u64; NCAT]> { rayon::broadcast(|_| ACC.with(|c| c.replace([0; NCAT]))) }
        /// Size class of a fused step by the bytes of its block: 0 (>= 1 MiB), 1 (>= 64 KiB), 2 (smaller).
        #[inline(always)]
        pub fn class(cells: usize) -> usize { if cells * 16 >= (1 << 20) { 0 } else if cells * 16 >= (64 << 10) { 1 } else { 2 } }
    }
    /// ZC_P2_MODE (see above). 0 = the real pass.
    #[inline(always)]
    pub fn p2_mode() -> u8 {
        static M: std::sync::LazyLock<u8> = std::sync::LazyLock::new(|| std::env::var("ZC_P2_MODE").ok().and_then(|s| s.parse().ok()).unwrap_or(0));
        *M
    }
    pub mod perfctl {
        use std::io::{Read, Write};
        pub struct Ctl { ctl: std::fs::File, ack: std::fs::File, pub win: String }
        pub fn get() -> Option<&'static Ctl> {
            static C: std::sync::LazyLock<Option<Ctl>> = std::sync::LazyLock::new(|| {
                let p = std::env::var("ZC_PERF_CTL").ok()?;
                let ctl = std::fs::OpenOptions::new().write(true).open(format!("{p}.ctl")).expect("perf control fifo");
                let ack = std::fs::OpenOptions::new().read(true).open(format!("{p}.ack")).expect("perf ack fifo");
                Some(Ctl { ctl, ack, win: std::env::var("ZC_PERF_WIN").unwrap_or_else(|_| "p2".into()) })
            });
            C.as_ref()
        }
        impl Ctl {
            /// Send `enable` or `disable` and wait for perf's acknowledgement ("ack\n\0").
            pub fn cmd(&self, c: &str) {
                (&self.ctl).write_all(format!("{c}\n").as_bytes()).expect("perf ctl write");
                let mut b = [0u8; 5];
                (&self.ack).read_exact(&mut b).expect("perf ack read");
            }
        }
        /// `enable`/`disable` when the selected window is `win`.
        pub fn window(win: &str, on: bool) { if let Some(c) = get() { if c.win == win { c.cmd(if on { "enable" } else { "disable" }); } } }
    }

    // ---------------------------------------------------------------------------------------------------------------------------
    // HASH_GEOM (zx6-hg): 28-byte Merkle nodes (X86_FULL/HASH_GEOM.md section 2). Every node of every Zook oracle tree is
    //   leaf(row, salt)   = T28( BLAKE3-keyed non-root chunk CV of (row || salt), key K )      flags KEYED_HASH | CHUNK_START/END
    //   parent(l, r)      = T28( BLAKE3-keyed parent CV of (l || 0^4 || r || 0^4), key K )   flags KEYED_HASH | PARENT
    // K = blake3::derive_key(NODE_CONTEXT, b""); T28 keeps bytes 0..28 and the in-memory [u8; 32] node has bytes 28..32 = 0.
    // Specification: `leaf28` / `parent28` below (public blake3 hazmat API); the batched paths must agree bit for bit.
    // On the wire a node is its 28 bytes; Fiat-Shamir absorbs root28 || 0^4 (the in-memory form), an injective encoding.
    // ---------------------------------------------------------------------------------------------------------------------------
    pub const NODE_BYTES: usize = 28;
    /// T11 (COMMIT_EFF.md section 5), PROTOCOL switch fixed at compile time. false: leaf = T28(keyed chunk CV of row || salt)
    /// under K (zx6-comb / zx7-small). true: the salt is not hashed as a final block; it is XORed into the first 16 bytes of the
    /// key, which is the chaining value of the leaf's first compression:
    ///   leaf(row, salt) = T28( BLAKE3-keyed non-root chunk CV of row, key K xor (salt || 0^16) )
    /// One compression less per leaf whose row is a multiple of 64 bytes (level 0: 8 instead of 9). Parents are unchanged.
    pub const SALT_IV: bool = false;
    pub const NODE_CONTEXT: &str = if SALT_IV { "zook x86 opening merkle nodes, 28-byte truncated keyed BLAKE3, salt in the leaf's initial chaining value, v2 2026-11-30" }
        else { "zook x86 opening merkle nodes, 28-byte truncated keyed BLAKE3, v1 2026-11-30" };
    pub const F_KEYED: u8 = 16;
    /// DIAGNOSTIC SWITCH (Round 7 worker C, X86_FULL/ZK_OFF.md), read once from the environment:
    ///   ZK_OFF=0 (default)  the zero-knowledge protocol, unchanged (fixed-vector proof identical to the baseline build);
    ///   ZK_OFF=1            unsalted leaves at every level (leaf = T28(keyed chunk CV(row)));
    ///   ZK_OFF=2            mode 1 plus revealed claims: no coins, round masks, pad rows, carried rows, W2 or blinded terminal;
    ///   ZK_OFF=3            mode 2 with the retuned query / grinding profile (`OpenShape::revealed`).
    /// Modes 1..3 are NOT zero knowledge. They exist to measure what hiding costs and are not candidates to ship.
    pub fn zk_off() -> u8 {
        static M: std::sync::LazyLock<u8> = std::sync::LazyLock::new(|| {
            let m = std::env::var("ZK_OFF").ok().map(|s| s.parse::<u8>().expect("ZK_OFF must be 0, 1, 2 or 3")).unwrap_or(0);
            assert!(m <= 3, "ZK_OFF must be 0, 1, 2 or 3");
            m
        });
        *M
    }
    /// Leaves carry a 16-byte salt (mode 0 only).
    #[inline(always)] pub fn salted() -> bool { zk_off() == 0 }
    /// The claims are hidden: coins, masks, pads, carried rows, W2, blinded terminal (modes 0 and 1).
    #[inline(always)] pub fn hidden() -> bool { zk_off() < 2 }
    /// `salts[16 r0 .. 16 (r0 + nr)]`, or the empty slice when the leaves are unsalted.
    #[inline(always)] pub fn salt_rows(s: &[u8], r0: usize, nr: usize) -> &[u8] { if s.is_empty() { s } else { &s[r0 * 16..(r0 + nr) * 16] } }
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
    /// Specification of a leaf: `data` = row || salt (salt = the last 16 bytes); the row is at most one chunk.
    pub fn leaf28(data: &[u8]) -> Hash {
        use blake3::hazmat::HasherExt;
        assert!(!data.is_empty() && data.len() <= 1024, "leaf must be one BLAKE3 chunk");
        if SALT_IV {
            assert!(data.len() > 16, "leaf = non-empty row || 16-byte salt");
            let (row, salt) = data.split_at(data.len() - 16);
            let mut key = *node_key();
            for i in 0..16 { key[i] ^= salt[i]; }
            let mut h = blake3::Hasher::new_keyed(&key).update(row).finalize_non_root();
            trunc(&mut h);
            return h;
        }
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

    /// SALT_IV leaves, sixteen at once: `out[j]` = T28 of the keyed chunk CV of the `nb` 64-byte blocks at `rows + j * stride`
    /// under the key K xor (salts[16 j..16 j + 16] || 0^16). Sixteen-way BLAKE3 compression per block (message words by a
    /// 16 x 16 transpose), CHUNK_START on block 0, CHUNK_END on the last block, KEYED_HASH on all, counter 0, length 64.
    #[cfg(target_arch = "x86_64")]
    #[inline(never)]
    unsafe fn chunk16_salt_iv(rows: *const u8, stride: usize, nb: usize, salts: *const u8, out: &mut [Hash]) {
        use core::arch::x86_64::*;
        debug_assert!(out.len() == 16 && nb >= 1);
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
        unsafe {
            let k = node_key_words();
            let lane4 = _mm512_slli_epi32::<2>(_mm512_setr_epi32(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15));
            let z = _mm512_setzero_si512();
            let mut cv = [z; 8];
            for w in 0..8 {
                cv[w] = _mm512_set1_epi32(k[w] as i32);
                if w < 4 { cv[w] = _mm512_xor_si512(cv[w], _mm512_i32gather_epi32::<4>(_mm512_add_epi32(lane4, _mm512_set1_epi32(w as i32)), salts.cast())); }
            }
            for b in 0..nb {
                // r[j] = block b of leaf j; m[w] = word w of every leaf
                let r: [__m512i; 16] = std::array::from_fn(|j| _mm512_loadu_si512(rows.add(j * stride + 64 * b).cast()));
                let mut u = [z; 16];
                for i in 0..4 {
                    let (t0, t1) = (_mm512_unpacklo_epi32(r[4 * i], r[4 * i + 1]), _mm512_unpackhi_epi32(r[4 * i], r[4 * i + 1]));
                    let (t2, t3) = (_mm512_unpacklo_epi32(r[4 * i + 2], r[4 * i + 3]), _mm512_unpackhi_epi32(r[4 * i + 2], r[4 * i + 3]));
                    u[4 * i] = _mm512_unpacklo_epi64(t0, t2);
                    u[4 * i + 1] = _mm512_unpackhi_epi64(t0, t2);
                    u[4 * i + 2] = _mm512_unpacklo_epi64(t1, t3);
                    u[4 * i + 3] = _mm512_unpackhi_epi64(t1, t3);
                }
                let mut m = [z; 16];
                for kk in 0..4 {
                    let (p, q) = (_mm512_shuffle_i32x4::<0x88>(u[kk], u[4 + kk]), _mm512_shuffle_i32x4::<0xDD>(u[kk], u[4 + kk]));
                    let (rr, ss) = (_mm512_shuffle_i32x4::<0x88>(u[8 + kk], u[12 + kk]), _mm512_shuffle_i32x4::<0xDD>(u[8 + kk], u[12 + kk]));
                    m[kk] = _mm512_shuffle_i32x4::<0x88>(p, rr);
                    m[8 + kk] = _mm512_shuffle_i32x4::<0xDD>(p, rr);
                    m[4 + kk] = _mm512_shuffle_i32x4::<0x88>(q, ss);
                    m[12 + kk] = _mm512_shuffle_i32x4::<0xDD>(q, ss);
                }
                let mut v = [z; 16];
                for i in 0..8 { v[i] = cv[i]; }
                for i in 0..4 { v[8 + i] = _mm512_set1_epi32(IV[i] as i32); }
                v[14] = _mm512_set1_epi32(64);
                v[15] = _mm512_set1_epi32((F_KEYED as i32) | if b == 0 { 1 } else { 0 } | if b + 1 == nb { 2 } else { 0 });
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
                for i in 0..8 { cv[i] = _mm512_xor_si512(v[i], v[i + 8]); }
            }
            let mut w = [[0u32; 16]; 8];
            for i in 0..7 { _mm512_storeu_si512(w[i].as_mut_ptr().cast(), cv[i]); }
            for j in 0..16 { let o = &mut out[j]; for i in 0..7 { o[4 * i..4 * i + 4].copy_from_slice(&w[i][j].to_le_bytes()); } o[28..].fill(0); }
        }
    }

    unsafe extern "C" { fn flock_blake3_contiguous_512(data: *const u8, count: usize, blocks: usize, key: *const u32, counter: u64, increment: bool, flags: u8, start: u8, end: u8, out: *mut u8); }
    pub const LEAF_ASM_DEFAULT: usize = 0;
    #[inline(always)]
    pub fn leaf_asm() -> bool {
        static ON: std::sync::LazyLock<bool> = std::sync::LazyLock::new(|| std::env::var("ZC_LEAF_ASM").ok().and_then(|s| s.parse::<usize>().ok()).unwrap_or(LEAF_ASM_DEFAULT) != 0);
        *ON
    }
    /// out[i] = chunk CV of `data[i*row..(i+1)*row] || salts[16i..16i+16]` (= merkle::hash_leaf of the concatenation), serial:
    /// AVX-512 16-way hash_many over the row blocks, then the 16-way salt block; a scalar tail for fewer than 16 leaves.
    pub fn leaves_serial(data: &[u8], row: usize, salts: &[u8], out: &mut [Hash]) {
        let n = out.len();
        // ZK_OFF >= 1: no salt block; the row is the whole chunk, so its last 64-byte block carries CHUNK_END (flag 2)
        let unsalted = !salted();
        assert!(data.len() == n * row && salts.len() == if unsalted { 0 } else { n * 16 } && row % 64 == 0 && row >= 64 && row + 64 <= 1024);
        let fe: u8 = if unsalted { 2 } else { 0 };
        let plat = blake3::platform::Platform::detect();
        let mut i = 0;
        while i < n {
            let k = (n - i).min(16);
            let og = &mut out[i..i + k];
            if SALT_IV {
                #[cfg(target_arch = "x86_64")]
                if k == 16 {
                    unsafe { chunk16_salt_iv(data.as_ptr().add(i * row), row, row / 64, salts.as_ptr().add(i * 16), og); }
                    // once per process: the 16-way path against the specification
                    static CHECKED: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
                    if !CHECKED.load(std::sync::atomic::Ordering::Relaxed) && !CHECKED.swap(true, std::sync::atomic::Ordering::Relaxed) {
                        for j in 0..16 {
                            let mut buf = data[(i + j) * row..(i + j + 1) * row].to_vec();
                            buf.extend_from_slice(&salts[(i + j) * 16..(i + j + 1) * 16]);
                            assert!(og[j] == leaf28(&buf), "16-way salted-IV leaf differs from the leaf28 specification at leaf {j}");
                        }
                    }
                    i += 16; continue;
                }
                for j in 0..k {
                    let mut buf = data[(i + j) * row..(i + j + 1) * row].to_vec();
                    buf.extend_from_slice(&salts[(i + j) * 16..(i + j + 1) * 16]);
                    og[j] = leaf28(&buf);
                }
                i += k; continue;
            }
            {
                let ob = unsafe { std::slice::from_raw_parts_mut(og.as_mut_ptr() as *mut u8, k * 32) };
                macro_rules! go { ($nb:literal) => {{
                    let refs: [&[u8; $nb * 64]; 16] = std::array::from_fn(|j| { let j = j.min(k - 1); <&[u8; $nb * 64]>::try_from(&data[(i + j) * row..(i + j + 1) * row]).unwrap() });
                    plat.hash_many(&refs[..k], node_key_words(), 0, blake3::IncrementCounter::No, F_KEYED, 1, fe, ob);
                }}}
                // T11: ZC_LEAF_ASM=1 hashes the row blocks of 16 contiguous 512-byte rows with the top Flock entry's contiguous
                // AVX-512 kernel (merkle_contiguous.S, linked with flock-core): same key, flags and chaining values as hash_many.
                if row == 512 && k == 16 && leaf_asm() {
                    unsafe { flock_blake3_contiguous_512(data.as_ptr().add(i * row), 16, 8, node_key_words().as_ptr(), 0, false, F_KEYED, 1, 0, ob.as_mut_ptr()); }
                } else {
                match row / 64 { 1 => go!(1), 2 => go!(2), 3 => go!(3), 4 => go!(4), 5 => go!(5), 6 => go!(6), 7 => go!(7), 8 => go!(8),
                                 9 => go!(9), 10 => go!(10), 11 => go!(11), 12 => go!(12), 13 => go!(13), 14 => go!(14), 15 => go!(15), x => panic!("row blocks {x}") }
                }
            }
            if unsalted { for h in og.iter_mut() { trunc(h); } i += k; continue; }
            #[cfg(target_arch = "x86_64")]
            if k == 16 { let t0 = prof::t0(); salt16(og, &salts[i * 16..(i + 16) * 16]); for h in og.iter_mut() { trunc(h); } prof::add(6, t0); i += 16; continue; }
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
        let unsalted = !salted();
        assert!(data.len() == n * row && salts.len() == if unsalted { 0 } else { n * 16 });
        // once per process: the 16-way path against Flock's leaf hash
        static CHECKED: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
        if n >= 16 && !CHECKED.swap(true, std::sync::atomic::Ordering::Relaxed) {
            let mut got = [[0u8; 32]; 16];
            leaves_serial(&data[..16 * row], row, salt_rows(salts, 0, 16), &mut got);
            for j in 0..16 {
                let mut buf = data[j * row..(j + 1) * row].to_vec();
                buf.extend_from_slice(salt_rows(salts, j, 1));
                assert!(got[j] == leaf28(&buf), "16-way salted leaf differs from the leaf28 specification at leaf {j}");
            }
        }
        out.par_chunks_mut(256).enumerate().for_each(|(c, o)| {
            let i0 = c * 256;
            leaves_serial(&data[i0 * row..(i0 + o.len()) * row], row, salt_rows(salts, i0, o.len()), o);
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

    /// Timing stub (ZC_P2_MODE=5): one load and one store of every cell of the block in the fused step's order (row group r =
    /// the 16 rows {i * six + r}); the value stored is the value loaded XOR an opaque zero.
    unsafe fn touch_block(blk: &mut [F128], lanes: usize) {
        #[cfg(target_arch = "x86_64")]
        unsafe {
            use core::arch::x86_64::*;
            let k = _mm512_set1_epi64(std::hint::black_box(0i64));
            let six = blk.len() / lanes / 16;
            let p = blk.as_mut_ptr() as *mut u8;
            for r in 0..six { for i in 0..16 {
                let q = p.add((i * six + r) * lanes * 16);
                let mut o = 0;
                while o < lanes * 16 { _mm512_storeu_si512(q.add(o).cast(), _mm512_xor_si512(_mm512_loadu_si512(q.add(o).cast()), k)); o += 64; }
            } }
        }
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
        let mode = p2_mode();
        let big = prof::class(blk.len()) == 0;
        // timing stubs (invalid proofs): which butterflies run
        let run = match mode { 0 | 1 => true, 2 | 5 => false, 3 => big, 4 => !big, _ => true };
        if mode == 5 && big { unsafe { touch_block(blk, lanes); } }
        if rem % 4 != 0 {
            let half = blk.len() / 2;
            let t = ntt.twiddle(l, abs);
            let (a, b) = blk.split_at_mut(half);
            let t0 = prof::t0();
            if run { bfly(a, b, t); }
            prof::add(prof::class(2 * half), t0);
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
        let t0 = prof::t0();
        // SAFETY: the block holds 16 * six rows of `lanes` cells
        if run { unsafe { flock_core::ntt::AdditiveNttF128::zook_fused4_range_h(blk.as_mut_ptr(), &tw, six, lanes, 0, six, hint); } }
        prof::add(prof::class(blk.len()), t0);
        if (mode == 3 || mode == 5) && big { return; }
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

    // -----------------------------------------------------------------------------------------------------------------------------
    // T11 (X86_FULL/COMMIT_EFF.md): sibling-paired pass 2, the schedule of the top Flock entry's deep pass (`deep_split_pairs`,
    // `DeepQueue` in its additive_ntt_f128.rs). The global pool pins worker i < n/2 to the first SMT thread of core i and worker
    // i + n/2 to the second thread of the same core (flock_core `topology_pool`). Worker i < n/2 is a transform PRODUCER: it
    // claims whole pass-2 blocks (2 MiB) off a counter, runs the three fused four-layer steps on them and hands every finished
    // sub-block (one sixteenth of a block: 256 rows, 128 KiB) to its sibling through a bounded ring. The sibling is the
    // CONSUMER: it hashes the leaves and the hot subtrees of that sub-block out of the cache the two threads share. So one
    // 2 MiB block is live per 2 MiB L2 (the alternating schedule has two), and a core runs a carry-less-multiply stream next
    // to a BLAKE3 stream instead of two of the same kind.
    //   ZC_P2_SPLIT   0 the rayon schedule (`p2`), 1 this schedule (default)
    //   ZC_P2_QDEPTH  sub-blocks a producer may queue before it hashes one itself (default 4 = 512 KiB; measured best of 1, 2, 3, 4, 6, 8, 16)
    //   ZC_P2_HAND    3 the consumer only hashes (default); 2 the consumer also runs the last fused step of every sub-block;
    //                 1 adaptive: the last fused step goes with the sub-block when the ring holds at most ZC_P2_LOW items
    //   ZC_P2_STEAL   0 a consumer never takes another pair's sub-blocks, 1 only once its own producer has finished, 2 whenever
    //                 its own ring is empty (default 1)
    // Same butterflies, twiddles and per-row order as `p2`; leaves and parents are written by index: codeword and trees are
    // byte-identical (fixed-vector check).
    // -----------------------------------------------------------------------------------------------------------------------------
    pub struct P2Region<'a> { pub ptr: SendPtr<F128>, pub cells: usize, pub abs_first: usize, pub post: &'a (dyn Fn(usize, &[F128]) + Sync) }
    #[repr(align(64))]
    struct Ring { slots: [std::sync::atomic::AtomicU64; 64], head: std::sync::atomic::AtomicUsize, tail: std::sync::atomic::AtomicUsize }
    impl Ring {
        fn new() -> Self { Ring { slots: std::array::from_fn(|_| std::sync::atomic::AtomicU64::new(0)), head: std::sync::atomic::AtomicUsize::new(0), tail: std::sync::atomic::AtomicUsize::new(0) } }
        #[inline]
        fn len(&self) -> usize { use std::sync::atomic::Ordering::*; self.head.load(Acquire).wrapping_sub(self.tail.load(Acquire)) }
        /// Single producer. The release on `head` publishes the item and the producer's writes to the sub-block it names.
        #[inline]
        fn try_push(&self, v: u64, depth: usize) -> bool {
            use std::sync::atomic::Ordering::*;
            let h = self.head.load(Relaxed);
            if h.wrapping_sub(self.tail.load(Acquire)) >= depth { return false; }
            self.slots[h % 64].store(v, Relaxed);
            self.head.store(h.wrapping_add(1), Release);
            true
        }
        /// Any consumer. The item is read before the compare-exchange that claims it; a failed exchange discards the read.
        #[inline]
        fn try_pop(&self) -> Option<u64> {
            use std::sync::atomic::Ordering::*;
            let mut t = self.tail.load(Acquire);
            loop {
                if self.head.load(Acquire) == t { return None; }
                let v = self.slots[t % 64].load(Relaxed);
                match self.tail.compare_exchange_weak(t, t.wrapping_add(1), AcqRel, Acquire) { Ok(_) => return Some(v), Err(c) => t = c }
            }
        }
    }
    fn env_usize(name: &str, default: usize) -> usize { std::env::var(name).ok().and_then(|s| s.parse().ok()).unwrap_or(default) }
    /// ZC_P2_SPLIT (default: see `p2_split_default`).
    pub fn p2_split_enabled() -> bool {
        static ON: std::sync::LazyLock<bool> = std::sync::LazyLock::new(|| env_usize("ZC_P2_SPLIT", P2_SPLIT_DEFAULT) != 0);
        *ON
    }
    pub const P2_SPLIT_DEFAULT: usize = 1;
    /// zx9: which schedule the last pass 2 of this process ran, and why (diagnostics only; printed behind ZC_STAGE_CPU and
    /// ZOOK_WORKER_DEBUG). 0 none yet, 1 sibling-paired, 2 rayon because ZC_P2_SPLIT=0, 3 rayon because pass 2 is not three
    /// fused steps, 4 rayon because the pool is not the pinned two-threads-per-core pool, 5 rayon because the caller is a pool
    /// worker that does not own the pool.
    static P2_SCHED: std::sync::atomic::AtomicU8 = std::sync::atomic::AtomicU8::new(0);
    pub fn p2_sched_set(code: u8) { P2_SCHED.store(code, std::sync::atomic::Ordering::Relaxed); }
    pub fn p2_sched() -> &'static str {
        match P2_SCHED.load(std::sync::atomic::Ordering::Relaxed) {
            0 => "none yet",
            1 => "sibling-paired (zc::p2_split)",
            2 => "rayon (ZC_P2_SPLIT=0)",
            3 => "rayon (FALLBACK: pass 2 is not three fused steps)",
            4 => "rayon (FALLBACK: the pool is not the pinned two-threads-per-core pool)",
            _ => "rayon (FALLBACK: the caller is a pool worker that does not own the pool)",
        }
    }
    /// Pass 2 on the regions (whole layer-`l0` blocks each), sibling-paired. Returns false (nothing done) when the pool is not
    /// the pinned two-threads-per-core pool, the geometry is not three fused steps, or the caller does not own the whole pool.
    ///
    /// zx9 (T10 finding 2): the caller may be a pool worker. T12 runs the whole prover on one (`prove_source`), and the
    /// original guard `rayon::current_thread_index().is_some()` then sent every pass 2 to the rayon schedule without a word.
    /// The rule is now Flock's own (`flock_core::owns_whole_pool`): the caller is outside the pool, or it is the worker that
    /// `prove_source` designated with `flock_core::set_pool_owner` because it runs a whole prove at the top of its stack with
    /// no enclosing parallel region. `rayon::broadcast` from a worker queues one job per worker and waits by running its own;
    /// every other worker is idle at this point of the prover, so the broadcast covers the pool as it does from outside.
    /// Any other pool worker (a nested caller) still gets the rayon schedule, and `p2_sched` says so.
    pub fn p2_split(ntt: &flock_core::ntt::AdditiveNttF128, regions: &[P2Region], lanes: usize, log_d: usize, l0: usize) -> bool {
        use std::sync::atomic::{AtomicUsize, Ordering::*};
        let n = rayon::current_num_threads();
        let why = if log_d != l0 + 12 { 3 } else if n < 4 || n % 2 != 0 || !flock_core::ranked_pool_built() { 4 } else if !flock_core::owns_whole_pool() { 5 } else { 1 };
        p2_sched_set(why);
        if why != 1 { return false; }
        let np = n / 2;
        let bs = (1usize << (log_d - l0)) * lanes; // cells per block
        let (sub, piece) = (bs / 16, bs / 256);
        assert!(regions.len() <= 2 && regions.iter().all(|r| r.cells % bs == 0 && r.cells / sub < (1 << 30)));
        let nblk: Vec<usize> = regions.iter().map(|r| r.cells / bs).collect();
        let total: usize = nblk.iter().sum();
        static CFG: std::sync::LazyLock<[usize; 5]> = std::sync::LazyLock::new(|| [env_usize("ZC_P2_QDEPTH", 4).clamp(1, 60), env_usize("ZC_P2_HAND", 3), env_usize("ZC_P2_LOW", 0), env_usize("ZC_P2_STEAL", 1), env_usize("ZC_P2_HINT", 0)]);
        let [depth, hand, low, steal, hint] = *CFG;
        let rings: Vec<Ring> = (0..np).map(|_| Ring::new()).collect();
        let (next, done) = (AtomicUsize::new(0), AtomicUsize::new(0));
        let pdone: Vec<std::sync::atomic::AtomicBool> = (0..np).map(|_| std::sync::atomic::AtomicBool::new(false)).collect();
        let mode = p2_mode();
        const NEED3: u64 = 1 << 62;
        // one fused four-layer step on `blk` (a layer-`l` block with absolute index `abs`)
        let step = |blk: *mut F128, cells: usize, l: usize, abs: usize, h: u8| {
            let run = match mode { 0 | 1 => true, 2 | 5 => false, 3 => prof::class(cells) == 0, 4 => prof::class(cells) != 0, _ => true };
            let t0 = prof::t0();
            // SAFETY: the caller owns the block (16 * six rows of `lanes` cells)
            if run { let tw = tw15(ntt, l, abs); unsafe { flock_core::ntt::AdditiveNttF128::zook_fused4_range_h(blk, &tw, cells / lanes / 16, lanes, 0, cells / lanes / 16, h); } }
            prof::add(prof::class(cells), t0);
        };
        // the rest of a sub-block after it left the producer: the last fused step when it was handed over, then the leaves
        let finish = |item: u64| {
            let (reg, s) = (((item >> 61) & 1) as usize, (item & ((1 << 30) - 1)) as usize);
            let r = &regions[reg];
            let abs8 = (r.abs_first << 4) + s; // absolute index of the sub-block at layer l0 + 4
            // SAFETY: the item was claimed exactly once; the producer finished its writes to the sub-block before publishing it
            let c = unsafe { std::slice::from_raw_parts_mut(r.ptr.0.add(s * sub), sub) };
            if item & NEED3 != 0 {
                for k in 0..16 {
                    let d = &mut c[k * piece..(k + 1) * piece];
                    step(d.as_mut_ptr(), piece, l0 + 8, 16 * abs8 + k, 0);
                    (r.post)(s * sub + k * piece, d);
                }
            } else { (r.post)(s * sub, c); }
        };
        let (rings, next, done, pdone, step, finish) = (&rings, &next, &done, &pdone, &step, &finish);
        rayon::broadcast(|ctx| {
            let i = ctx.index();
            let (producer, slot) = (i < np, i % np);
            let q = &rings[slot];
            if producer {
                loop {
                    let job = next.fetch_add(1, Relaxed);
                    if job >= total { break; }
                    let (reg, b) = if job < nblk[0] { (0, job) } else { (1, job - nblk[0]) };
                    let r = &regions[reg];
                    let abs = r.abs_first + b;
                    // SAFETY: block `b` of the region is claimed by this worker alone
                    let blk = unsafe { r.ptr.0.add(b * bs) };
                    if mode == 5 { unsafe { touch_block(std::slice::from_raw_parts_mut(blk, bs), lanes); } continue; }
                    step(blk, bs, l0, abs, hint as u8);
                    if mode == 3 { continue; }
                    for s in 0..16 {
                        let c = unsafe { blk.add(s * sub) };
                        step(c, sub, l0 + 4, 16 * abs + s, 0);
                        let item = ((reg as u64) << 61) | (b * 16 + s) as u64;
                        if (hand == 2 || (hand == 1 && q.len() <= low)) && q.try_push(item | NEED3, depth) { continue; }
                        for k in 0..16 { step(unsafe { c.add(k * piece) }, piece, l0 + 8, 256 * abs + 16 * s + k, 0); }
                        if !q.try_push(item, depth) { finish(item); }
                    }
                }
                pdone[slot].store(true, Release);
                done.fetch_add(1, AcqRel);
            }
            // consumer, and every producer that has run out of blocks: drain the rings
            loop {
                if let Some(item) = q.try_pop() { finish(item); continue; }
                let mut got = false;
                if steal == 2 || (steal == 1 && pdone[slot].load(Acquire)) {
                    for k in 1..np { if let Some(item) = rings[(slot + k) % np].try_pop() { finish(item); got = true; break; } }
                }
                if got { continue; }
                if done.load(Acquire) == np && rings.iter().all(|r| r.len() == 0) { break; }
                let t0 = prof::t0();
                for _ in 0..32 { std::hint::spin_loop(); }
                prof::add(5, t0);
            }
        });
        true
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
