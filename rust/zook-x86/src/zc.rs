// zc: x86 compatibility layer for the Zook (Design Q) harness on the x86 leaderboard Flock tree.
// Replaces Apple-tree-only helpers with x86-tree equivalents. No protocol change: every wrapper computes the same values.
pub mod zc {
    use flock_core::field::F128;
    /// A Merkle node in memory: 28 digest bytes and four zero bytes.
    pub type Hash = [u8; 32];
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
    #[allow(clippy::too_many_arguments)]
    pub fn prove_zc<C: Challenger>(a: &[u8], b: &[u8], z: &[u8], _stripe: &[u8], m: usize, padding: &PaddingSpec, ab: Round1AbInner, zook: Option<&flock_core::ZookZc>, ch: &mut C)
        -> (zerocheck::ZerocheckProof, zerocheck::ZerocheckClaim, zerocheck::CapturedSHatVC) {
        // C = z (identity), exactly as Flock's ranked route: the identity-C fold produces the 64-bank fold8 capture Zook's tail reads.
        let zf: &[F128] = unsafe { std::slice::from_raw_parts(z.as_ptr() as *const F128, z.len() / 16) };
        zerocheck::prove_packed_padded_capture_s_hat_v_c_with_precomputed_ab_and_identity_c_zook(a, b, z, zf, m, padding, ab, zook, ch)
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
    // Merkle nodes: 28-byte ark-mc BLAKE3 nodes (PQ-MC, see `mc` below and X86_FULL/PQ_MERKLE.md).
    // On the wire a node is its 28 bytes; Fiat-Shamir absorbs root28 || 0^4 (the in-memory form), an injective encoding.
    // ---------------------------------------------------------------------------------------------------------------------------
    pub const NODE_BYTES: usize = 28;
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
    /// The Reed-Solomon code of this prover is ark-codes' `ReedSolomon` over ark-transforms' binary subspace with the basis
    /// 1, x, ..., x^(dim-1) of GF(2^128) (module `code` below). The domain and the multiplier of every butterfly block come from
    /// that library; the butterflies themselves are the AVX-512 kernels of the patched Flock tree, which take multipliers as values.
    pub mod code {
        use super::F128;
        use ark_codes::{Encoder, ReedSolomon};
        use ark_transforms::{FieldElement, RingElement, Subspace};
        use std::sync::{Arc, OnceLock};
        /// A field element as the library sees it: the library ships no field and asks for these operations.
        #[derive(Clone, Copy, PartialEq, Eq, Debug)]
        pub struct El(pub F128);
        impl RingElement for El {
            const ZERO: Self = El(F128::ZERO);
            const ONE: Self = El(F128::ONE);
            #[inline] fn add(self, r: Self) -> Self { El(self.0 + r.0) }
            #[inline] fn sub(self, r: Self) -> Self { El(self.0 + r.0) }
            #[inline] fn mul(self, r: Self) -> Self { El(self.0 * r.0) }
        }
        impl FieldElement for El {
            fn inverse(self) -> Option<Self> { if self.0.is_zero() { None } else { Some(El(self.0.inv())) } }
        }
        /// The domain of `2^dim` points spanned by 1, x, ..., x^(dim-1).
        pub fn subspace(dim: usize) -> Subspace<El> {
            assert!(dim <= 64, "the standard basis vectors are the low 64 bits");
            let basis: Vec<El> = (0..dim).map(|j| El(F128::new(1u64 << j, 0))).collect();
            Subspace::new(&basis).expect("1, x, ..., x^(dim-1) are linearly independent in a field of characteristic 2")
        }
        /// The multipliers of the domain's butterfly blocks, in the order the passes index them: layer 0 is the one block of all
        /// `2^dim` rows, layer `l` has `2^l` blocks. Layer `l` here is the library's layer `dim - 1 - l`.
        #[derive(Clone, Debug)]
        pub struct Ntt { dim: usize, twiddles: Arc<[F128]> }
        impl Ntt {
            /// One table per dimension for the process, built on first use (the untimed warm-up proof), as the Flock tree's was.
            pub fn standard(dim: usize) -> Self {
                static TABLES: OnceLock<[OnceLock<Arc<[F128]>>; 65]> = OnceLock::new();
                let tables = TABLES.get_or_init(|| std::array::from_fn(|_| OnceLock::new()));
                let twiddles = tables[dim].get_or_init(|| {
                    let domain = subspace(dim);
                    let at = |layer: usize, block: usize| domain.twiddle(dim - 1 - layer, block).expect("a block of the layer").0;
                    let mut t: Vec<F128> = Vec::with_capacity((1usize << dim) - 1);
                    for layer in 0..dim {
                        let start = t.len();
                        let first = at(layer, 0);
                        t.push(first);
                        // A multiplier is additive in the block index, up to the first block's.
                        for bit in 0..layer {
                            let half = 1usize << bit;
                            let step = at(layer, half) + first;
                            for block in 0..half { let v = t[start + block] + step; t.push(v); }
                        }
                    }
                    Arc::from(t)
                }).clone();
                Self { dim, twiddles }
            }
            pub fn log_domain_size(&self) -> usize { self.dim }
            /// The multiplier of block `block` of layer `layer`.
            #[inline]
            pub fn twiddle(&self, layer: usize, block: usize) -> F128 {
                debug_assert!(layer < self.dim && block < 1usize << layer);
                self.twiddles[(1usize << layer) - 1 + block]
            }
        }
        /// The AVX-512 butterflies: `ark-hardware`'s kernels for GF(2^128), on Flock's element type.
        pub mod kern {
            use super::F128;
            use ark_hardware::ark_transforms::gf2_128::{FourLayers, Gf2_128, Multiplier};
            // An element is 16 bytes aligned to 16, low word first: the layout of a little-endian `u128`.
            const _: () = assert!(core::mem::size_of::<F128>() == 16 && core::mem::align_of::<F128>() == core::mem::align_of::<u128>());
            #[inline(always)] fn cpu() -> Gf2_128 { Gf2_128::detect().expect("this prover needs AVX-512F and VPCLMULQDQ") }
            // SAFETY (all three): same size and alignment, every bit pattern is valid for both types.
            #[inline(always)] fn raw(x: F128) -> u128 { unsafe { core::mem::transmute::<F128, u128>(x) } }
            #[inline(always)] fn cells(x: &[F128]) -> &[u128] { unsafe { core::slice::from_raw_parts(x.as_ptr().cast(), x.len()) } }
            #[inline(always)] fn cells_mut(x: &mut [F128]) -> &mut [u128] { unsafe { core::slice::from_raw_parts_mut(x.as_mut_ptr().cast(), x.len()) } }
            #[inline(always)] fn four(t: &[F128; 15]) -> FourLayers { FourLayers::new(&t.map(raw)) }
            /// top += bot * t; bot += top.
            #[inline] pub fn butterfly(top: &mut [F128], bot: &mut [F128], t: F128) { cpu().butterfly(cells_mut(top), cells_mut(bot), Multiplier::new(raw(t))) }
            /// dst[i] += scale * addend[i].
            #[inline] pub fn add_scaled(dst: &mut [F128], addend: &[F128], scale: F128) { cpu().add_scaled(cells_mut(dst), cells(addend), Multiplier::new(raw(scale))) }
            /// dst[t] = sum over b < 16 of w[b] * src[16 t + b].
            #[inline] pub fn fold16(src: &[F128], dst: &mut [F128], w: &[F128; 16]) { cpu().fold16(cells(src), cells_mut(dst), &w.map(raw)) }
            /// Four layers on row groups r0..r1 of the block at `base` (16 * sixteenth rows of `lanes` cells; row group r =
            /// rows {i * sixteenth + r}); `t` in the order (layer, 2 x layer+1, 4 x layer+2, 8 x layer+3).
            ///
            /// # Safety
            /// The caller owns the rows of the row groups r0..r1 for the duration of the call.
            #[inline] pub unsafe fn fused4_range(base: *mut F128, t: &[F128; 15], sixteenth: usize, lanes: usize, r0: usize, r1: usize) {
                unsafe { cpu().four_layers_raw(base.cast(), sixteenth, lanes, &four(t), r0..r1) }
            }
            /// Eight layers on a cache tile: the parent four-layer step, then the four-layer step of each of its sixteen
            /// children. The tile owns offsets r0..r1 in each of the 256 equal row spans of the block. `t[0]` is the
            /// parent's multipliers; `t[1 + i]` belongs to child i.
            ///
            /// # Safety
            /// `base` exposes 256 * span * lanes initialized cells, r0 <= r1 <= span, and no other task accesses the tile's
            /// rows during the call.
            pub unsafe fn fused8_range(base: *mut F128, t: &[[F128; 15]; 17], span: usize, lanes: usize, r0: usize, r1: usize) {
                let cpu = cpu();
                let parent = four(&t[0]);
                for j in 0..16 {
                    unsafe { cpu.four_layers_raw(base.cast(), 16 * span, lanes, &parent, j * span + r0..j * span + r1) }
                }
                for i in 0..16 {
                    unsafe { cpu.four_layers_raw(base.add(i * 16 * span * lanes).cast(), span, lanes, &four(&t[1 + i]), r0..r1) }
                }
            }
        }
        /// The library's encoding of `lanes` messages (rows = coefficient index, lanes = columns) in the code of dimension
        /// `coeffs.len() / lanes` and length `2^dim`: the reference the fast encoders are checked against.
        pub fn encode(coeffs: &[F128], lanes: usize, dim: usize) -> Vec<F128> {
            let code = ReedSolomon::new(subspace(dim), coeffs.len() / lanes).expect("a dimension from 1 to 2^dim");
            let mut buf: Vec<El> = coeffs.iter().map(|c| El(*c)).collect();
            buf.resize((1usize << dim) * lanes, El::ZERO);
            code.encode_rows_in_place(lanes, &mut buf).expect("a buffer of 2^dim rows of `lanes` cells");
            buf.into_iter().map(|e| e.0).collect()
        }
    }
    /// PQ-MC: every Zook oracle tree is an `ark-mc` (arkworks-rs/pq) binary BLAKE3 tree with 28-byte digests, depth log2(n) and
    /// a cap of one, built, opened and checked by the library (module `mc` below). Unsalted leaves (ZK_OFF >= 1) use a 0-byte salt.
    /// Outside the library a node is a [u8; 32] with bytes 28..32 = 0 (Fiat-Shamir absorbs root28 || 0^4, as before).
    pub const NODE_CONTEXT: &str = "zook x86 opening merkle nodes: ark-mc 82880eef Blake3Leaf / Binary28, 28-byte digests";
    /// The sumchecks of this prover as `ark-sc` sees them: the rule of each round, the transcript, the claim update. Field
    /// arithmetic is `code::El`, the same newtype `ark-codes` uses.
    pub mod sc {
        use super::code::El;
        use super::F128;
        use ark_sc::{Round, StepRule, Transcript};
        use flock_core::challenger::Challenger;
        use std::sync::OnceLock;
        /// Every fold round of the opening: degree 2, sent as `(c0, c2)`, `c1` derived from the claim (`h(0) + h(1) = c1 + c2`
        /// in characteristic 2).
        pub fn fold_rule() -> &'static Round<El> {
            static R: OnceLock<Round<El>> = OnceLock::new();
            R.get_or_init(|| Round::coefficients(2, Some(1)).expect("c1 has weight 1"))
        }
        /// Every zero-check round after the first: degree 3, sent as `(c0, c2, c3)`, `c1` derived (`h(0) + h(1) = c1 + c2 + c3`).
        pub fn zc_rule() -> &'static Round<El> {
            static R: OnceLock<Round<El>> = OnceLock::new();
            R.get_or_init(|| Round::coefficients(3, Some(1)).expect("c1 has weight 1"))
        }
        /// Every lincheck round: the same shape as a fold round.
        pub fn lc_rule() -> &'static Round<El> { fold_rule() }
        /// The claim after a step with message `msg` and challenge `th`, by `rule`.
        pub fn next_claim<R: StepRule<El, Challenge = El>>(rule: &R, claim: F128, msg: &[F128], th: F128) -> F128 {
            let mut cc = [El(F128::ZERO)];
            let mut rows = vec![El(F128::ZERO); msg.len()];
            rule.next_rows(&El(th), &mut cc, &mut rows).expect("message of the rule's length");
            let mut acc = cc[0].0 * claim;
            for (r, m) in rows.iter().zip(msg) { acc += r.0 * *m; }
            acc
        }
        /// Flock's challenger as an `ark-sc` transcript: absorbing is `observe_f128_slice`, squeezing is `sample_f128`, so the
        /// transcript, and the proof, are what they were.
        pub struct Ch<'a, C: Challenger>(pub &'a mut C);
        impl<C: Challenger> Transcript<El> for Ch<'_, C> {
            fn absorb(&mut self, e: &[El]) {
                if let [a, b] = e { self.0.observe_f128_slice(&[a.0, b.0]); } else {
                    let v: Vec<F128> = e.iter().map(|x| x.0).collect();
                    self.0.observe_f128_slice(&v);
                }
            }
            fn squeeze(&mut self) -> El { El(self.0.sample_f128()) }
        }
        /// A round driven by a callback `ask(round, c0, c2) -> challenge` (the prover's challenger, or a test's script): the
        /// message is buffered on `absorb` and handed over on `squeeze`.
        pub struct Ask<'a> { pub ask: &'a mut dyn FnMut(usize, F128, F128) -> F128, pub round: usize, msg: [F128; 2] }
        impl<'a> Ask<'a> {
            pub fn new(ask: &'a mut dyn FnMut(usize, F128, F128) -> F128) -> Self { Self { ask, round: 0, msg: [F128::ZERO; 2] } }
        }
        impl Transcript<El> for Ask<'_> {
            fn absorb(&mut self, e: &[El]) { debug_assert_eq!(e.len(), 2); self.msg = [e[0].0, e[1].0]; }
            fn squeeze(&mut self) -> El {
                let th = (self.ask)(self.round, self.msg[0], self.msg[1]);
                self.round += 1;
                El(th)
            }
        }
        /// The claim after a fold round with message `(c0, c2)` and challenge `th`, by the rule.
        pub fn fold_next(claim: F128, c0: F128, c2: F128, th: F128) -> F128 {
            next_claim(fold_rule(), claim, &[c0, c2], th)
        }
    }
    pub mod mc {
        //! Every Merkle tree of this prover is ark-mc's binary BLAKE3 tree over rows of a run-time length (`Blake3RowsConfig`):
        //! committed with `commit_rows` or `commit_blocks`, opened with `open_based`, checked with `verify_based`.
        use super::{Hash, NODE_BYTES};
        use ark_mc::hashers::blake3_byte_layout::{collection28::Layer, Arity, Blake3BasedOutput, Blake3RowsConfig, RowBlock};
        /// The protocol id of every tree (the session id is zero).
        fn protocol_id() -> &'static [u8; 32] {
            static P: std::sync::LazyLock<[u8; 32]> = std::sync::LazyLock::new(|| blake3::derive_key("zook x86 merkle protocol id (ark-mc)", b""));
            &P
        }
        fn config<'r, const SALT: usize>(n: usize, row_len: usize, serial: bool) -> Blake3RowsConfig<&'r [u8], SALT> {
            assert!(n.is_power_of_two());
            Blake3RowsConfig::new(protocol_id(), &[0u8; 32], Arity::Two, n.trailing_zeros() as usize, 1, row_len, serial).expect("a row and its salt fit one BLAKE3 chunk")
        }
        fn pad(d: &[u8; NODE_BYTES]) -> Hash { let mut h = [0u8; 32]; h[..NODE_BYTES].copy_from_slice(d); h }
        /// `flat` (16 bytes per row, or empty: unsalted) as ark-mc's salts, without copying when the allocation allows it.
        fn salts16(mut flat: Vec<u8>) -> Vec<[u8; 16]> {
            assert!(flat.len() % 16 == 0);
            if flat.capacity() % 16 != 0 { return flat.as_chunks::<16>().0.to_vec(); }
            let (p, len, cap) = (flat.as_mut_ptr(), flat.len(), flat.capacity());
            std::mem::forget(flat);
            // SAFETY: [u8; 16] has alignment 1 and size 16; length and capacity are whole multiples of 16, so the allocation's layout is the same
            unsafe { Vec::from_raw_parts(p.cast(), len / 16, cap / 16) }
        }
        /// A committed tree: ark-mc's commitment (the root) and trapdoor (the salts and the layers).
        pub enum Tree { Salted(Blake3BasedOutput<16>), Plain(Blake3BasedOutput<0>) }
        /// The digest layers of trees that were dropped, kept for the next commitment to as many rows: ark-mc's
        /// `commit_blocks_reusing` overwrites them instead of allocating and zeroing new ones (66 MB for the level-0 trees).
        static SPENT: std::sync::Mutex<Vec<Vec<Layer>>> = std::sync::Mutex::new(Vec::new());
        fn rows_of(layers: &[Layer]) -> usize { layers.first().map_or(0, |Layer::Digests(leaves)| leaves.len()) }
        fn spent(n: usize) -> Vec<Layer> {
            let mut kept = SPENT.lock().expect("spent trees");
            match kept.iter().position(|layers| rows_of(layers) == n) { Some(i) => kept.swap_remove(i), None => Vec::new() }
        }
        impl Drop for Tree {
            fn drop(&mut self) {
                let layers = std::mem::take(match self { Tree::Salted(o) => &mut o.trapdoor.layers, Tree::Plain(o) => &mut o.trapdoor.layers });
                // small trees are cheap to allocate; one proof has at most eight large ones
                if rows_of(&layers) >= 1 << 14 { let mut kept = SPENT.lock().expect("spent trees"); if kept.len() < 8 { kept.push(layers); } }
            }
        }
        impl Tree {
            pub fn root(&self) -> Hash { match self { Tree::Salted(o) => pad(&o.commitment[0]), Tree::Plain(o) => pad(&o.commitment[0]) } }
            /// The salt of row `i` (`None`: an unsalted tree).
            pub fn salt(&self, i: usize) -> Option<[u8; 16]> { match self { Tree::Salted(o) => Some(o.trapdoor.salts[i]), Tree::Plain(_) => None } }
            /// The multiproof of rows `idx` (sorted, distinct; `rows[j]` is row `idx[j]`): each level's siblings left to right, leaves first.
            pub fn open(&self, n: usize, row_len: usize, idx: &[usize], rows: &[&[u8]]) -> Vec<Hash> {
                fn go<const SALT: usize>(o: &Blake3BasedOutput<SALT>, n: usize, row_len: usize, idx: &[usize], rows: &[&[u8]]) -> Vec<Hash> {
                    let config = config::<SALT>(n, row_len, true);
                    let opening = config.tree().expect("ark-mc tree").open_based(rows, &o.trapdoor, idx).expect("ark-mc opening");
                    opening.coset.iter().flat_map(|Layer::Digests(level)| level.iter().map(pad)).collect()
                }
                match self { Tree::Salted(o) => go(o, n, row_len, idx, rows), Tree::Plain(o) => go(o, n, row_len, idx, rows) }
            }
        }
        /// The tree over `rows` (rows of `row_len` bytes end to end; `salts`: 16 bytes per row, or empty: unsalted), in parallel.
        pub fn commit_rows(rows: &[u8], row_len: usize, salts: Vec<u8>) -> Tree {
            let n = rows.len() / row_len;
            if n >= 512 && n.is_power_of_two() {
                // blocks of 256 rows on all threads: a block's leaves and the tree levels inside it are hashed together, in cache
                use rayon::prelude::*;
                return commit_blocks(n, row_len, 256, salts, |blocks| rows.par_chunks(256 * row_len).enumerate().for_each(|(j, c)| blocks.hash(256 * j, c))).0;
            }
            if salts.is_empty() { Tree::Plain(config::<0>(n, row_len, false).tree().expect("ark-mc tree").commit_rows(rows, vec![[0u8; 0]; n]).expect("ark-mc commit")) }
            else { Tree::Salted(config::<16>(n, row_len, false).tree().expect("ark-mc tree").commit_rows(rows, salts16(salts)).expect("ark-mc commit")) }
        }
        /// Where a transform pass hands its finished rows: `hash(r0, rows)` hashes rows `r0..` (whole blocks, aligned) and the
        /// tree levels inside each block, on the calling thread, while they are in cache.
        pub trait Blocks: Sync { fn hash(&self, r0: usize, rows: &[u8]); }
        /// ark-mc's blocks, reached by index from the pass's threads (`base` points into `_blocks`).
        struct Sink<'a, const SALT: usize> { block_rows: usize, block_bytes: usize, len: usize, base: *mut RowBlock<'a, SALT>, _blocks: Vec<RowBlock<'a, SALT>> }
        impl<'a, const SALT: usize> Sink<'a, SALT> {
            fn new(block_rows: usize, row_len: usize, mut blocks: Vec<RowBlock<'a, SALT>>) -> Self {
                Sink { block_rows, block_bytes: block_rows * row_len, len: blocks.len(), base: blocks.as_mut_ptr(), _blocks: blocks }
            }
        }
        // SAFETY: `hash` is the only access to the blocks while the sink is shared, and a pass hands every block of rows over
        // exactly once (the row ranges of different calls are disjoint), so no block is touched by two threads. A block may be
        // used from any thread. A lock per block would cost a second vector of 4,096 blocks before the pass can start.
        unsafe impl<const SALT: usize> Sync for Sink<'_, SALT> {}
        impl<const SALT: usize> Blocks for Sink<'_, SALT> {
            fn hash(&self, r0: usize, rows: &[u8]) {
                assert!(r0 % self.block_rows == 0 && rows.len() % self.block_bytes == 0, "a pass hands over whole, aligned blocks");
                let b0 = r0 / self.block_rows;
                assert!(b0 + rows.len() / self.block_bytes <= self.len);
                // SAFETY: in bounds (checked above); exclusive by the argument at `impl Sync`
                for (j, c) in rows.chunks_exact(self.block_bytes).enumerate() { unsafe { &mut *self.base.add(b0 + j) }.hash(c); }
            }
        }
        /// The tree over `n` rows of `row_len` bytes that `run` produces block by block (`block_rows` rows each): ark-mc's
        /// `commit_blocks`. `run` must hand every row to the `Blocks` it receives.
        pub fn commit_blocks<T>(n: usize, row_len: usize, block_rows: usize, salts: Vec<u8>, run: impl FnOnce(&dyn Blocks) -> T) -> (Tree, T) {
            fn go<const SALT: usize, T>(n: usize, row_len: usize, block_rows: usize, salts: Vec<[u8; SALT]>, run: impl FnOnce(&dyn Blocks) -> T) -> (Blake3BasedOutput<SALT>, T) {
                // serial: the blocks are hashed on the pass's threads, and the levels above them (n / block_rows nodes) are too
                // small to be worth handing to the thread pool
                let config = config::<SALT>(n, row_len, true);
                config.tree().expect("ark-mc tree").commit_blocks_reusing(n, block_rows, salts, spent(n), |blocks| {
                    run(&Sink::new(block_rows, row_len, blocks))
                }).expect("ark-mc block commit: every block is hashed once")
            }
            if salts.is_empty() { let (o, t) = go::<0, T>(n, row_len, block_rows, vec![[0u8; 0]; n], run); (Tree::Plain(o), t) }
            else { assert_eq!(salts.len(), n * 16); let (o, t) = go::<16, T>(n, row_len, block_rows, salts16(salts), run); (Tree::Salted(o), t) }
        }
        /// Whether `rows[j]` (with `salts[j]`; no salts: an unsalted tree) is row `idx[j]` of the tree of `n` rows of `row_len` bytes
        /// under `root`, given the multiproof `siblings` (each level's siblings left to right, leaves first). ark-mc's `verify_based`.
        pub fn verify_rows(root: &Hash, n: usize, row_len: usize, idx: &[usize], rows: &[&[u8]], salts: &[[u8; 16]], siblings: &[Hash]) -> bool {
            if salts.is_empty() { verify_rows_t::<0>(root, n, row_len, idx, rows, &vec![[0u8; 0]; idx.len()], siblings) }
            else { verify_rows_t::<16>(root, n, row_len, idx, rows, salts, siblings) }
        }
        fn verify_rows_t<const SALT: usize>(root: &Hash, n: usize, row_len: usize, idx: &[usize], rows: &[&[u8]], salts: &[[u8; SALT]], siblings: &[Hash]) -> bool {
            // a node is 28 bytes; its in-memory zero tail is not hashed, so it must be zero
            if !n.is_power_of_two() || siblings.iter().chain([root]).any(|h| h[NODE_BYTES..] != [0u8; 4]) { return false; }
            let depth = n.trailing_zeros() as usize;
            let Ok(config) = Blake3RowsConfig::<&[u8], SALT>::new(protocol_id(), &[0u8; 32], Arity::Two, depth, 1, row_len, true) else { return false };
            let Ok(tree) = config.tree() else { return false };
            // the opening carries one sibling list per level; the proof holds them end to end
            let (mut coset, mut at, mut rest) = (Vec::with_capacity(depth), idx.to_vec(), siblings);
            for _ in 0..depth {
                let need = (0..at.len()).filter(|&i| !(i + 1 < at.len() && at[i + 1] == at[i] ^ 1) && !(i > 0 && at[i - 1] == at[i] ^ 1)).count();
                if need > rest.len() { return false; }
                let (level, tail) = rest.split_at(need);
                coset.push(Layer::Digests(level.iter().map(|h| { let mut d = [0u8; NODE_BYTES]; d.copy_from_slice(&h[..NODE_BYTES]); d }).collect()));
                rest = tail;
                at.iter_mut().for_each(|i| *i >>= 1);
                at.dedup();
            }
            if !rest.is_empty() { return false; }
            let mut cap = [0u8; NODE_BYTES];
            cap.copy_from_slice(&root[..NODE_BYTES]);
            let opening = ark_mc::Opening { values: rows.to_vec(), salts: salts.to_vec(), coset };
            tree.verify_based(&vec![cap], n, idx, &opening)
        }
    }

    #[inline(always)]
    fn bfly(lo: &mut [F128], hi: &mut [F128], t: F128) {
        // AVX-512 VPCLMULQDQ row-pair butterfly (u += v t; v += u), from ark-hardware
        crate::zc::code::kern::butterfly(lo, hi, t)
    }

    /// Layers `l..stop` on one block (absolute block index `abs` at layer `l`), depth-first, serial.
    fn block_dfs(ntt: &crate::zc::code::Ntt, blk: &mut [F128], lanes: usize, l: usize, stop: usize, abs: usize) {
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
    pub fn ntt_range(ntt: &crate::zc::code::Ntt, data: &mut [F128], lanes: usize, start: usize, stop: usize, b0: usize, b1: usize, _odd_tail: usize) {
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
    pub fn ntt_subtree(ntt: &crate::zc::code::Ntt, sub: &mut [F128], lanes: usize, s: usize, _n_top: usize, dim: usize, b: usize) {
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
    fn fused_pass(ntt: &crate::zc::code::Ntt, region: &mut [F128], lanes: usize, log_d: usize, l: usize, nl: usize,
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
    fn tw15(ntt: &crate::zc::code::Ntt, l: usize, abs: usize) -> [F128; 15] {
        let mut tw = [F128::ZERO; 15];
        tw[0] = ntt.twiddle(l, abs);
        for s in 0..2 { tw[1 + s] = ntt.twiddle(l + 1, 2 * abs + s); }
        for s in 0..4 { tw[3 + s] = ntt.twiddle(l + 2, 4 * abs + s); }
        for s in 0..8 { tw[7 + s] = ntt.twiddle(l + 3, 8 * abs + s); }
        tw
    }

    /// Layers `l..stop` on one cache-resident block (absolute index `abs` at layer `l`), depth-first, serial: fused four-layer
    /// steps of the x86 tree's row kernel (single layers first while the count is not a multiple of four).
    fn dfs4(ntt: &crate::zc::code::Ntt, blk: &mut [F128], lanes: usize, l: usize, stop: usize, abs: usize) {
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
        unsafe { crate::zc::code::kern::fused4_range(blk.as_mut_ptr(), &tw, six, lanes, 0, six); }
        if rem > 4 { let sub = blk.len() / 16; for (s, c) in blk.chunks_mut(sub).enumerate() { dfs4(ntt, c, lanes, l + 4, stop, 16 * abs + s); } }
    }

    /// One pass over memory: layers `l..l+4` on every layer-`l` block of `region` with the fused four-layer row kernel (each row
    /// group = 16 rows at a stride of one sixteenth of the block), in parallel over (block, row range). With `src`, the rows are
    /// first loaded from `src` (same offsets; zero past its end), so the load and the four layers share the pass.
    fn pass4(ntt: &crate::zc::code::Ntt, region: &mut [F128], lanes: usize, log_d: usize, l: usize, abs_first: usize, src: Option<Src>) {
        pass4x(ntt, region, lanes, log_d, l, abs_first, src, false)
    }
    /// `pass4`; with `per_block`, every block is loaded from the start of `src` (the same coefficients in every block).
    #[allow(clippy::too_many_arguments)]
    pub fn pass4x(ntt: &crate::zc::code::Ntt, region: &mut [F128], lanes: usize, log_d: usize, l: usize, abs_first: usize, src: Option<Src>, per_block: bool) {
        use rayon::prelude::*;
        let rows = 1usize << (log_d - l);
        let bs = rows * lanes;
        let nblocks = region.len() / bs;
        let six = rows / 16;
        let chunk = six.min(32);
        let per = six / chunk;
        let base = region.as_mut_ptr() as usize;
        let tws: Vec<[F128; 15]> = (0..nblocks).map(|b| tw15(ntt, l, abs_first + b)).collect();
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
            unsafe { crate::zc::code::kern::fused4_range(blk, &tws[b], six, lanes, r0, r0 + chunk); }
        });
    }

    /// Two four-layer steps on 256-row strips whose working set fits in
    /// private cache. The first step pairs across the sixteen children;
    /// the second completes four layers inside each child before eviction.
    fn pass8(ntt: &crate::zc::code::Ntt, region: &mut [F128], lanes: usize, log_d: usize, l: usize, abs_first: usize, src: Option<Src>) {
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
            unsafe { crate::zc::code::kern::fused8_range(blk, &tws[b], span, lanes, r0, r0 + chunk); }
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
    pub fn ntt_fused(ntt: &crate::zc::code::Ntt, region: &mut [F128], lanes: usize, log_d: usize, start: usize, stop: usize,
                     abs_first: usize, src: Option<Src>) {
        ntt_fused_post(ntt, region, lanes, log_d, start, stop, abs_first, src, None)
    }
    /// `ntt_fused` with a hook: `post(cell offset in region, finished block)` runs on every cache-resident block right after its
    /// last layer (the block is still in cache: the level-0 commitment hashes its Merkle leaves there).
    #[allow(clippy::too_many_arguments)]
    pub fn ntt_fused_post(ntt: &crate::zc::code::Ntt, region: &mut [F128], lanes: usize, log_d: usize, start: usize, stop: usize,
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
        pub fn new(ntt: &crate::zc::code::Ntt, sb: usize, lanes: usize, log_d: usize) -> Self {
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
        pub unsafe fn finish(&self, ntt: &crate::zc::code::Ntt, g: usize, u: &mut [F128], l: &mut [F128], tail: &[F128], data: *mut F128) {
            use crate::zc::code::kern as N;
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
                N::add_scaled(l, &q1[..h * BLK], self.s2);
                if !tl.is_empty() { N::add_scaled(&mut l[..tl.len()], tl, self.s2); }
                N::add_scaled(l, x, self.s3);
                N::add_scaled(l, &q1[h * BLK..], self.s23);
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
    pub fn p1_from_memory(ntt: &crate::zc::code::Ntt, p1: &P1, z: &[F128], tail: &[F128], data: &mut [F128]) {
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

    /// As `dfs4`; `post(cell offset of the block in the region, block)` runs on every block of `hand` rows (16 or 256) right
    /// after its last layer. Sub-blocks of `par` cells are offered to idle workers.
    #[allow(clippy::too_many_arguments)]
    pub fn dfs4_post(ntt: &crate::zc::code::Ntt, blk: &mut [F128], lanes: usize, l: usize, stop: usize, abs: usize, off: usize, par: usize, hand: usize,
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
            if half == par { rayon::join(|| dfs4_post(ntt, a, lanes, l + 1, stop, 2 * abs, off, par, hand, post), || dfs4_post(ntt, b, lanes, l + 1, stop, 2 * abs + 1, off + half, par, hand, post)); }
            else { dfs4_post(ntt, a, lanes, l + 1, stop, 2 * abs, off, par, hand, post); dfs4_post(ntt, b, lanes, l + 1, stop, 2 * abs + 1, off + half, par, hand, post); }
            return;
        }
        let six = blk.len() / lanes / 16;
        let tw = tw15(ntt, l, abs);
        let t0 = prof::t0();
        // SAFETY: the block holds 16 * six rows of `lanes` cells
        if run { unsafe { crate::zc::code::kern::fused4_range(blk.as_mut_ptr(), &tw, six, lanes, 0, six); } }
        prof::add(prof::class(blk.len()), t0);
        if (mode == 3 || mode == 5) && big { return; }
        if rem == 4 { if hand == 16 { post(off, blk); } return; }
        let sub = blk.len() / 16;
        if sub == par { blk.par_chunks_mut(sub).enumerate().for_each(|(s, c)| dfs4_post(ntt, c, lanes, l + 4, stop, 16 * abs + s, off + s * sub, par, hand, post)); }
        else { for (s, c) in blk.chunks_mut(sub).enumerate() { dfs4_post(ntt, c, lanes, l + 4, stop, 16 * abs + s, off + s * sub, par, hand, post); } }
        // a block of 256 rows is handed over whole, once its sixteen sub-blocks are finished
        if rem == 8 && hand == 256 { post(off, blk); }
    }
    /// Pass 2: layers `l0..log_d` on every layer-`l0` block of `region` (absolute indices `abs_first..`), each block depth-first.
    /// `post` receives blocks of `hand` rows: 16, or 256 when a layer-`l0` block has at least 256 rows.
    #[allow(clippy::too_many_arguments)]
    pub fn p2(ntt: &crate::zc::code::Ntt, region: &mut [F128], lanes: usize, log_d: usize, l0: usize, abs_first: usize, par: usize, hand: usize,
              post: &(dyn Fn(usize, &[F128]) + Sync)) {
        use rayon::prelude::*;
        let bs = (1usize << (log_d - l0)) * lanes;
        assert!(region.len() % bs == 0);
        assert!(hand == 16 || (hand == 256 && log_d - l0 >= 8));
        region.par_chunks_mut(bs).enumerate().for_each(|(j, blk)| dfs4_post(ntt, blk, lanes, l0, log_d, abs_first + j, j * bs, par, hand, post));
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
    fn p2_why(log_d: usize, l0: usize) -> u8 {
        let n = rayon::current_num_threads();
        if log_d != l0 + 12 { 3 } else if n < 4 || n % 2 != 0 || !flock_core::ranked_pool_built() { 4 } else if !flock_core::owns_whole_pool() { 5 } else { 1 }
    }
    static P2_CFG: std::sync::LazyLock<[usize; 4]> = std::sync::LazyLock::new(|| [env_usize("ZC_P2_QDEPTH", 4).clamp(1, 60), env_usize("ZC_P2_HAND", 3), env_usize("ZC_P2_LOW", 0), env_usize("ZC_P2_STEAL", 1)]);
    /// Rows in the smallest block pass 2 hands to its `post` hook: a whole sub-block (256 rows) under the sibling-paired
    /// schedule when the consumer only hashes, 16 rows otherwise. Every hand-over is a whole number of these, aligned.
    pub fn p2_post_rows(log_d: usize, l0: usize) -> usize {
        if p2_split_enabled() && p2_why(log_d, l0) == 1 { if P2_CFG[1] == 3 { 256 } else { 16 } } else if log_d - l0 >= 8 { 256 } else { 16 }
    }
    pub fn p2_split(ntt: &crate::zc::code::Ntt, regions: &[P2Region], lanes: usize, log_d: usize, l0: usize) -> bool {
        use std::sync::atomic::{AtomicUsize, Ordering::*};
        let n = rayon::current_num_threads();
        let why = p2_why(log_d, l0);
        p2_sched_set(why);
        if why != 1 { return false; }
        let np = n / 2;
        let bs = (1usize << (log_d - l0)) * lanes; // cells per block
        let (sub, piece) = (bs / 16, bs / 256);
        assert!(regions.len() <= 2 && regions.iter().all(|r| r.cells % bs == 0 && r.cells / sub < (1 << 30)));
        let nblk: Vec<usize> = regions.iter().map(|r| r.cells / bs).collect();
        let total: usize = nblk.iter().sum();
        let [depth, hand, low, steal] = *P2_CFG;
        let rings: Vec<Ring> = (0..np).map(|_| Ring::new()).collect();
        let (next, done) = (AtomicUsize::new(0), AtomicUsize::new(0));
        let pdone: Vec<std::sync::atomic::AtomicBool> = (0..np).map(|_| std::sync::atomic::AtomicBool::new(false)).collect();
        let mode = p2_mode();
        const NEED3: u64 = 1 << 62;
        // one fused four-layer step on `blk` (a layer-`l` block with absolute index `abs`)
        let step = |blk: *mut F128, cells: usize, l: usize, abs: usize| {
            let run = match mode { 0 | 1 => true, 2 | 5 => false, 3 => prof::class(cells) == 0, 4 => prof::class(cells) != 0, _ => true };
            let t0 = prof::t0();
            // SAFETY: the caller owns the block (16 * six rows of `lanes` cells)
            if run { let tw = tw15(ntt, l, abs); unsafe { crate::zc::code::kern::fused4_range(blk, &tw, cells / lanes / 16, lanes, 0, cells / lanes / 16); } }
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
                    step(d.as_mut_ptr(), piece, l0 + 8, 16 * abs8 + k);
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
                    step(blk, bs, l0, abs);
                    if mode == 3 { continue; }
                    for s in 0..16 {
                        let c = unsafe { blk.add(s * sub) };
                        step(c, sub, l0 + 4, 16 * abs + s);
                        let item = ((reg as u64) << 61) | (b * 16 + s) as u64;
                        if (hand == 2 || (hand == 1 && q.len() <= low)) && q.try_push(item | NEED3, depth) { continue; }
                        for k in 0..16 { step(unsafe { c.add(k * piece) }, piece, l0 + 8, 256 * abs + 16 * s + k); }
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
    pub fn l0_lower_block3(ntt: &crate::zc::code::Ntt, data: &mut [F128], msg: Src, lanes: usize, log_d: usize) {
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
                crate::zc::code::kern::add_scaled(out, x1, scale);
                if st < msg.b.len() {
                    let take = len.min(msg.b.len() - st);
                    crate::zc::code::kern::add_scaled(&mut out[..take], &msg.b[st..st+take], scale);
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
