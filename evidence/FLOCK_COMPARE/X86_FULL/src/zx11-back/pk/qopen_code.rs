//! qopen_code: the Reed-Solomon code of Design Q on the prover side (novel polynomial basis on the vendored additive NTT).
//! UNPROVED prototype (packed Zook / Design Q have no proof).
//!
//! Conventions (identical to `qverify_code.rs` of the verifier worker where they overlap):
//!   standard basis beta_j = x^j (the integer 2^j); ambient dimension-`dim` point of index `a`:  L(a) = sum_j bit_j(a) beta_j  (a < 2^dim)
//!   What_j(y) = W_j(y) / W_j(beta_j),  W_0(y) = y,  W_{j+1}(y) = W_j(y) (W_j(y) + W_j(beta_j));  X_i(y) = prod_{j in bits(i)} What_j(y)
//!   `AdditiveNttF128::standard(dim).forward_transform_interleaved` of a coefficient array (rows = coefficient index, lanes = columns)
//!   gives at ambient row `a` the value  sum_i c_i X_i(L(a)).
//!
//! A level-s oracle (s >= 1) is the SPEC section 3.1 affine code  Enc_{d,K}: domain  beta_d + span(beta_<d), i.e. the UPPER half of the
//! ambient dimension-(d+1) domain, n = 2^d points. Design Q's level 0 is the union of sixteenths 6..15 of the ambient dimension-21
//! domain (`q_commit2.rs`): linear points, no beta_21 offset. Both are a `QDomain`: an ambient dimension and a list of aligned
//! power-of-two ranges (trees) of ambient indices; domain positions are numbered tree after tree, ascending in the ambient index
//! (the numbering of `qverify_code::Domain`, whose `affine: true, d` corresponds to `dim = d + 1` and trees shifted by `2^d`).
//!
//! Provided here: the code (`encode_upper_fast`, `encode_sixteenths`, scalar reference `encode_ref`, naive point evaluation), the
//! transposed transform `bas_combination` (sum_q zeta_q Bas(x_q) in the coefficient domain), and a small randomness source.
use crate::open_stat::dot;
use flock_core::field::F128;
use flock_core::ntt::AdditiveNttF128;

pub type F = F128;

#[inline]
pub fn xor(a: F, b: F) -> F { F { lo: a.lo ^ b.lo, hi: a.hi ^ b.hi } }

/// beta_j (the j-th standard basis vector).
pub fn beta(j: usize) -> F {
    assert!(j < 128);
    if j < 64 { F { lo: 1u64 << j, hi: 0 } } else { F { lo: 0, hi: 1u64 << (j - 64) } }
}

pub fn ceil_log2(x: usize) -> usize {
    if x <= 1 { 0 } else { (usize::BITS - (x - 1).leading_zeros()) as usize }
}

/// Zeroed allocation without touching the pages (the OS maps zero pages lazily).
pub fn zeroed_f128(n: usize) -> Vec<F> {
    use std::alloc::{Layout, alloc_zeroed, handle_alloc_error};
    if n == 0 { return Vec::new(); }
    let layout = Layout::array::<F>(n).unwrap();
    // SAFETY: F128 is two u64 (any bit pattern valid); the layout is the one `Vec` uses for `n` elements.
    unsafe {
        let p = alloc_zeroed(layout) as *mut F;
        if p.is_null() { handle_alloc_error(layout) }
        Vec::from_raw_parts(p, n, n)
    }
}

pub fn cells_as_bytes(x: &[F]) -> &[u8] {
    // SAFETY: F128 is repr(C) two u64 (little endian on the supported targets).
    unsafe { std::slice::from_raw_parts(x.as_ptr() as *const u8, x.len() * 16) }
}

pub fn f_from_bytes(b: &[u8]) -> F { F { lo: u64::from_le_bytes(b[..8].try_into().unwrap()), hi: u64::from_le_bytes(b[8..16].try_into().unwrap()) } }

// ---------------------------------------------------------------------------------------------------------------------------
// randomness
// ---------------------------------------------------------------------------------------------------------------------------

/// Prover randomness: BLAKE3 keyed XOF. `from_os` takes a fresh 32-byte seed from the OS; `from_seed` is for tests and reruns.
pub struct QRand { rdr: blake3::OutputReader }
impl QRand {
    pub fn from_seed(seed: [u8; 32]) -> Self {
        let mut h = blake3::Hasher::new_keyed(&seed);
        h.update(b"zook-qopen-rand-v0");
        Self { rdr: h.finalize_xof() }
    }
    pub fn from_os() -> Self {
        let mut s = [0u8; 32];
        { use std::io::Read; std::fs::File::open("/dev/urandom").and_then(|mut f| f.read_exact(&mut s)).expect("OS randomness"); } // E2E COPY: was getrandom::getrandom (crate not a dependency of the scratch tree)
        Self::from_seed(s)
    }
    pub fn fill(&mut self, buf: &mut [u8]) {
        if buf.len() >= (1 << 20) {
            // x86 port: large fills in parallel; the reader is seekable, so the bytes are exactly those of the sequential stream
            use rayon::prelude::*;
            let pos = self.rdr.position();
            let base = self.rdr.clone();
            buf.par_chunks_mut(1 << 16).enumerate().for_each(|(i, c)| { let mut r = base.clone(); r.set_position(pos + ((i as u64) << 16)); r.fill(c); });
            self.rdr.set_position(pos + buf.len() as u64);
        } else { self.rdr.fill(buf); }
    }
    pub fn f128(&mut self) -> F {
        let mut b = [0u8; 16];
        self.fill(&mut b);
        f_from_bytes(&b)
    }
    pub fn vec(&mut self, n: usize) -> Vec<F> {
        let mut v = zeroed_f128(n);
        // SAFETY: as `cells_as_bytes`.
        let b = unsafe { std::slice::from_raw_parts_mut(v.as_mut_ptr() as *mut u8, n * 16) };
        self.fill(b);
        v
    }
}

// ---------------------------------------------------------------------------------------------------------------------------
// domains
// ---------------------------------------------------------------------------------------------------------------------------

/// Evaluation domain: ambient dimension `dim` and a forest of aligned ranges `(start, len)` (len a power of two, `start` a multiple
/// of `len`, ascending) of ambient indices. One Merkle tree per range.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QDomain {
    pub dim: usize,
    pub trees: Vec<(usize, usize)>,
}

impl QDomain {
    /// SPEC affine domain of dimension `d`: the upper half of the ambient dimension `d + 1`.
    pub fn upper_half(d: usize) -> Self { Self { dim: d + 1, trees: vec![(1usize << d, 1usize << d)] } }
    /// Design Q level 0: sixteenths `first16..16` of the ambient dimension `dim` (first16 in {4,6,7,8}); trees are the aligned pieces.
    pub fn sixteenths(dim: usize, first16: usize) -> Self {
        let s = 1usize << (dim - 4);
        let trees = match first16 {
            8 => vec![(8 * s, 8 * s)],
            7 => vec![(7 * s, s), (8 * s, 8 * s)],
            6 => vec![(6 * s, 2 * s), (8 * s, 8 * s)],
            4 => vec![(4 * s, 4 * s), (8 * s, 8 * s)],
            _ => panic!("first16 must be one of 4, 6, 7, 8"),
        };
        Self { dim, trees }
    }
    pub fn n(&self) -> usize { self.trees.iter().map(|t| t.1).sum() }
    pub fn validate(&self) -> Result<(), String> {
        let mut end = 0usize;
        for &(s, l) in &self.trees {
            if !l.is_power_of_two() || s % l != 0 || s < end || s + l > (1usize << self.dim) { return Err(format!("bad tree ({s},{l}) in dimension {}", self.dim)); }
            end = s + l;
        }
        Ok(())
    }
    pub fn tree_offsets(&self) -> Vec<usize> {
        let mut o = 0;
        self.trees.iter().map(|t| { let r = o; o += t.1; r }).collect()
    }
    /// (tree, index inside the tree)
    pub fn locate(&self, pos: usize) -> (usize, usize) {
        let mut p = pos;
        for (t, &(_, l)) in self.trees.iter().enumerate() {
            if p < l { return (t, p); }
            p -= l;
        }
        panic!("position {pos} out of range (n = {})", self.n());
    }
    pub fn ambient(&self, pos: usize) -> usize {
        let (t, i) = self.locate(pos);
        self.trees[t].0 + i
    }
    pub fn point(&self, pos: usize) -> F { ambient_point(self.ambient(pos)) }
}

/// L(a) = sum_j bit_j(a) beta_j
pub fn ambient_point(a: usize) -> F { F { lo: a as u64, hi: 0 } }

// ---------------------------------------------------------------------------------------------------------------------------
// naive basis evaluation (the reference the fast code is tested against)
// ---------------------------------------------------------------------------------------------------------------------------

#[derive(Clone, Debug)]
pub struct BasisCtx { pub dim: usize, w_beta: Vec<F>, inv_norm: Vec<F> }

impl BasisCtx {
    pub fn new(dim: usize) -> Self {
        let mut w_beta: Vec<F> = Vec::with_capacity(dim);
        for j in 0..dim {
            let mut t = beta(j);
            for i in 0..j { t = t * (t + w_beta[i]); }
            assert!(!t.is_zero());
            w_beta.push(t);
        }
        let inv_norm = w_beta.iter().map(|w| w.inv()).collect();
        Self { dim, w_beta, inv_norm }
    }
    /// What_j(y), j < bits
    pub fn xhat(&self, y: F, bits: usize) -> Vec<F> {
        assert!(bits <= self.dim);
        let mut out = Vec::with_capacity(bits);
        let mut w = y;
        for i in 0..bits {
            out.push(w * self.inv_norm[i]);
            w = w * (w + self.w_beta[i]);
        }
        out
    }
    /// (X_i(y))_{i<k}
    pub fn bas(&self, k: usize, y: F) -> Vec<F> {
        assert!(k >= 1);
        let bits = ceil_log2(k);
        let xh = self.xhat(y, bits);
        let mut v = Vec::with_capacity(1 << bits);
        v.push(F::ONE);
        for x in xh.iter() {
            let len = v.len();
            for i in 0..len { let t = v[i] * *x; v.push(t); }
        }
        v.truncate(k);
        v
    }
}

// ---------------------------------------------------------------------------------------------------------------------------
// encoding
// ---------------------------------------------------------------------------------------------------------------------------

/// An encoded matrix indexed by ambient row (only the rows of the domain are valid).
pub struct Encoded { pub data: Vec<F>, pub lanes: usize }
impl Encoded {
    pub fn row(&self, a: usize) -> &[F] { &self.data[a * self.lanes..(a + 1) * self.lanes] }
}

/// complete layers `start_layer..dim` for the absolute layer-`start_layer` blocks `[b0, b1)` (tuned top layers, then cache-resident
/// deep sub-transforms), the structure of `q_commit2.rs`.
fn deep(ntt: &AdditiveNttF128, data: &mut [F], lanes: usize, dim: usize, start_layer: usize, b0: usize, b1: usize) {
    let split = 6usize.min(dim);
    if start_layer < split { crate::zc::ntt_range(&ntt, data, lanes, start_layer, split, b0, b1, 0); }
    let s = split.max(start_layer);
    let sub = lanes << (dim - s);
    let f = 1usize << (s - start_layer);
    for b in b0 * f..b1 * f {
        crate::zc::ntt_subtree(&ntt, &mut data[b * sub..(b + 1) * sub], lanes, s, s, dim, b);
    }
}

/// Encode `K = coeffs.len() / lanes` coefficient rows (row-major, `lanes` columns) on the affine domain of dimension `d`
/// (upper half of the ambient dimension `d + 1`). The returned buffer has `2^(d+1)` rows; only the upper half is written.
pub fn encode_upper_fast(coeffs: &[F], lanes: usize, d: usize) -> Encoded {
    let k = coeffs.len() / lanes;
    assert!(k >= 1 && coeffs.len() == k * lanes && k <= (1usize << d), "K = {k} must satisfy 1 <= K <= 2^d");
    let dim = d + 1;
    let ntt = AdditiveNttF128::standard(dim);
    let kb = ceil_log2(k);
    let l0 = dim - kb; // layers 0..l0 are copies (the coefficient array is zero above 2^kb)
    let (b0, b1) = (1usize << (l0 - 1), 1usize << l0);
    // x86 port: recycled buffer, only the upper half (the domain) is written and read; coefficient rows above K are zeroed here
    let mut data = crate::zc::uninit_cells((1usize << dim) * lanes);
    for b in b0..b1 {
        let blk = &mut data[(b << kb) * lanes..((b + 1) << kb) * lanes];
        let (head, tail) = blk.split_at_mut(k * lanes);
        crate::zc::par_copy(head, coeffs);
        crate::zc::par_zero(tail);
    }
    let top = lanes << (dim - l0);
    crate::zc::ntt_fused(&ntt, &mut data[b0 * top..b1 * top], lanes, dim, l0, dim, b0, None);
    Encoded { data, lanes }
}

/// `encode_upper_fast` together with the salted leaf hashes of the domain rows (x86): returns the encoded buffer and the flat
/// tree buffer with its `2^d` leaves filled (`leaf i = chunk CV of row_i || salt_i`; the caller fills the parents). The top four
/// layers and the coefficient load share one pass; every block is then finished depth-first and its leaves are hashed while they
/// are in the first-level cache. Same rows as `encode_upper_fast`, same leaves as `salted_tree`.
pub fn encode_upper_hashed(coeffs: &[F], lanes: usize, d: usize, salts: &[u8]) -> (Encoded, Vec<flock_core::merkle::Hash>) {
    let k = coeffs.len() / lanes;
    assert!(k >= 1 && coeffs.len() == k * lanes && k <= (1usize << d));
    let n = 1usize << d;
    assert!(salts.len() == if crate::zc::salted() { n * 16 } else { 0 } && (lanes * 16) % 64 == 0);
    let dim = d + 1;
    let ntt = AdditiveNttF128::standard(dim);
    let kb = ceil_log2(k);
    let l0 = dim - kb; // layers 0..l0 are copies (the coefficient array is zero above 2^kb)
    let (b0, b1) = (1usize << (l0 - 1), 1usize << l0);
    let mut data = crate::zc::uninit_cells((1usize << dim) * lanes);
    let top = lanes << (dim - l0);
    let mut tree = crate::zc::tree_buf(n);
    crate::zc::um("encode: NTT tables + buffers");
    let tp = crate::zc::SendPtr(tree.as_mut_ptr());
    let tp = &tp;
    let row = lanes * 16;
    let post = |off: usize, blk: &[F]| {
        let (r0, nr) = (off / lanes, blk.len() / lanes);
        // SAFETY: blocks are disjoint row ranges of the domain; leaves [r0, r0 + nr) belong to this block
        let out = unsafe { std::slice::from_raw_parts_mut(tp.0.add(r0), nr) };
        crate::zc::leaves_serial(cells_as_bytes(blk), row, crate::zc::salt_rows(salts, r0, nr), out);
    };
    let region = &mut data[b0 * top..b1 * top];
    let big = kb >= 8 && top * 16 > (4 << 20);
    if big {
        // one pass over memory: load (zero beyond the coefficients) and layers l0..l0+4 on every block
        crate::zc::pass4x(&ntt, region, lanes, dim, l0, b0, Some(crate::zc::Src::one(coeffs)), true);
        crate::zc::um("encode: load + 4 layers (pass4x)");
        crate::zc::p2(&ntt, region, lanes, dim, l0 + 4, b0 << 4, 0, &post);
    } else {
        for b in 0..b1 - b0 {
            let blk = &mut region[b * top..(b + 1) * top];
            let (head, tail) = blk.split_at_mut(k * lanes);
            crate::zc::par_copy(head, coeffs);
            crate::zc::par_zero(tail);
        }
        crate::zc::p2(&ntt, region, lanes, dim, l0, b0, top / 16, &post);
    }
    (Encoded { data, lanes }, tree)
}

/// Scalar reference of the full ambient forward transform (all `2^dim` rows). `coeffs` is zero-padded to `2^dim` rows.
pub fn encode_ref(coeffs: &[F], lanes: usize, dim: usize) -> Encoded {
    let k = coeffs.len() / lanes;
    assert!(k <= (1usize << dim));
    let ntt = AdditiveNttF128::standard(dim);
    let mut data = zeroed_f128((1usize << dim) * lanes);
    data[..coeffs.len()].copy_from_slice(coeffs);
    for layer in 0..dim {
        let bsz = 1usize << (dim - layer);
        let half = bsz / 2;
        for b in 0..(1usize << layer) {
            let tw = ntt.twiddle(layer, b);
            let base = b * bsz;
            for i in 0..half {
                for l in 0..lanes {
                    let u = data[(base + i) * lanes + l];
                    let v = data[(base + i + half) * lanes + l];
                    let nu = u + tw * v;
                    data[(base + i) * lanes + l] = nu;
                    data[(base + i + half) * lanes + l] = nu + v;
                }
            }
        }
    }
    Encoded { data, lanes }
}

/// Naive evaluation `sum_i c_i X_i(x)` of one column.
pub fn eval_naive(ctx: &BasisCtx, col: &[F], x: F) -> F { dot(col, &ctx.bas(col.len(), x)) }

/// Level-0 encoding on sixteenths `first16..16` of the ambient dimension `dim` (the logic of `q_commit2.rs::commit`, parameterised
/// by `dim`): the upper half is the message again after the copy layer; the extra sixteenths come from the lower half's top layers.
/// Requires `K <= 2^(dim-1)`. The returned buffer is ambient-indexed; only the chosen sixteenths are written.
pub fn encode_sixteenths(msg: &[F], lanes: usize, dim: usize, first16: usize) -> Encoded {
    let rows = msg.len() / lanes;
    let n = 1usize << dim;
    let h = n / 2;
    assert!(rows <= h && msg.len() == rows * lanes && dim >= 8);
    let ntt = AdditiveNttF128::standard(dim);
    let mut data = zeroed_f128(n * lanes);
    data[h * lanes..h * lanes + msg.len()].copy_from_slice(msg);
    if first16 < 8 {
        data[..msg.len()].copy_from_slice(msg);
        crate::zc::ntt_range(&ntt, &mut data, lanes, 1, 2, 0, 1, 0);
        if first16 >= 6 { crate::zc::ntt_range(&ntt, &mut data, lanes, 2, 3, 1, 2, 0); }
        if first16 == 7 { crate::zc::ntt_range(&ntt, &mut data, lanes, 3, 4, 3, 4, 0); }
    }
    deep(&ntt, &mut data, lanes, dim, 1, 1, 2);
    match first16 { 4 => deep(&ntt, &mut data, lanes, dim, 2, 1, 2), 6 => deep(&ntt, &mut data, lanes, dim, 3, 3, 4), 7 => deep(&ntt, &mut data, lanes, dim, 4, 7, 8), _ => {} }
    Encoded { data, lanes }
}

// ---------------------------------------------------------------------------------------------------------------------------
// transposed transform: sum_q zeta_q Bas(x_q) in the coefficient domain
// ---------------------------------------------------------------------------------------------------------------------------

/// `out[i] = sum_{(a, z) in pts} z * X_i(L(a))` for `i < k`, `a` an ambient index of dimension `dim` (repeated indices add).
/// Runs the transposed butterflies `(a, b) -> (a + b, t (a + b) + b)` from the last layer to the first, skipping blocks that are
/// still zero (the weights are sparse) and, at the top layers where the block's half is at least `k`, computing only the sums.
pub fn bas_combination(dim: usize, k: usize, pts: &[(usize, F)]) -> Vec<F> {
    let sparse_parallel = std::env::var("ZC_SPARSE_PAR").map(|v| v != "0").unwrap_or(true);
    bas_combination_impl(dim, k, pts, sparse_parallel)
}

/// R8 back end: the same transposed butterflies in a cache-blocked order. Chunks of 2^14 cells (256 KiB) up to the last one
/// that holds a point are zero-filled and taken through their fourteen bottom layers in ONE parallel region (inside a chunk
/// only the sub-blocks that hold a point are touched, as in the layer-by-layer loop); the remaining layers go through the
/// fused passes, restricted to the blocks that can be nonzero. Cells beyond the last chunk are never pre-zeroed: a fused
/// pass zero-fills the strips it is the first to touch. Every butterfly that is skipped has an all-zero block, so the
/// result is identical to `bas_combination_impl`'s loop (checked by `sparse_basis_selfcheck` and by the canonical proof).
fn bas_combination_blocked(dim: usize, k: usize, pts: &[(usize, F)]) -> Vec<F> {
    use rayon::prelude::*;
    const C: usize = 14;
    let ntt = AdditiveNttF128::standard(dim);
    let n = 1usize << dim;
    assert!(dim > C && k >= (1 << C) && k <= n);
    crate::zc::um("kupd: NTT tables (AdditiveNttF128::standard)");
    let mut sp: Vec<(usize, F)> = pts.to_vec();
    sp.sort_unstable_by_key(|x| x.0);
    let nch = match sp.last() { Some(&(a, _)) => { assert!(a < n); (a >> C) + 1 }, None => 1 };
    let mut w = crate::zc::uninit_cells(n);
    let dbg = std::env::var_os("ZC_BAS_T").is_some();
    let (tz, tl) = (std::sync::atomic::AtomicU64::new(0), std::sync::atomic::AtomicU64::new(0));
    {
        let ntt = &ntt;
        let sp = &sp;
        let (tz, tl) = (&tz, &tl);
        w[..nch << C].par_chunks_mut(1 << C).enumerate().for_each(|(ch, blk)| {
            let t0 = dbg.then(std::time::Instant::now);
            blk.fill(F::ZERO);
            if let Some(t) = t0 { tz.fetch_add(t.elapsed().as_nanos() as u64, std::sync::atomic::Ordering::Relaxed); }
            let t0 = dbg.then(std::time::Instant::now);
            let base = ch << C;
            let lo_i = sp.partition_point(|x| x.0 < base);
            let hi_i = sp.partition_point(|x| x.0 < base + (1 << C));
            let mine = &sp[lo_i..hi_i];
            if mine.is_empty() { return; }
            for &(a, z) in mine { blk[a - base] = blk[a - base] + z; }
            for sh in 1..=C {
                let half = 1usize << (sh - 1);
                let mut last = usize::MAX;
                for &(a, _) in mine {
                    let id = a >> sh;
                    if id == last { continue; }
                    last = id;
                    let off = (id << sh) - base;
                    let tw = ntt.twiddle(dim - sh, id);
                    let (lo, hi) = blk[off..off + (1 << sh)].split_at_mut(half);
                    if half < 16 {
                        for i in 0..half { let s = lo[i] + hi[i]; lo[i] = s; hi[i] = tw * s + hi[i]; }
                    } else {
                        for i in 0..half { lo[i] = lo[i] + hi[i]; }
                        flock_core::ntt::AdditiveNttF128::zook_add_scaled(hi, lo, tw);
                    }
                }
            }
            if let Some(t) = t0 { tl.fetch_add(t.elapsed().as_nanos() as u64, std::sync::atomic::Ordering::Relaxed); }
        });
    }
    if dbg { eprintln!("[bas-blocked] dim {dim} chunks {nch}: zero {:.3} ms cpu, layers {:.3} ms cpu", tz.load(std::sync::atomic::Ordering::Relaxed) as f64 / 1e6, tl.load(std::sync::atomic::Ordering::Relaxed) as f64 / 1e6); }
    crate::zc::um("kupd blocked: zero + 14 bottom layers per 2^14-cell chunk (one region)");
    // cells [0, extent) are initialised; everything beyond is not (and would be zero)
    let mut extent = nch << C;
    let mut layer = dim - C;
    while layer > 0 {
        layer -= 1;
        let g = 4.min(layer + 1);
        extent = tr_fused_lim(&ntt, &mut w, dim, layer, g, k, extent);
        layer -= g - 1;
        crate::zc::um("kupd blocked: fused pass over the nonzero blocks (tr_fused_lim)");
    }
    assert!(extent >= k);
    w.truncate(k);
    w
}

/// `tr_fused` on the blocks that start below `extent` (the others are all zero and stay zero). Cells at or beyond `extent`
/// are uninitialised: a strip that starts there is zero-filled by the task that owns it, before use. `extent` must be a
/// multiple of the strip length. Returns the new initialised extent (`extent` rounded up to the block length).
fn tr_fused_lim(ntt: &AdditiveNttF128, w: &mut [F], dim: usize, top: usize, g: usize, k: usize, extent: usize) -> usize {
    use rayon::prelude::*;
    let l0 = top + 1 - g;
    let bsz = 1usize << (dim - l0);
    let s_n = 1usize << g;
    let strip = bsz / s_n;
    assert!(extent % strip == 0 && extent > 0);
    let c = strip.min(256);
    let per = strip / c;
    let nblocks = extent.div_ceil(bsz);
    let wp = crate::zc::SendPtr(w.as_mut_ptr());
    let wp = &wp;
    (0..nblocks * per).into_par_iter().for_each(|task| {
        let (b, o) = (task / per, (task % per) * c);
        // SAFETY: task (b, o) owns cells [o, o + c) of every strip of block b
        let at = |j: usize| -> &mut [F] { unsafe { std::slice::from_raw_parts_mut(wp.0.add(b * bsz + j * strip + o), c) } };
        for j in 0..s_n { if b * bsz + j * strip >= extent { at(j).fill(F::ZERO); } }
        for t in (0..g).rev() {
            let span = s_n >> t;
            let hs = span >> 1;
            let sums_only = (1usize << (dim - (l0 + t) - 1)) >= k;
            for sb in 0..(1usize << t) {
                let tw = ntt.twiddle(l0 + t, (b << t) + sb);
                for j in 0..hs {
                    let (lo, hi) = (at(sb * span + j), at(sb * span + j + hs));
                    for i in 0..c { lo[i] = lo[i] + hi[i]; }
                    if !sums_only { flock_core::ntt::AdditiveNttF128::zook_add_scaled(hi, lo, tw); }
                }
            }
        }
    });
    nblocks * bsz
}

fn bas_combination_impl(dim: usize, k: usize, pts: &[(usize, F)], sparse_parallel: bool) -> Vec<F> {
    if dim > 14 && k >= (1 << 14) && sparse_parallel && crate::envflag("ZC_BAS_BLOCKED", true) { return bas_combination_blocked(dim, k, pts); }
    let dbg = std::env::var_os("ZC_BAS_T").is_some();
    let t0 = std::time::Instant::now();
    let ntt = AdditiveNttF128::standard(dim);
    let n = 1usize << dim;
    assert!(k >= 1 && k <= n);
    let t_ntt = t0.elapsed().as_secs_f64();
    crate::zc::um("kupd: NTT tables (AdditiveNttF128::standard)");
    let mut w = crate::zc::zeroed_cells(n);
    let t_zero = t0.elapsed().as_secs_f64();
    crate::zc::um("kupd: zero fill 2^dim cells");
    let mut t_layers: Vec<f64> = Vec::new();
    let mut ps: Vec<usize> = Vec::with_capacity(pts.len());
    for &(a, z) in pts { assert!(a < n); w[a] = w[a] + z; ps.push(a); }
    ps.sort_unstable();
    ps.dedup();
    let mut ids: Vec<usize> = Vec::new();
    let fuse = std::env::var("ZC_BAS_FUSE").map(|v| v != "0").unwrap_or(true);
    let mut layer = dim;
    // T12: the bottom seven layers (blocks of 2 to 128 cells) ran serially, one layer at a time (0.29 ms at level 1). Every
    // 128-cell block that holds a point is closed under them, so the active blocks go in one parallel region, each through its
    // seven layers. Same butterflies on the same cells; an all-zero sub-block is skipped, as it was (it would stay zero).
    const LOW: usize = 7;
    if dim > LOW + 1 && k > (1 << LOW) && n >= (1 << 14) && crate::envflag("ZC_BAS_LOW", true) {
        use rayon::prelude::*;
        let mut low_ids: Vec<usize> = ps.iter().map(|&p| p >> LOW).collect();
        low_ids.dedup();
        let wp = crate::zc::SendPtr(w.as_mut_ptr());
        let wp = &wp;
        let ntt = &ntt;
        low_ids.par_iter().with_min_len(4).for_each(|&b| {
            // SAFETY: block b is cells [b << LOW, (b + 1) << LOW); the ids are distinct
            let blk = unsafe { std::slice::from_raw_parts_mut(wp.0.add(b << LOW), 1 << LOW) };
            for sh in 1..=LOW {
                let (l, bsz) = (dim - sh, 1usize << sh);
                let half = bsz >> 1;
                for (sb, sub) in blk.chunks_mut(bsz).enumerate() {
                    if sub.iter().all(|x| x.is_zero()) { continue; }
                    let tw = ntt.twiddle(l, (b << (LOW - sh)) + sb);
                    let (lo, hi) = sub.split_at_mut(half);
                    for i in 0..half { let s = lo[i] + hi[i]; lo[i] = s; hi[i] = tw * s + hi[i]; }
                }
            }
        });
        layer = dim - LOW;
        crate::zc::um("kupd layers: bottom seven, one region over the active 128-cell blocks");
    }
    while layer > 0 {
        layer -= 1;
        if dbg { t_layers.push(t0.elapsed().as_secs_f64()); }
        let sh = dim - layer;
        let bsz = 1usize << sh;
        let half = bsz >> 1;
        // blocks of this layer that contain a nonzero weight
        ids.clear();
        let mut last = usize::MAX;
        for &p in &ps { let b = p >> sh; if b != last { ids.push(b); last = b; } }
        let dense = ids.len() * 4 >= (1usize << layer) * 3;
        // x86: a layer whose active blocks cover at least half of the domain also goes through the fused pass; the empty
        // blocks it then touches are zero and stay zero, so the result is identical (ZC_BAS_HALF=0 : measured no gain, off by default; ZC_BAS_HALF=1 enables)
        let half_dense = ids.len() * 2 >= (1usize << layer) && std::env::var("ZC_BAS_HALF").map(|v| v == "1").unwrap_or(false);
        if (dense || half_dense) && n >= (1 << 14) && fuse && half >= 64 {
            // x86 port: once a layer is dense every later one is (blocks only merge), so up to four of them go in one pass
            // over memory (strips of the lowest layer's block, a few KiB of every strip at a time)
            let g = 4.min(layer + 1);
            tr_fused(&ntt, &mut w, dim, layer, g, k);
            layer -= g - 1;
            crate::zc::um("kupd layers: fused dense pass (tr_fused)");
            continue;
        }
        if dense && n >= (1 << 14) {
            // x86 port: dense layer in parallel (blocks independent; large blocks split by rows)
            use rayon::prelude::*;
            let one = |b: usize, blk: &mut [F]| {
                let (lo, hi) = blk.split_at_mut(half);
                if half >= k { let kk = k.min(half); lo[..kk].par_chunks_mut(8192).zip(hi[..kk].par_chunks(8192)).for_each(|(l, h)| for i in 0..l.len() { l[i] = l[i] + h[i]; }); }
                else {
                    let tw = ntt.twiddle(layer, b);
                    lo.par_chunks_mut(4096).zip(hi.par_chunks_mut(4096)).for_each(|(l, h)| {
                        // lo += hi; hi += tw * lo   (the x86 tree's vector scaled add)
                        for i in 0..l.len() { l[i] = l[i] + h[i]; }
                        flock_core::ntt::AdditiveNttF128::zook_add_scaled(h, l, tw);
                    });
                }
            };
            w.par_chunks_mut(bsz).enumerate().for_each(|(b, blk)| one(b, blk));
            crate::zc::um("kupd layers: dense parallel (one region per layer)");
            continue;
        }
        if !dense && (ids.len() >= 8 || sparse_parallel) && bsz >= 256 {
            // x86 port: sparse layer in parallel over the (distinct, hence disjoint) blocks that hold a nonzero weight
            use rayon::prelude::*;
            let wp = crate::zc::SendPtr(w.as_mut_ptr());
            let wp = &wp;
            ids.par_iter().for_each(|&b| {
                // SAFETY: block b is cells [b * bsz, (b + 1) * bsz); the ids are distinct
                let blk = unsafe { std::slice::from_raw_parts_mut(wp.0.add(b * bsz), bsz) };
                let (lo, hi) = blk.split_at_mut(half);
                if sparse_parallel {
                    // A small number of active blocks can still contain millions of cells.
                    // Split their disjoint halves into row chunks, as in the dense path,
                    // rather than falling back to serial scalar multiplication below.
                    if half >= k {
                        let kk = k.min(half);
                        lo[..kk].par_chunks_mut(8192).zip(hi[..kk].par_chunks(8192)).for_each(|(l, h)| {
                            for i in 0..l.len() { l[i] = l[i] + h[i]; }
                        });
                    } else {
                        let tw = ntt.twiddle(layer, b);
                        lo.par_chunks_mut(4096).zip(hi.par_chunks_mut(4096)).for_each(|(l, h)| {
                            for i in 0..l.len() { l[i] = l[i] + h[i]; }
                            flock_core::ntt::AdditiveNttF128::zook_add_scaled(h, l, tw);
                        });
                    }
                } else if half >= k { for i in 0..k.min(half) { lo[i] = lo[i] + hi[i]; } }
                else { let tw = ntt.twiddle(layer, b); for i in 0..half { lo[i] = lo[i] + hi[i]; } flock_core::ntt::AdditiveNttF128::zook_add_scaled(hi, lo, tw); }
            });
            crate::zc::um(if bsz >= (1 << 13) { "kupd layers: sparse parallel, blocks >= 2^13 (one region per layer)" } else { "kupd layers: sparse parallel, blocks 2^8..2^12 (one region per layer)" });
            continue;
        }
        let nb = if dense { 1usize << layer } else { ids.len() };
        for bi in 0..nb {
            let b = if dense { bi } else { ids[bi] };
            let base = b * bsz;
            if half >= k {
                for i in 0..k.min(half) { w[base + i] = w[base + i] + w[base + i + half]; }
            } else {
                let tw = ntt.twiddle(layer, b);
                let (lo, hi) = w[base..base + bsz].split_at_mut(half);
                for i in 0..half {
                    let s = lo[i] + hi[i];
                    lo[i] = s;
                    hi[i] = tw * s + hi[i];
                }
            }
        }
        crate::zc::um("kupd layers: serial (blocks < 2^8)");
    }
    w.truncate(k);
    if dbg { eprintln!("[bas] dim {dim} k {k} pts {}: ntt {:.2} ms, zero {:.2} ms, layers at ms {:?}, end {:.2} ms", pts.len(), t_ntt * 1e3, (t_zero - t_ntt) * 1e3, t_layers.iter().map(|x| (x * 1e4).round() / 10.0).collect::<Vec<_>>(), t0.elapsed().as_secs_f64() * 1e3); }
    w
}

/// Explicit differential oracle for the sparse parallel transposed-transform candidate.
/// Available outside `cfg(test)` so the standalone benchmark can run it without
/// compiling unrelated historical unit-test modules.
/// Transposed layers `top, top - 1, .., top + 1 - g` (in that order) on every block of layer `top + 1 - g`, one pass: the block
/// is cut into `2^g` strips (the half-blocks of layer `top`), and a few KiB of every strip are taken through all `g` layers
/// before the next few. Same values as the layer-by-layer loop (`half >= k`: sums only, as there).
fn tr_fused(ntt: &AdditiveNttF128, w: &mut [F], dim: usize, top: usize, g: usize, k: usize) {
    use rayon::prelude::*;
    let l0 = top + 1 - g;
    let bsz = 1usize << (dim - l0);
    let s_n = 1usize << g;
    let strip = bsz / s_n;
    let c = strip.min(256);
    let per = strip / c;
    let nblocks = 1usize << l0;
    let wp = crate::zc::SendPtr(w.as_mut_ptr());
    let wp = &wp;
    (0..nblocks * per).into_par_iter().for_each(|task| {
        let (b, o) = (task / per, (task % per) * c);
        // SAFETY: task (b, o) owns cells [o, o + c) of every strip of block b
        let at = |j: usize| -> &mut [F] { unsafe { std::slice::from_raw_parts_mut(wp.0.add(b * bsz + j * strip + o), c) } };
        for t in (0..g).rev() {
            let span = s_n >> t;
            let hs = span >> 1;
            let sums_only = (1usize << (dim - (l0 + t) - 1)) >= k;
            for sb in 0..(1usize << t) {
                let tw = ntt.twiddle(l0 + t, (b << t) + sb);
                for j in 0..hs {
                    let (lo, hi) = (at(sb * span + j), at(sb * span + j + hs));
                    for i in 0..c { lo[i] = lo[i] + hi[i]; }
                    if !sums_only { flock_core::ntt::AdditiveNttF128::zook_add_scaled(hi, lo, tw); }
                }
            }
        }
    });
}

pub fn sparse_basis_selfcheck() {
    // many points: the dense layers go through the fused passes (groups of four, three and one layer)
    {
        let mut rng = QRand::from_seed([92; 32]);
        for &(dim, k, npts) in &[(16usize, 40_000usize, 300usize), (15, 9_000, 200), (14, 16_384, 150)] {
            let n = 1usize << dim;
            let pts: Vec<(usize, F)> = (0..npts).map(|_| { let mut b = [0u8; 8]; rng.fill(&mut b); ((u64::from_le_bytes(b) as usize) % n, rng.f128()) }).collect();
            let got = bas_combination_impl(dim, k, &pts, true);
            let ctx = BasisCtx::new(dim);
            let mut want = vec![F::ZERO; k];
            for &(a, z) in &pts {
                let basis = ctx.bas(k, ambient_point(a));
                for i in 0..k { want[i] += z * basis[i]; }
            }
            assert_eq!(got, want, "fused dense layers vs basis definition: dim={dim}, k={k}");
        }
        println!("fused dense transposed layers: 3 shapes PASS against the scalar basis definition");
    }

    let mut rng = QRand::from_seed([91; 32]);
    // A few active blocks: exercises the formerly serial branch, multi-chunk
    // blocks, duplicate indices, and the truncated (half >= k) sum-only path.
    for &(dim, k) in &[(12usize, 333usize), (15, 12_345), (16, 7_123)] {
        let n = 1usize << dim;
        let pts = vec![
            (n / 2 + 3, rng.f128()),
            (n / 2 + 3, rng.f128()),
            (3 * n / 4 + 17, rng.f128()),
            (n - 1, rng.f128()),
        ];
        let got = bas_combination_impl(dim, k, &pts, true);
        let old = bas_combination_impl(dim, k, &pts, false);
        assert_eq!(got, old, "split vs legacy: dim={dim}, k={k}");
        let ctx = BasisCtx::new(dim);
        let mut want = vec![F::ZERO; k];
        for &(a, z) in &pts {
            let basis = ctx.bas(k, ambient_point(a));
            for i in 0..k { want[i] += z * basis[i]; }
        }
        assert_eq!(got, want, "split vs basis definition: dim={dim}, k={k}");
    }
    println!("sparse basis differential oracle: 3 shapes PASS (legacy and scalar basis definition)");
}

#[cfg(test)]
mod tests {
    use super::*;

    fn rnd_vec(r: &mut QRand, n: usize) -> Vec<F> { r.vec(n) }

    #[test]
    fn sparse_basis_split_parallel_matches_legacy_and_naive() {
        sparse_basis_selfcheck();
    }

    /// The fast upper-half encoder equals the scalar reference transform on every upper row, and the naive basis evaluation.
    #[test]
    fn upper_half_fast_ref_naive_agree() {
        let mut r = QRand::from_seed([1; 32]);
        for &(d, k, lanes) in &[(4usize, 5usize, 2usize), (6, 40, 4), (7, 128, 1), (8, 33, 3), (9, 100, 4), (10, 700, 2), (11, 1500, 4)] {
            let coeffs = rnd_vec(&mut r, k * lanes);
            let fast = encode_upper_fast(&coeffs, lanes, d);
            let refe = encode_ref(&coeffs, lanes, d + 1);
            for a in (1usize << d)..(1usize << (d + 1)) { assert_eq!(fast.row(a), refe.row(a), "d={d} k={k} lanes={lanes} a={a}"); }
            let ctx = BasisCtx::new(d + 1);
            for &a in &[1usize << d, (1 << d) + 1, (1 << d) + (1 << (d - 1)) + 3, (2 << d) - 1] {
                for l in 0..lanes {
                    let col: Vec<F> = (0..k).map(|i| coeffs[i * lanes + l]).collect();
                    assert_eq!(fast.row(a)[l], eval_naive(&ctx, &col, ambient_point(a)), "naive d={d} a={a}");
                }
            }
        }
    }

    /// Level-0 sixteenths encoder equals the full ambient transform on the chosen sixteenths, for every first16.
    #[test]
    fn sixteenths_equal_full_ambient_transform() {
        let mut r = QRand::from_seed([2; 32]);
        for &(dim, rows, lanes) in &[(8usize, 100usize, 2usize), (9, 200, 4), (10, 400, 2), (12, 2000, 4)] {
            let msg = rnd_vec(&mut r, rows * lanes);
            let full = encode_ref(&msg, lanes, dim);
            for first16 in [4usize, 6, 7, 8] {
                let enc = encode_sixteenths(&msg, lanes, dim, first16);
                let s = 1usize << (dim - 4);
                for a in first16 * s..(1usize << dim) { assert_eq!(enc.row(a), full.row(a), "dim={dim} first16={first16} a={a}"); }
            }
        }
    }

    /// Transposed transform equals the naive sum of basis vectors (duplicates add, zero weights, boundary indices).
    #[test]
    fn bas_combination_matches_naive() {
        let mut r = QRand::from_seed([3; 32]);
        for &(dim, k) in &[(5usize, 7usize), (8, 100), (9, 256), (10, 300), (11, 1030), (12, 2000)] {
            let ctx = BasisCtx::new(dim);
            let n = 1usize << dim;
            let mut pts: Vec<(usize, F)> = Vec::new();
            for q in 0..9 { let a = (r.f128().lo as usize) % n; pts.push((a, r.f128())); if q == 3 { pts.push((a, r.f128())); } }
            pts.push((n - 1, r.f128()));
            pts.push((0, r.f128()));
            let got = bas_combination(dim, k, &pts);
            let mut want = vec![F::ZERO; k];
            for &(a, z) in &pts {
                let b = ctx.bas(k, ambient_point(a));
                for i in 0..k { want[i] = want[i] + z * b[i]; }
            }
            assert_eq!(got, want, "dim={dim} k={k}");
        }
        // dense regime (many queries)
        let dim = 7; let n = 1usize << dim; let ctx = BasisCtx::new(dim);
        let pts: Vec<(usize, F)> = (0..n).map(|a| (a, r.f128())).collect();
        let got = bas_combination(dim, 50, &pts);
        let mut want = vec![F::ZERO; 50];
        for &(a, z) in &pts { let b = ctx.bas(50, ambient_point(a)); for i in 0..50 { want[i] = want[i] + z * b[i]; } }
        assert_eq!(got, want);
    }

    /// The shapes of levels 2 and 3 of Design Q (16 lanes, K = 3199 at d = 14 and K = 318 at d = 11) against the scalar transform.
    #[test]
    fn design_q_later_level_shapes_fast_equals_ref() {
        let mut r = QRand::from_seed([8; 32]);
        for &(d, k) in &[(14usize, 3199usize), (11, 318), (13, 1000)] {
            let coeffs = r.vec(k * 16);
            let fast = encode_upper_fast(&coeffs, 16, d);
            let refe = encode_ref(&coeffs, 16, d + 1);
            for a in (1usize << d)..(1usize << (d + 1)) { assert_eq!(fast.row(a), refe.row(a), "d={d} a={a}"); }
        }
    }

    #[test]
    fn domain_numbering() {
        let d = QDomain::sixteenths(21, 6);
        d.validate().unwrap();
        assert_eq!(d.n(), 1_310_720);
        assert_eq!(d.ambient(0), 6 << 17);
        assert_eq!(d.ambient((2 << 17) - 1), (8 << 17) - 1);
        assert_eq!(d.ambient(2 << 17), 8 << 17);
        assert_eq!(d.ambient(d.n() - 1), (1 << 21) - 1);
        let u = QDomain::upper_half(18);
        assert_eq!(u.n(), 1 << 18);
        assert_eq!(u.ambient(0), 1 << 18);
        // affine point = beta_d + sum bits (the SPEC form)
        assert_eq!(u.point(5), xor(beta(18), ambient_point(5)));
    }
}
