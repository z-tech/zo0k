//! Masked-vector opening over GF(2^128). See DESIGN.md for the protocol, the
//! transcript order, the zero-knowledge argument and the soundness terms.
//! This is a new construction without a published security proof.
use crate::code::{accumulate_points, ceil_log2, encode, evaluate, point, MAX_LOG};
use crate::field::{as_bytes, dot, dot_sums, from_bytes_vec, F128};
use crate::merkle::{cap_log, check_path, hash_rows, leaf_hash, path_len, root_from_cap, Tree};
use crate::sha::{sha256, Hash, Rng};
use std::sync::OnceLock;

pub const DEFAULT_SEC: u32 = 110;
pub const MAGIC: &[u8; 4] = b"BZ3\x01";
/// Witness columns in the first commitment; the mask adds as many again.
pub const WCOLS: usize = 8;
/// Columns of the second (folded) commitment.
pub const COLS1: usize = 16;
const ROUNDS0: usize = 3; // log2(WCOLS)
const ROUNDS1: usize = 4; // log2(COLS1)
const MAX_PAD: usize = 256;

type Result<T> = std::result::Result<T, String>;

#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Triple {
    pub left: u32,
    pub right: u32,
    pub output: u32,
}

/// Target bits per round; `BZ3_SEC` overrides the default for experiments.
pub fn security_bits() -> u32 {
    static SEC: OnceLock<u32> = OnceLock::new();
    *SEC.get_or_init(|| {
        std::env::var("BZ3_SEC")
            .ok()
            .and_then(|v| v.parse().ok())
            .filter(|s| (1..=200).contains(s))
            .unwrap_or(DEFAULT_SEC)
    })
}

/// Queries so that ((1+rate)/2)^t <= 2^-sec, plus one.
fn queries(sec: u32, len: usize, log: usize) -> usize {
    let rate = len as f64 / (1u64 << log) as f64;
    (f64::from(sec) / -((1.0 + rate) / 2.0).log2()).ceil() as usize + 1
}

/// Public shape derived from (n, triples, members, sec).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Layout {
    pub sec: u32,
    pub n: usize,
    /// (input, output) index pairs with output = input^2.
    pub squares: Vec<(u32, u32)>,
    /// Triples with left != right, in order.
    pub general: Vec<Triple>,
    pub chain_base: usize,
    pub gen_base: usize,
    pub sq_base: usize,
    /// Message coefficients per witness column.
    pub l0: usize,
    /// Random pad coefficients per witness column.
    pub p0: usize,
    /// l0 + p0.
    pub m0: usize,
    pub d0: usize,
    pub t0: usize,
    pub l1: usize,
    pub d1: usize,
    pub t1: usize,
}
impl Layout {
    pub fn new(n: usize, triples: &[Triple], members: &[u32], sec: u32) -> Result<Self> {
        if n == 0 || n > 1 << 24 || triples.len() > 1 << 20 || members.len() > 1 << 20 {
            return Err("statement size bounds".into());
        }
        if triples
            .iter()
            .any(|t| [t.left, t.right, t.output].iter().any(|&i| i as usize >= n))
        {
            return Err("triple index out of range".into());
        }
        if members.iter().any(|&m| m as usize >= n) || members.windows(2).any(|w| w[0] >= w[1]) {
            return Err("member indices must be strictly increasing and in range".into());
        }
        let chain_base = n;
        let gen_base = chain_base + 15 * members.len();
        let general: Vec<_> = triples
            .iter()
            .copied()
            .filter(|t| t.left != t.right)
            .collect();
        let sq_base = gen_base + 2 * general.len();
        let mut squares: Vec<_> = triples
            .iter()
            .filter(|t| t.left == t.right)
            .map(|t| (t.left, t.output))
            .collect();
        for (k, &m) in members.iter().enumerate() {
            let cell = |e: usize| (chain_base + 15 * k + e) as u32;
            squares.push((m, cell(0)));
            squares.extend((0..14).map(|e| (cell(e), cell(e + 1))));
            squares.push((cell(14), m));
        }
        let used = sq_base + 2;
        let l0 = used.div_ceil(WCOLS).div_ceil(MAX_PAD) * MAX_PAD;
        // The domain is fixed from the largest pad, so shrinking the pad only lowers the rate.
        let d0 = ceil_log2(4 * (l0 + MAX_PAD));
        let p0 = queries(sec, l0 + MAX_PAD, d0) + 8;
        if sec == 0 || p0 > MAX_PAD || d0 > MAX_LOG {
            return Err("unsupported security level or size".into());
        }
        let m0 = l0 + p0;
        let l1 = m0.div_ceil(COLS1);
        let d1 = ceil_log2(8 * l1);
        Ok(Self {
            sec,
            n,
            squares,
            general,
            chain_base,
            gen_base,
            sq_base,
            l0,
            p0,
            m0,
            d0,
            t0: queries(sec, m0, d0),
            l1,
            d1,
            t1: queries(sec, l1, d1),
        })
    }
    /// Bytes of one opened row including its Merkle path.
    fn open0(&self) -> usize {
        2 * WCOLS * 16 + path_len(self.d0)
    }
    fn open1(&self) -> usize {
        COLS1 * 16 + path_len(self.d1)
    }
    /// (label, bytes) of every proof section, in wire order.
    pub fn sections(&self) -> Vec<(&'static str, usize)> {
        vec![
            ("magic", 4),
            ("product responses", 16 * (1 + self.general.len())),
            ("mask inner product", 16),
            ("stage-0 sumcheck", 32 * ROUNDS0),
            ("stage-1 root", 32),
            ("stage-0 cap", 32 << cap_log(self.d0)),
            ("stage-0 queries", self.t0 * self.open0()),
            ("stage-1 sumcheck", 32 * ROUNDS1),
            ("final vector", 16 * self.l1),
            ("stage-1 cap", 32 << cap_log(self.d1)),
            ("stage-1 queries", self.t1 * self.open1()),
        ]
    }
    pub fn proof_len(&self) -> usize {
        self.sections().iter().map(|s| s.1).sum()
    }
}

struct Transcript(Hash);
impl Transcript {
    fn absorb(&mut self, label: &[u8], data: &[u8]) {
        self.0 = sha256(&[
            &self.0,
            &(label.len() as u64).to_le_bytes(),
            label,
            &(data.len() as u64).to_le_bytes(),
            data,
        ]);
    }
    fn bytes(&self, label: &[u8], index: usize) -> Hash {
        sha256(&[
            &self.0,
            b"challenge",
            &(label.len() as u64).to_le_bytes(),
            label,
            &(index as u64).to_le_bytes(),
        ])
    }
    fn field(&self, label: &[u8], index: usize) -> F128 {
        F128::from_bytes(self.bytes(label, index)[..16].try_into().unwrap())
    }
    fn fields(&self, label: &[u8], count: usize) -> Vec<F128> {
        (0..count).map(|i| self.field(label, i)).collect()
    }
    fn index(&self, label: &[u8], index: usize, log: usize) -> usize {
        let x = u64::from_le_bytes(self.bytes(label, index)[..8].try_into().unwrap());
        (x & ((1u64 << log) - 1)) as usize
    }
    /// Binds the complete public statement before any challenge.
    fn start(
        lay: &Layout,
        triples: &[Triple],
        members: &[u32],
        root: &Hash,
        form: &[F128],
        target: F128,
        context: &[u8],
    ) -> Self {
        let header: Vec<u8> = [
            lay.sec as usize,
            lay.n,
            triples.len(),
            members.len(),
            lay.l0,
            lay.p0,
            lay.d0,
            lay.t0,
            lay.l1,
            lay.d1,
            lay.t1,
        ]
        .iter()
        .flat_map(|x| (*x as u64).to_le_bytes())
        .collect();
        let mut tr = Self(sha256(&[b"bizook3/masked-opening/v1", MAGIC, &header]));
        let raw: Vec<u8> = triples
            .iter()
            .flat_map(|t| [t.left, t.right, t.output])
            .flat_map(u32::to_le_bytes)
            .collect();
        tr.absorb(b"triples", &raw);
        let raw: Vec<u8> = members.iter().flat_map(|m| m.to_le_bytes()).collect();
        tr.absorb(b"members", &raw);
        tr.absorb(b"root", root);
        tr.absorb(b"form", &sha256(&[as_bytes(form)]));
        tr.absorb(b"target", &target.to_bytes());
        tr.absorb(b"context", context);
        tr
    }
}

/// All linear relations on the extended witness, batched into one form and target.
fn batch(
    lay: &Layout,
    form: &[F128],
    target: F128,
    t: F128,
    mu: &[F128],
    eta: &[F128],
    z_sq: F128,
    z_gen: &[F128],
) -> (Vec<F128>, F128) {
    let mut a = vec![F128::ZERO; WCOLS * lay.l0];
    // R0: <form, w> = target.
    for (x, f) in a.iter_mut().zip(form) {
        *x = eta[0] * *f;
    }
    let mut b = eta[0] * target;
    // R1: rho + t * sum mu_j W[in_j] = z_sq.   R2: sigma + t^2 * sum mu_j^2 W[out_j] = z_sq^2.
    let (s1, s2) = (eta[1] * t, eta[2] * t.square());
    a[lay.sq_base] += eta[1];
    a[lay.sq_base + 1] += eta[2];
    for (&(input, output), &m) in lay.squares.iter().zip(mu) {
        a[input as usize] += s1 * m;
        a[output as usize] += s2 * m.square();
    }
    b += eta[1] * z_sq + eta[2] * z_sq.square();
    // R3: rho_k + t * W[left] = z_k.   R4: pi_k + t * W[output] + z_k * W[right] = 0.
    for (k, tr) in lay.general.iter().enumerate() {
        let (e3, e4) = (eta[3 + 2 * k], eta[4 + 2 * k]);
        a[lay.gen_base + 2 * k] += e3;
        a[tr.left as usize] += e3 * t;
        b += e3 * z_gen[k];
        a[lay.gen_base + 2 * k + 1] += e4;
        a[tr.output as usize] += e4 * t;
        a[tr.right as usize] += e4 * z_gen[k];
    }
    (a, b)
}
fn relation_count(lay: &Layout) -> usize {
    3 + 2 * lay.general.len()
}
/// Kernel on the 8 x m0 coefficient grid: the batched form on message positions, zero on pads.
fn kernel0(lay: &Layout, abar: &[F128]) -> Vec<F128> {
    let mut k = vec![F128::ZERO; WCOLS * lay.m0];
    for c in 0..WCOLS {
        k[c * lay.m0..c * lay.m0 + lay.l0].copy_from_slice(&abar[c * lay.l0..(c + 1) * lay.l0]);
    }
    k
}
/// Prover message of one sumcheck round: (h(0), leading coefficient).
fn round_message(v: &[F128], k: &[F128]) -> (F128, F128) {
    let h = v.len() / 2;
    (
        dot(&v[..h], &k[..h]),
        dot_sums(&v[..h], &v[h..], &k[..h], &k[h..]),
    )
}
/// Fold the top variable: v <- v_lo + g * (v_lo + v_hi).
fn fold(v: &mut Vec<F128>, g: F128) {
    let h = v.len() / 2;
    let (lo, hi) = v.split_at_mut(h);
    for (a, b) in lo.iter_mut().zip(hi.iter()) {
        *a = *a + g * (*a + *b);
    }
    v.truncate(h);
}
/// Weights of the columns after folding with `g` (first challenge = top index bit).
fn eq_weights(g: &[F128]) -> Vec<F128> {
    g.iter().fold(vec![F128::ONE], |w, &x| {
        w.iter()
            .flat_map(|&y| [y * (F128::ONE + x), y * x])
            .collect()
    })
}

/// Prover state after commitment. One opening per commitment.
pub struct Committed {
    pub layout: Layout,
    triples: Vec<Triple>,
    members: Vec<u32>,
    w: Vec<F128>,               // 8 * l0 extended witness
    pads: Vec<F128>,            // 8 * p0
    r: Vec<F128>,               // 8 * m0 mask coefficients
    pub(crate) code: Vec<F128>, // 16 columns of 2^d0 values
    pub(crate) tree: Tree,
    used: bool,
}
impl Committed {
    pub fn root(&self) -> Hash {
        self.tree.root()
    }
}

pub fn commit(w: &[F128], triples: &[Triple], members: &[u32]) -> Result<Committed> {
    commit_with(
        w,
        triples,
        members,
        security_bits(),
        &mut Rng::from_os()?,
        true,
    )
}
/// `check = false` skips the honest-witness checks; for negative tests only.
#[doc(hidden)]
pub fn commit_with(
    witness: &[F128],
    triples: &[Triple],
    members: &[u32],
    sec: u32,
    rng: &mut Rng,
    check: bool,
) -> Result<Committed> {
    let lay = Layout::new(witness.len(), triples, members, sec)?;
    let mut w = vec![F128::ZERO; WCOLS * lay.l0];
    w[..lay.n].copy_from_slice(witness);
    for (k, &m) in members.iter().enumerate() {
        let mut s = w[m as usize];
        for e in 0..15 {
            s = s.square();
            w[lay.chain_base + 15 * k + e] = s;
        }
        if check && s.square() != w[m as usize] {
            return Err("member outside GF(2^16)".into());
        }
    }
    if check
        && triples
            .iter()
            .any(|t| w[t.left as usize] * w[t.right as usize] != w[t.output as usize])
    {
        return Err("false product".into());
    }
    let aux = rng.fields(lay.general.len() + 1);
    for (k, t) in lay.general.iter().enumerate() {
        w[lay.gen_base + 2 * k] = aux[k];
        w[lay.gen_base + 2 * k + 1] = aux[k] * w[t.right as usize];
    }
    let rho = aux[lay.general.len()];
    w[lay.sq_base] = rho;
    w[lay.sq_base + 1] = rho.square();
    let pads = rng.fields(WCOLS * lay.p0);
    let r = rng.fields(WCOLS * lay.m0);
    let rows = 1usize << lay.d0;
    let mut code = vec![F128::ZERO; 2 * WCOLS * rows];
    crate::work::chunks(&mut code, rows, 1 << 17, |c, out| {
        if c < WCOLS {
            let parts = [
                &w[c * lay.l0..(c + 1) * lay.l0],
                &pads[c * lay.p0..(c + 1) * lay.p0],
            ];
            encode(&parts, lay.d0, out);
        } else {
            encode(
                &[&r[(c - WCOLS) * lay.m0..(c - WCOLS + 1) * lay.m0]],
                lay.d0,
                out,
            );
        }
    });
    let tree = Tree::build(hash_rows(0, lay.d0, 2 * WCOLS, &code));
    Ok(Committed {
        layout: lay,
        triples: triples.to_vec(),
        members: members.to_vec(),
        w,
        pads,
        r,
        code,
        tree,
        used: false,
    })
}

impl Committed {
    pub fn prove(&mut self, form: &[F128], target: F128, context: &[u8]) -> Result<Vec<u8>> {
        self.prove_with(form, target, context, true)
    }
    /// `check = false` skips the honest-claim check; for negative tests only.
    #[doc(hidden)]
    pub fn prove_with(
        &mut self,
        form: &[F128],
        target: F128,
        context: &[u8],
        check: bool,
    ) -> Result<Vec<u8>> {
        if self.used {
            return Err("commitment already opened".into());
        }
        self.used = true;
        let lay = &self.layout;
        if form.len() != lay.n {
            return Err("form length".into());
        }
        if check && dot(form, &self.w[..lay.n]) != target {
            return Err("false linear claim".into());
        }
        let root = self.tree.root();
        let mut tr = Transcript::start(
            lay,
            &self.triples,
            &self.members,
            &root,
            form,
            target,
            context,
        );
        let mut proof = Vec::with_capacity(lay.proof_len());
        proof.extend_from_slice(MAGIC);

        // Product responses.
        let t = tr.field(b"t", 0);
        let mu = tr.fields(b"mu", lay.squares.len());
        let combined = lay
            .squares
            .iter()
            .zip(&mu)
            .fold(F128::ZERO, |s, (&(input, _), &m)| {
                s + m * self.w[input as usize]
            });
        let z_sq = self.w[lay.sq_base] + t * combined;
        let z_gen: Vec<_> = lay
            .general
            .iter()
            .enumerate()
            .map(|(k, g)| self.w[lay.gen_base + 2 * k] + t * self.w[g.left as usize])
            .collect();
        let mut z = vec![z_sq];
        z.extend(&z_gen);
        proof.extend_from_slice(as_bytes(&z));
        tr.absorb(b"z", as_bytes(&z));

        // Batched linear claim, then the mask.
        let eta = tr.fields(b"eta", relation_count(lay));
        let (abar, bbar) = batch(lay, form, target, t, &mu, &eta, z_sq, &z_gen);
        let c_r = (0..WCOLS).fold(F128::ZERO, |s, c| {
            s + dot(
                &abar[c * lay.l0..(c + 1) * lay.l0],
                &self.r[c * lay.m0..c * lay.m0 + lay.l0],
            )
        });
        proof.extend_from_slice(&c_r.to_bytes());
        tr.absorb(b"cr", &c_r.to_bytes());
        let lambda = tr.field(b"lambda", 0);
        let mut u = self.r.clone();
        for c in 0..WCOLS {
            let col = &mut u[c * lay.m0..(c + 1) * lay.m0];
            let (msg, pad) = col.split_at_mut(lay.l0);
            for (x, y) in msg.iter_mut().zip(&self.w[c * lay.l0..(c + 1) * lay.l0]) {
                *x += lambda * *y;
            }
            for (x, y) in pad.iter_mut().zip(&self.pads[c * lay.p0..(c + 1) * lay.p0]) {
                *x += lambda * *y;
            }
        }
        let mut running = c_r + lambda * bbar;

        // Stage 0: fold the 8 columns of u.
        let mut kernel = kernel0(lay, &abar);
        let mut gammas = Vec::new();
        for round in 0..ROUNDS0 {
            let (c0, c2) = round_message(&u, &kernel);
            proof.extend_from_slice(as_bytes(&[c0, c2]));
            tr.absorb(b"sc0", as_bytes(&[c0, c2]));
            let g = tr.field(b"g0", round);
            running = c0 + g * (running + c2 + g * c2);
            fold(&mut u, g);
            fold(&mut kernel, g);
            gammas.push(g);
        }
        // Commit the folded vector as 16 columns.
        u.resize(COLS1 * lay.l1, F128::ZERO);
        kernel.resize(COLS1 * lay.l1, F128::ZERO);
        let rows1 = 1usize << lay.d1;
        let mut code1 = vec![F128::ZERO; COLS1 * rows1];
        crate::work::chunks(&mut code1, rows1, 1 << 17, |c, out| {
            encode(&[&u[c * lay.l1..(c + 1) * lay.l1]], lay.d1, out);
        });
        let tree1 = Tree::build(hash_rows(1, lay.d1, COLS1, &code1));
        proof.extend_from_slice(&tree1.root());
        tr.absorb(b"root1", &tree1.root());

        // Stage-0 queries on the first commitment.
        let start = proof.len();
        let rows0 = 1usize << lay.d0;
        proof.extend(self.tree.cap().iter().flatten());
        let eq0 = eq_weights(&gammas);
        let mut opened = Vec::with_capacity(lay.t0);
        for q in 0..lay.t0 {
            let i = tr.index(b"q0", q, lay.d0);
            let row: Vec<F128> = (0..2 * WCOLS).map(|c| self.code[c * rows0 + i]).collect();
            proof.extend_from_slice(as_bytes(&row));
            self.tree.path(i, &mut proof);
            let folded = (0..WCOLS).fold(F128::ZERO, |s, c| {
                s + eq0[c] * (row[WCOLS + c] + lambda * row[c])
            });
            opened.push((i, folded));
        }
        tr.absorb(b"open0", &proof[start..]);
        let zeta = tr.fields(b"zeta", lay.t0);
        let weighted: Vec<_> = opened.iter().zip(&zeta).map(|(o, &z)| (o.0, z)).collect();
        accumulate_points(&mut kernel[..lay.m0], lay.d0, &weighted);
        running = opened
            .iter()
            .zip(&zeta)
            .fold(running, |s, (o, &z)| s + z * o.1);

        // Stage 1: fold the 16 columns; the result goes out in the clear.
        for round in 0..ROUNDS1 {
            let (c0, c2) = round_message(&u, &kernel);
            proof.extend_from_slice(as_bytes(&[c0, c2]));
            tr.absorb(b"sc1", as_bytes(&[c0, c2]));
            let g = tr.field(b"g1", round);
            running = c0 + g * (running + c2 + g * c2);
            fold(&mut u, g);
            fold(&mut kernel, g);
        }
        debug_assert!(!check || dot(&u, &kernel) == running);
        proof.extend_from_slice(as_bytes(&u));
        tr.absorb(b"v2", as_bytes(&u));
        proof.extend(tree1.cap().iter().flatten());
        for q in 0..lay.t1 {
            let i = tr.index(b"q1", q, lay.d1);
            let row: Vec<F128> = (0..COLS1).map(|c| code1[c * rows1 + i]).collect();
            proof.extend_from_slice(as_bytes(&row));
            tree1.path(i, &mut proof);
        }
        debug_assert_eq!(proof.len(), lay.proof_len());
        Ok(proof)
    }
}

struct Reader<'a> {
    bytes: &'a [u8],
    at: usize,
}
impl<'a> Reader<'a> {
    fn take(&mut self, n: usize) -> Option<&'a [u8]> {
        let end = self.at.checked_add(n)?;
        let out = self.bytes.get(self.at..end)?;
        self.at = end;
        Some(out)
    }
    fn fields(&mut self, n: usize) -> Option<Vec<F128>> {
        from_bytes_vec(self.take(16 * n)?)
    }
    fn hashes(&mut self, n: usize) -> Option<Vec<Hash>> {
        Some(
            self.take(32 * n)?
                .chunks_exact(32)
                .map(|c| c.try_into().unwrap())
                .collect(),
        )
    }
}

pub fn verify(
    n: usize,
    triples: &[Triple],
    members: &[u32],
    root: &Hash,
    form: &[F128],
    target: F128,
    context: &[u8],
    proof: &[u8],
) -> bool {
    verify_with(
        n,
        triples,
        members,
        security_bits(),
        root,
        form,
        target,
        context,
        proof,
    )
}
#[doc(hidden)]
#[allow(clippy::too_many_arguments)]
pub fn verify_with(
    n: usize,
    triples: &[Triple],
    members: &[u32],
    sec: u32,
    root: &Hash,
    form: &[F128],
    target: F128,
    context: &[u8],
    proof: &[u8],
) -> bool {
    let Ok(lay) = Layout::new(n, triples, members, sec) else {
        return false;
    };
    if form.len() != n || proof.len() != lay.proof_len() {
        return false;
    }
    verify_inner(&lay, triples, members, root, form, target, context, proof).unwrap_or(false)
}
#[allow(clippy::too_many_arguments)]
fn verify_inner(
    lay: &Layout,
    triples: &[Triple],
    members: &[u32],
    root: &Hash,
    form: &[F128],
    target: F128,
    context: &[u8],
    proof: &[u8],
) -> Option<bool> {
    let mut rd = Reader {
        bytes: proof,
        at: 0,
    };
    if rd.take(4)? != MAGIC {
        return Some(false);
    }
    let mut tr = Transcript::start(lay, triples, members, root, form, target, context);
    let t = tr.field(b"t", 0);
    let mu = tr.fields(b"mu", lay.squares.len());
    let z = rd.fields(1 + lay.general.len())?;
    tr.absorb(b"z", as_bytes(&z));
    let eta = tr.fields(b"eta", relation_count(lay));
    let (abar, bbar) = batch(lay, form, target, t, &mu, &eta, z[0], &z[1..]);
    let c_r = rd.fields(1)?[0];
    tr.absorb(b"cr", &c_r.to_bytes());
    let lambda = tr.field(b"lambda", 0);
    let mut running = c_r + lambda * bbar;

    let mut kernel = kernel0(lay, &abar);
    let mut gammas = Vec::new();
    for round in 0..ROUNDS0 {
        let c = rd.fields(2)?;
        tr.absorb(b"sc0", as_bytes(&c));
        let g = tr.field(b"g0", round);
        running = c[0] + g * (running + c[1] + g * c[1]);
        fold(&mut kernel, g);
        gammas.push(g);
    }
    let root1: Hash = rd.take(32)?.try_into().unwrap();
    tr.absorb(b"root1", &root1);

    let start = rd.at;
    let cap0 = rd.hashes(1 << cap_log(lay.d0))?;
    if root_from_cap(&cap0) != *root {
        return Some(false);
    }
    let eq0 = eq_weights(&gammas);
    let mut opened = Vec::with_capacity(lay.t0);
    for q in 0..lay.t0 {
        let i = tr.index(b"q0", q, lay.d0);
        let row = rd.fields(2 * WCOLS)?;
        let path = rd.take(path_len(lay.d0))?;
        if !check_path(leaf_hash(0, lay.d0, i, &row), i, lay.d0, path, &cap0) {
            return Some(false);
        }
        let folded = (0..WCOLS).fold(F128::ZERO, |s, c| {
            s + eq0[c] * (row[WCOLS + c] + lambda * row[c])
        });
        opened.push((i, folded));
    }
    tr.absorb(b"open0", &proof[start..rd.at]);
    let zeta = tr.fields(b"zeta", lay.t0);
    let weighted: Vec<_> = opened.iter().zip(&zeta).map(|(o, &z)| (o.0, z)).collect();
    accumulate_points(&mut kernel[..lay.m0], lay.d0, &weighted);
    running = opened
        .iter()
        .zip(&zeta)
        .fold(running, |s, (o, &z)| s + z * o.1);
    let mut scratch = Vec::new();

    kernel.resize(COLS1 * lay.l1, F128::ZERO);
    let mut gammas = Vec::new();
    for round in 0..ROUNDS1 {
        let c = rd.fields(2)?;
        tr.absorb(b"sc1", as_bytes(&c));
        let g = tr.field(b"g1", round);
        running = c[0] + g * (running + c[1] + g * c[1]);
        fold(&mut kernel, g);
        gammas.push(g);
    }
    let v2 = rd.fields(lay.l1)?;
    tr.absorb(b"v2", as_bytes(&v2));
    if dot(&kernel, &v2) != running {
        return Some(false);
    }
    let cap1 = rd.hashes(1 << cap_log(lay.d1))?;
    if root_from_cap(&cap1) != root1 {
        return Some(false);
    }
    let eq1 = eq_weights(&gammas);
    for q in 0..lay.t1 {
        let i = tr.index(b"q1", q, lay.d1);
        let row = rd.fields(COLS1)?;
        let path = rd.take(path_len(lay.d1))?;
        if !check_path(leaf_hash(1, lay.d1, i, &row), i, lay.d1, path, &cap1) {
            return Some(false);
        }
        if dot(&eq1, &row) != evaluate(&v2, point(i), &mut scratch) {
            return Some(false);
        }
    }
    Some(rd.at == proof.len())
}
