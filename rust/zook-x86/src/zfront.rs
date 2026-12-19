// x86 port: the three sub-instances as ONE stacked zero-check instance (m = 32: sub-instances 0, 1, 2 in the first three quarters,
// the fourth quarter A = z = 0). The last two coordinates of the point select the sub-instance, so one zero-check of the stacked
// instance yields the combined messages directly. Round one is the AG skip (Zook's own suffix kernel, `ag_kernel`); rounds 1..26
// are `ark_sc::ZeroCheck` over the AG-folded bit tables, driven by `ark_sc::prove_step` in the loop below. No Flock zero-check or
// lincheck code runs here.
impl<'a, Ch: Challenger> Zc<'a, Ch> {
    /// step 3 with the AG skip: mask the suffix message `s`, draw the curve point P; `fold8` is the identity-C capture
    /// (`zcheck::fold8`). Leaves the fold weights phi(P) in `ev.la`.
    fn skip_ag(&mut self, s: &[F], fold8: &[F]) -> F {
        let m = self.co.g(self.p).to_vec();
        assert_eq!(s.len(), m.len());
        self.skip = (0..s.len()).map(|t| s[t] + m[t]).collect();
        let skip: Vec<El> = self.skip.iter().map(|x| El(*x)).collect();
        let (run0, (z, ev)) = ark_sc::verify_step(&SkipRule { p: self.p, dom: self.dom }, &mut crate::zc::sc::Ch(&mut *self.ch), El(Z0), &skip)
            .expect("round one (AG skip)");
        self.z = z;
        // vc = sum_x eq(r, x) sum_(s < 64) psi_s(P) c(x, s), from the identity-C 64-bank capture (banks = the six cell pins)
        let e6 = eqtab(&self.r[1..7]);
        let mut shat = vec![Z0; 128];
        for bank in 0..64 { for v in 0..128 { shat[v] += e6[bank] * fold8[bank * 128 + v]; } }
        let w_c = bit_weights_c(self.p, &ev, &self.r);
        self.vc = dot(&w_c, &shat);
        self.run = run0.0;
        self.cc = dot(s, &ev.wmsg) + self.vc;
        self.vsg = dot(&m, &ev.wmask);
        self.ev = Some(ev);
        z
    }
}
/// The whole front end at full size on the stacked buffers (2^25 cells each; in cells [3 * 2^23, 2^25) A and z are zero).
#[allow(clippy::too_many_arguments)]
fn front_stacked<Ch: Challenger>(p: &Par, dom: &Dom, lc: &LinkConst, co: &Coins, z: &[F], a: &[F], b: &[F], ch: &mut Ch, circ: &Circuit, live3: bool, commit_w2: &mut dyn FnMut(&[F]) -> [u8; 32]) -> RealOut {
    use rayon::prelude::*;
    let t_all = Instant::now();
    let cells1 = 1usize << 23;
    assert!(z.len() == 4 * cells1 && a.len() == 4 * cells1 && b.len() == 4 * cells1);
    assert!(p.nmsg != 1 << p.ks, "the full-size front end runs the AG skip (AG = true); the Reed-Solomon skip shape is not supported here");
    let (aw, bw, zw) = (zcheck::words(a), zcheck::words(b), zcheck::words(z));
    let mut drv = Zc::new(p, dom, co, ch);
    // step 2: the point rZ = pins || 19 draws
    let r = drv.start();
    crate::zc::um("front: setup");
    // round one: the AG suffix (groups g = G bits 13..31 weighted by eq(rZ[7..26), g); the fourth quarter has A = 0 and adds
    // nothing, so `live3` leaves it out) beside the identity-C capture fold8 over all 2^32 bits
    let t0 = Instant::now();
    let live = if live3 { 3usize } else { 4 };
    // eq(rZ[7..26), g) for the live groups, built once and in parallel from its two halves: the suffix's group weights and
    // the capture's row weights are the same table
    let w = flock_core::in_pool(|| eq_halves(&r[7..26], 9, live << 17));
    let (s, fold8) = flock_core::in_pool(|| rayon::join(
        || {
            let d7inv = F { lo: !0, hi: !0 }.inv();
            ag_kernel::ag_suffix(aw, bw, &w).into_iter().map(|x| x * d7inv).collect::<Vec<F>>()
        },
        || zcheck::fold8(zw, &w)));
    crate::zc::um("r1 AG: suffix and fold8");
    drv.skip_ag(&s, &fold8);
    let t_ab = t0.elapsed().as_secs_f64();
    // rounds 1..26: ark-sc's zero-check of eq(rZ, x) a^(x) b^(x) over x in {0,1}^26 (a^ = A with its 64 skip bits folded by
    // phi(P)), with Zook's masks added to every message
    let la: [El; 64] = std::array::from_fn(|s| El(drv.ev.as_ref().expect("round one ran").la[s]));
    // with `live3` the fourth quarter of A is zero and not read; B's is the public mask, one block repeated (written by
    // `fill_uniform_dummy_b`), and is folded from one copy of that block
    let mask: Vec<u64> = (0..crate::q4::W).map(crate::q4::dummy_b_mask_word).collect();
    let (ta, tc) = (zcheck::AgTab::new(&aw[..live << 24], la), zcheck::AgTab::new(&[], la));
    // B's fourth quarter meets A = 0 in every product while the quarter bits are Boolean: rounds 1-24 do not depend on it,
    // and rounds 25, 26 and b(rho) take it in as one value (`zcheck::Dq`), so its table is neither stored nor read
    // (ZC_DQ_TAIL=0: the periodic table, stored with the others)
    let dq = live3 && crate::envflag("ZC_DQ_TAIL", true);
    let tb = if dq {
        zcheck::AgTab::new(&bw[..3 << 24], la)
    } else if live3 {
        zcheck::AgTab::periodic(&bw[..3 << 24], &mask, la)
    } else {
        zcheck::AgTab::new(bw, la)
    };
    let (out, rounds) = {
        let zcm = co.zcm(p);
        let mut st = zcheck::ZcRounds::new(&ta, &tb, &tc, &r, drv.cc, drv.run, zcm, dq.then(|| zcheck::Dq::new(&mask, &la)));
        let mut tr = crate::zc::sc::Ch(&mut *drv.ch);
        let mut buf = [El(Z0); 3];
        let steps = ark_sc::Strategy::steps(&st);
        // SAFETY: the loop runs to completion inside the pool visit, on one thread; the transcript is used by it alone
        // diagnostics only (ZC_ROUND_TIMES=1): the time of each round on stderr
        let times = crate::envflag("ZC_ROUND_TIMES", false);
        let hot = crate::envflag("ZC_ROUNDS_HOT", true);
        let job = crate::AssertSend(|| {
            // the pool's other workers spin between the rounds' parallel passes instead of sleeping: flock_core's keep-awake
            // guard, which main's zero-check also holds through its rounds (schedule only; ZC_ROUNDS_HOT=0: off)
            let _hot = if hot { flock_core::hot_pool::HotPool::start() } else { None };
            if times { eprintln!("ZC_ROUNDS_HOT {}", _hot.is_some()); }
            let mut j = 0;
            while j < steps {
                let t = Instant::now();
                ark_sc::prove_step(&mut st, &mut tr, &mut buf).expect("a zero-check round");
                if times { eprintln!("ZC_ROUND {} {:.3} ms", j + 1, t.elapsed().as_secs_f64() * 1e3); }
                j += 1;
            }
        });
        flock_core::in_pool(move || { let job = job; let mut f = job.0; f() });
        let rounds = st.take_rounds();
        (st.finish_in().expect("all zero-check rounds ran"), rounds)
    };
    crate::zc::um("zc: 26 rounds (ark-sc)");
    let zcheck::Rounds { msgs, unm, rho, run, plain } = rounds;
    // self-check (honest witness): the unmasked claims chain from sum_x eq(rZ, x) a^(x) b^(x) to eq(rZ, rho) a^(rho) b^(rho)
    let chain = plain == out.eq.0 * out.values[0].0 * out.values[1].0 && out.values[2].0 == Z0;
    let mism = usize::from(rho.len() != p.l()) + usize::from(live3 && !chain);
    drv.msgs = msgs; drv.unm = unm; drv.rho = rho; drv.run = run;
    drv.a = out.values[0].0; drv.b = out.values[1].0; drv.epre = out.eq.0; drv.e = out.eq.0;
    // the witness fold: zvec[k 2^14 + t] = sum_blk eq(rho_9..rho_24; blk) z[k 2^30 + blk 2^14 + t], beside the tail's
    // challenge-independent work (`tail_pre`; ZC_TAIL_PRE=0: in the tail)
    let t0 = Instant::now();
    let eq = flock_core::in_pool(|| eq_halves(&drv.rho[8..24], 8, 1 << 16));
    let side = crate::envflag("ZC_TAIL_PRE", true);
    // SAFETY: the job only reads `drv`'s finished round data and calls the circuit's transpose (a pure function); it runs to
    // completion inside the join below, on one thread
    let job = crate::AssertSend(|| tail_pre(p, lc, drv.ev.as_ref().expect("round one ran"), &drv.r, &drv.rho, circ.tr));
    let (parts, pre): (Vec<Vec<F>>, Option<crate::AssertSend<TailPre>>) = flock_core::in_pool(|| rayon::join(
        || (0..3usize).into_par_iter().map(|k| zcheck::fold_rows(&zw[k << 24..(k + 1) << 24], 14, &eq)).collect(),
        move || { let job = job; if side { let f = job.0; Some(crate::AssertSend(f())) } else { None } }));
    let tail_pre_out = pre.map(|x| x.0);
    let mut zvec = Vec::with_capacity(3 * KB);
    for part in &parts { zvec.extend_from_slice(part); }
    let t_zf = t0.elapsed().as_secs_f64();
    crate::zc::um("z-fold x3");
    let t_lock = t_all.elapsed().as_secs_f64();
    let t0 = Instant::now();
    let out = tail_with_dummy(p, lc, co, drv, &zvec, [&fold8, &[], &[]], 6, circ.tr, circ.pin, circ.dummy_b, tail_pre_out, commit_w2);
    let t_tail = t0.elapsed().as_secs_f64();
    RealOut { out, mism, t_total: t_all.elapsed().as_secs_f64(), t_ab, t_zf, t_lock, t_tail }
}
/// `eqtab(pt)[..n]` (`n <= 2^pt.len()`), in parallel: entry g is the product of the tables of the low `k` coordinates at the
/// low `k` bits of g and of the other coordinates at the rest.
fn eq_halves(pt: &[F], k: usize, n: usize) -> Vec<F> {
    use rayon::prelude::*;
    assert!(k <= pt.len() && n <= 1 << pt.len());
    let (lo, hi) = (eqtab(&pt[..k]), eqtab(&pt[k..]));
    let mask = (1usize << k) - 1;
    (0..n).into_par_iter().map(|g| lo[g & mask] * hi[g >> k]).collect()
}
/// Zook's zero-check on `ark-sc`: the tables, the masked strategy and the bit folds.
mod zcheck {
    use super::{zs, F, Z0};
    use crate::zc::code::El;
    use ark_interop::RingElement;
    use ark_hardware::ark_transforms::gf2_128::Element;
    use ark_sc::{EqPoint, Error, Hw, Kernels, NoSkip, SkipKernel, StepRule, Strategy, Table, ZeroCheck, ZeroCheckBuffers, ZeroCheckConfig, ZeroCheckOutput, ZeroCheckRule};

    // SAFETY (el, el_mut): `El` is a transparent `F128`, 16 bytes aligned to 16 with the layout of a little-endian `u128` (as
    // `zc::code::kern` uses it); `Element` is a transparent `u128`. Every bit pattern is valid for both, and the field and its
    // representation are the same (x^128 + x^7 + x^2 + x + 1, bit i the coefficient of x^i).
    const _: () = assert!(core::mem::size_of::<El>() == 16 && core::mem::align_of::<El>() == core::mem::align_of::<u128>());
    fn el(x: &[El]) -> &[Element] { unsafe { std::slice::from_raw_parts(x.as_ptr().cast(), x.len()) } }
    fn el_mut(x: &mut [El]) -> &mut [Element] { unsafe { std::slice::from_raw_parts_mut(x.as_mut_ptr().cast(), x.len()) } }
    fn to_el(x: Element) -> El { El(F::new(x.0 as u64, (x.0 >> 64) as u64)) }
    fn of_el(x: El) -> Element { Element(u128::from(x.0.lo) | (u128::from(x.0.hi) << 64)) }

    /// `ark_sc::Hw` (ark-hardware's AVX-512 zero-check kernels) on this prover's element type.
    #[derive(Clone, Copy, Debug, Default)]
    pub struct HwEl;
    impl Kernels<El> for HwEl {
        fn fold_low_bits(words: &[u64], k: u32, weights: &[El], out: &mut [El]) {
            <Hw as Kernels<Element>>::fold_low_bits(words, k, el(weights), el_mut(out))
        }
        fn fold_high_bits(words: &[u64], k_low: u32, weights_high: &[El], out: &mut [El]) {
            <Hw as Kernels<Element>>::fold_high_bits(words, k_low, el(weights_high), el_mut(out))
        }
        fn eq_round_pass(a: &mut [El], b: &mut [El], e: &[El], r_prev: Option<El>) -> (El, El) {
            let (g1, ginf) = <Hw as Kernels<Element>>::eq_round_pass(el_mut(a), el_mut(b), el(e), r_prev.map(of_el));
            (to_el(g1), to_el(ginf))
        }
        fn eq_round_into(a: &[El], b: &[El], e: &[El], r: El, out_a: &mut [El], out_b: &mut [El]) -> (El, El) {
            let (g1, ginf) = <Hw as Kernels<Element>>::eq_round_into(el(a), el(b), el(e), of_el(r), el_mut(out_a), el_mut(out_b));
            (to_el(g1), to_el(ginf))
        }
        fn fold_values(src: &[El], k: u32, weights: &[El], out: &mut [El]) {
            <Hw as Kernels<Element>>::fold_values(el(src), k, el(weights), el_mut(out))
        }
        fn weighted_word_products(a: &[u64], b: &[u64], weights: &[El;64], e: &[El], acc: &mut [El]) {
            <Hw as Kernels<Element>>::weighted_word_products(a,b,el(weights).try_into().unwrap(),el(e),el_mut(acc))
        }
        #[allow(clippy::too_many_arguments)]
        fn word_window3(a: &[u64], b: &[u64], weights: &[El;64], e_slot: &[El;8], e_a: &[El], e_b: &[El], e_hi: &[El], acc: &mut [El]) {
            <Hw as Kernels<Element>>::word_window3(a, b, el(weights).try_into().unwrap(), el(e_slot).try_into().unwrap(), el(e_a), el(e_b), el(e_hi), el_mut(acc))
        }
        #[allow(clippy::too_many_arguments)]
        fn word_window3_store(a: &[u64], b: &[u64], weights: &[El;64], prefix: &[El;8], e_slot: &[El;8], e_a: &[El], e_b: &[El], e_hi: &[El], acc: &mut [El], out_a: &mut [El], out_b: &mut [El]) {
            <Hw as Kernels<Element>>::word_window3_store(a, b, el(weights).try_into().unwrap(), el(prefix).try_into().unwrap(), el(e_slot).try_into().unwrap(), el(e_a), el(e_b), el(e_hi), el_mut(acc), el_mut(out_a), el_mut(out_b))
        }
        fn window_products(w: u32, u: &[El], v: &[El], e: &[El], acc: &mut [El]) {
            <Hw as Kernels<Element>>::window_products(w, el(u), el(v), el(e), el_mut(acc))
        }
        fn store_values(src: &[El], dst: &mut [El]) {
            <Hw as Kernels<Element>>::store_values(el(src), el_mut(dst))
        }
    }

    /// A buffer of field cells as its u64 words, low word first (bit G = bit G % 64 of word G / 64).
    pub fn words(v: &[F]) -> &[u64] {
        // SAFETY: F128 is 16 bytes with the layout of a little-endian u128; every bit pattern is a valid u64
        unsafe { std::slice::from_raw_parts(v.as_ptr() as *const u64, 2 * v.len()) }
    }

    /// One table of the rounds after the AG skip: entry x of `2^26` is `sum_(s < 64) la[s] bit(64 x + s)` of a buffer of
    /// `2^32` bits (word x folded by the skip weights `la` = phi(P)). Words past `words.len()` are zero (the fourth quarter
    /// of A, with `live3`), or with `periodic` the words of `period` repeated (word i is `period[i % period.len()]`).
    pub struct AgTab<'a> { words: &'a [u64], period: &'a [u64], la: [El; 64] }
    impl<'a> AgTab<'a> {
        pub fn new(words: &'a [u64], la: [El; 64]) -> Self { AgTab { words: &words[..words.len().min(1 << 26)], period: &[], la } }
        /// `words`, then `period` repeated up to 2^26 words; `words.len()` a multiple of `period.len()`, which is a
        /// multiple of 16 and at most 4096.
        pub fn periodic(words: &'a [u64], period: &'a [u64], la: [El; 64]) -> Self {
            assert!(words.len() <= 1 << 26 && !period.is_empty() && period.len() % 16 == 0 && period.len() <= 4096);
            assert!(words.len() % period.len() == 0);
            AgTab { words, period, la }
        }
        /// la (x) weights over the low 6 + p bits, on the stack
        fn weights(&self, weights: &[El], w: &mut [El; 1024]) -> u32 {
            let per = weights.len();
            assert!(per.is_power_of_two() && per <= 16, "the AG tables bind at most 4 variables by weights");
            for (j, d) in weights.iter().enumerate() {
                for (s, l) in self.la.iter().enumerate() { w[64 * j + s] = l.mul(*d); }
            }
            6 + per.trailing_zeros()
        }
    }
    impl Table<El> for AgTab<'_> {
        fn weighted_words(&self, start: usize, count: usize) -> Option<(&[u64], &[El;64])> {
            Some((self.words.get(start..start.checked_add(count)?)?, &self.la))
        }
        fn num_vars(&self) -> u32 { 26 }
        fn len(&self) -> usize { if self.period.is_empty() { self.words.len() } else { 1 << 26 } }
        fn read(&self, start: usize, out: &mut [El]) { self.fold_low(&[El(F::ONE)], start, out) }
        /// weights over the low p variables of the folded table = la (x) weights over the low 6 + p bits of the buffer;
        /// entries past the stored words are zero or, with a period, folded once per period and repeated
        fn fold_low(&self, weights: &[El], start: usize, out: &mut [El]) {
            let per = weights.len();
            let mut w = [El(Z0); 1024];
            let k = self.weights(weights, &mut w);
            let w = &w[..64 * per];
            let stored = (self.words.len() / per).saturating_sub(start).min(out.len());
            let (live, rest) = out.split_at_mut(stored);
            if stored > 0 {
                HwEl::fold_low_bits(&self.words[start * per..(start + stored) * per], k, w, live);
            }
            if self.period.is_empty() || rest.is_empty() {
                rest.fill(El(Z0));
                return;
            }
            // one period folded: q entries; entry e of the table is entry (e - words.len() / per) % q of it
            let q = self.period.len() / per;
            let mut one = [El(Z0); 4096];
            HwEl::fold_low_bits(self.period, k, w, &mut one[..q]);
            let mut j = (start + stored - self.words.len() / per) % q;
            for x in rest.iter_mut() {
                *x = one[j];
                j += 1;
                if j == q { j = 0; }
            }
        }
    }

    /// The stored tables of the last zero-check (A's 3 * 2^21 and B's 2^23 cells after rho_1..3, then 2^w times fewer), reused
    /// by the next proof: as the prover's
    /// other cell buffers, they are not zeroed or faulted in again.
    static BUFFERS: std::sync::Mutex<Option<ZeroCheckBuffers<El>>> = std::sync::Mutex::new(None);

    /// What the rounds leave for the tail: the masked and unmasked messages, the challenges rho_1..rho_26, the running masked
    /// claim, and the last unmasked claim (for the self-check).
    pub struct Rounds { pub msgs: Vec<[F; 3]>, pub unm: Vec<[F; 3]>, pub rho: Vec<F>, pub run: F, pub plain: F }

    /// B's fourth quarter left out of B's table (A = 0 there; `ZC_DQ_TAIL`): with the table b' that is zero there,
    /// b = b' + D for D = B's fourth quarter. A D = 0 at every point whose quarter bits (the last two variables) are Boolean,
    /// so rounds 1 .. l-2 are those of a b'. D is the 2^8-word mask repeated, so bound by rho_1 .. rho_(l-2) it is one value
    /// d (the folded period bound by rho_1 .. rho_8) at quarter 3: D = d x_(l-1) x_l. That adds to G in the last two rounds
    /// (`ZcRounds::dq_message`) and to b(rho) at the end.
    pub struct Dq {
        /// the period folded by the skip weights: entry y = sum_s la[s] bit(s of mask word y)
        period: Vec<El>,
        d: F,
        /// A at quarters 0, 1, 2 bound by rho_1 .. rho_(l-2) (quarter 3 is zero)
        aq: [F; 3],
    }
    impl Dq {
        pub fn new(mask: &[u64], la: &[El; 64]) -> Self {
            assert_eq!(mask.len(), 256, "the period is 2^8 words");
            let mut period = vec![El(Z0); mask.len()];
            HwEl::fold_low_bits(mask, 6, la, &mut period);
            Dq { period, d: Z0, aq: [Z0; 3] }
        }
    }

    /// The 26 rounds as one `ark_sc::Strategy`: `ZeroCheck`'s message `(c0, c2, c3)` of `h(Y) = eq-prefix eq(r_j, Y) G(Y)`, plus
    /// the zero-check mask of round j (c0 + the next round's mask sum, c2 + m_(j,2), c3 + m_(j,3)).
    pub struct ZcRounds<'t, 'c> {
        zc: ZeroCheck<'t, El, AgTab<'t>, NoSkip, HwEl>,
        zcm: &'c [F],
        l: usize,
        /// the point rZ
        r: Vec<F>,
        msgs: Vec<[F; 3]>, unm: Vec<[F; 3]>, rho: Vec<F>,
        /// the masked running claim, the verifier's
        run: F,
        /// the unmasked claim h_j(0) + h_j(1), for the self-check at the end
        plain: F,
        dq: Option<Dq>,
    }
    impl<'t, 'c> ZcRounds<'t, 'c> {
        /// `cc`: the unmasked claim sum_x eq(rZ, x) a^(x) b^(x) after round one; `run`: the masked claim after round one;
        /// `dq`: B's fourth quarter when `b` leaves it out.
        #[allow(clippy::too_many_arguments)]
        pub fn new(a: &'t AgTab<'t>, b: &'t AgTab<'t>, c: &'t AgTab<'t>, r: &[F], cc: F, run: F, zcm: &'c [F], dq: Option<Dq>) -> Self {
            let l = r.len();
            let fixed: Vec<bool> = (0..l).map(|i| i < 7).collect();
            let point = EqPoint::new(r.iter().map(|x| El(*x)).collect(), fixed).expect("26 coordinates");
            // windows of 3 rounds: two passes over the bits (rounds 1-3; rounds 4-6 while storing the tables bound by rho_1..3,
            // 2^23 cells each), then passes over the stored tables, each binding the last window's 3 challenges
            let config = ZeroCheckConfig { window: 3, memory: 3 * (1 << 23) * 16, parallel: true };
            let bufs = BUFFERS.lock().map(|mut g| g.take()).ok().flatten().unwrap_or_default();
            let zc = ZeroCheck::<El, AgTab<'t>, NoSkip, HwEl>::build_in(a, b, c, point, El(cc), None, config, bufs).expect("zero-check shape");
            ZcRounds { zc, zcm, l, r: r.to_vec(), msgs: Vec::with_capacity(l), unm: Vec::with_capacity(l), rho: Vec::with_capacity(l), run, plain: cc, dq }
        }
        /// `Strategy::finish`, keeping the in-memory buffers for the next proof; with `Dq`, b(rho) = b'(rho) + d rho_(l-1) rho_l.
        pub fn finish_in(self) -> Result<ZeroCheckOutput<El>, Error> {
            let (mut out, bufs) = self.zc.finish_in()?;
            if let Ok(mut g) = BUFFERS.lock() { *g = Some(bufs); }
            if let Some(dq) = &self.dq {
                let ch = &out.challenges;
                let (x, y) = (ch[self.l - 2].0, ch[self.l - 1].0);
                out.values[1] = El(out.values[1].0 + dq.d * x * y);
            }
            Ok(out)
        }
        /// With `Dq`, round j of the last two (the quarter bits) adds scale eq(r_j, Y) dG(Y) to `out` (characteristic 2):
        /// dG(0) = 0, and with dG(Y) = alpha Y + beta Y^2 the message (c0, c2, c3) gains (0, s ((1 + r_j) beta + alpha), s beta)
        /// for the eq prefix s = prod_(i < j) eq(r_i, rho_i).
        ///  - round l-1: G(Y) = sum_x eq(r_l, x) a(Y, x) b(Y, x), and A D is nonzero only at x = 1, where a = (1 + Y) a_q2
        ///    (a_q3 = 0) and D = Y d: dG(1) = 0, dG(inf) = r_l d a_q2.
        ///  - round l: a(Y) = (1 + Y) A0 + Y A1 with A0 = a_q0 + rho_(l-1) (a_q0 + a_q1), A1 = (1 + rho_(l-1)) a_q2, and
        ///    D = rho_(l-1) Y d: dG(1) = A1 rho_(l-1) d, dG(inf) = (A0 + A1) rho_(l-1) d.
        fn dq_message(&mut self, j: usize, out: &mut [El]) -> Result<(), Error> {
            let l = self.l;
            let Some(dq) = self.dq.as_mut() else { return Ok(()) };
            let (g1, ginf) = if j + 1 == l {
                // the window of the last two rounds reads the tables bound by rho_1 .. rho_(l-2): A's are a_q0, a_q1, a_q2
                let (level, [sa, _, _]) = self.zc.stored().ok_or(Error::Sequence)?;
                if level as usize != l - 2 || sa.len() > 3 {
                    return Err(Error::Shape);
                }
                for (q, x) in dq.aq.iter_mut().enumerate() { *x = sa.get(q).map_or(Z0, |v| v.0); }
                // eq(rho_1 .. rho_8, y), bit i of y for rho_(i+1)
                let mut e = vec![F::ONE];
                for &x in &self.rho[..8] {
                    let n = e.len();
                    for k in 0..n { let v = e[k]; e.push(v * x); e[k] = v * (F::ONE + x); }
                }
                dq.d = e.iter().zip(&dq.period).fold(Z0, |s, (w, t)| s + *w * t.0);
                (Z0, self.r[l - 1] * dq.d * dq.aq[2])
            } else {
                let x = self.rho[l - 2];
                let a0 = dq.aq[0] + x * (dq.aq[0] + dq.aq[1]);
                let a1 = (F::ONE + x) * dq.aq[2];
                let xd = x * dq.d;
                (a1 * xd, (a0 + a1) * xd)
            };
            let (alpha, beta) = (g1 + ginf, ginf);
            // eq(r, x) = 1 + r + x in characteristic 2
            let s = (0..j - 1).fold(F::ONE, |s, i| s * (F::ONE + self.r[i] + self.rho[i]));
            let e0 = F::ONE + self.r[j - 1];
            out[1] = El(out[1].0 + s * (e0 * beta + alpha));
            out[2] = El(out[2].0 + s * beta);
            Ok(())
        }
        pub fn take_rounds(&mut self) -> Rounds {
            Rounds { msgs: std::mem::take(&mut self.msgs), unm: std::mem::take(&mut self.unm), rho: std::mem::take(&mut self.rho), run: self.run, plain: self.plain }
        }
    }
    /// h(rho) of a round message (c0, c2, c3) under the zero-check rule, from the claim h(0) + h(1).
    fn next(claim: F, msg: &[F; 3], rho: F) -> Result<F, Error> {
        let mut cc = [El(Z0)];
        let mut rows = [El(Z0); 3];
        crate::zc::sc::zc_rule().next_rows(&El(rho), &mut cc, &mut rows)?;
        Ok(cc[0].0 * claim + rows[0].0 * msg[0] + rows[1].0 * msg[1] + rows[2].0 * msg[2])
    }
    impl Strategy<El> for ZcRounds<'_, '_> {
        type Rule = ZeroCheckRule<El, <NoSkip as SkipKernel<El>>::Rule>;
        type Output = ZeroCheckOutput<El>;
        fn steps(&self) -> usize { self.zc.steps() }
        fn rule(&self) -> &Self::Rule { self.zc.rule() }
        fn message(&mut self, out: &mut [El]) -> Result<(), Error> {
            self.zc.message(out)?;
            let j = self.unm.len() + 1;
            if j + 1 >= self.l { self.dq_message(j, out)?; }
            let nxt = if j < self.l { zs(self.zcm, j + 1, 1) + zs(self.zcm, j + 1, 2) + zs(self.zcm, j + 1, 3) } else { self.zcm[3 * self.l - 1] };
            let p = [out[0].0, out[1].0, out[2].0];
            let msg = [p[0] + nxt, p[1] + zs(self.zcm, j, 2), p[2] + zs(self.zcm, j, 3)];
            for i in 0..3 { out[i] = El(msg[i]); }
            self.unm.push(p);
            self.msgs.push(msg);
            Ok(())
        }
        fn bind(&mut self, ch: &El) -> Result<(), Error> {
            let (m, u) = (*self.msgs.last().ok_or(Error::Sequence)?, *self.unm.last().ok_or(Error::Sequence)?);
            self.run = next(self.run, &m, ch.0)?;
            self.plain = next(self.plain, &u, ch.0)?;
            self.rho.push(ch.0);
            self.zc.bind(ch)
        }
        fn finish(self) -> Result<ZeroCheckOutput<El>, Error> { self.zc.finish() }
    }

    /// `out[i] = sum_h wh[h] bit(h 2^k_low + i)` for i < 2^k_low over the first `wh.len()` rows of 2^k_low bits of `words`
    /// (ark-hardware's `fold_high_bits`, split over the pool).
    pub fn fold_rows(words: &[u64], k_low: u32, wh: &[F]) -> Vec<F> {
        let row_words = (1usize << k_low) / 64;
        // SAFETY: `El` is a transparent `F128` (= F), so the weights are read in place
        let wh: &[El] = unsafe { std::slice::from_raw_parts(wh.as_ptr().cast(), wh.len()) };
        let mut out = vec![El(Z0); 1 << k_low];
        HwEl::fold_high_bits(&words[..wh.len() * row_words], k_low, wh, &mut out);
        out.into_iter().map(|e| e.0).collect()
    }

    /// The identity-C capture: fold8[bank 128 + v] = sum_y w[y] z[v + 128 bank + 8192 y] over the first `w.len()` rows y,
    /// with `w` = eq(r7, y) for `r7` = rZ[7..26) (G bits 13..31). With `live` quarters below 4, `w` holds `live 2^17` rows and
    /// the rest of z must be zero; it is not read.
    pub fn fold8(zw: &[u64], w: &[F]) -> Vec<F> {
        assert!(w.len() <= 1 << 19);
        fold_rows(zw, 13, w)
    }
}
