// x86 port: the three sub-instances as ONE stacked zero-check instance (m = 32: sub-instances 0, 1, 2 in the first three quarters, the
// fourth quarter zero). PROTOCOL_Q's zero-check is already the zero-check of this stacked instance: the last two coordinates of the
// point select the sub-instance (`ek = eqtab(r[l-2..])`), the round messages are the ek-combinations, and the last two rounds run over
// the sub-instance index. So one run of Flock's kernels at Flock's own ranked shape yields the combined messages directly; the
// transcript (masked messages, challenges) is the one the lockstep hub produces. Checked by the unchanged verifier and self-checks.
/// AG skip: the unmasked 158-cell round-one message, written by the round-one AB-arm hook.
type AgSuffix = std::sync::Mutex<Option<Vec<F>>>;
impl<'a, Ch: Challenger> Zc<'a, Ch> {
    /// step 3 with the AG skip: mask the suffix message, draw the curve point, and hand Flock the fold weights phi(P)
    fn skip_ag(&mut self, zk: &flock_core::ZookZc, ag_s: &AgSuffix) -> F {
        let s = ag_s.lock().unwrap().take().expect("AG suffix from the round-one hook");
        let m = self.co.g(self.p).to_vec();
        assert_eq!(s.len(), m.len());
        self.skip = (0..s.len()).map(|t| s[t] + m[t]).collect();
        let skip: Vec<El> = self.skip.iter().map(|x| El(*x)).collect();
        let (run0, (z, ev)) = ark_sc::verify_step(&SkipRule { p: self.p, dom: self.dom }, &mut crate::zc::sc::Ch(&mut *self.ch), El(Z0), &skip)
            .expect("round one (AG skip)");
        self.z = z;
        // vc = sum_x eq(r, x) sum_(s < 64) psi_s(P) c(x, s), from the identity-C 64-bank capture (banks = the six cell pins)
        let fold8 = zk.fold8_out.lock().unwrap().take().expect("identity-C capture");
        let e6 = eqtab(&self.r[1..7]);
        let mut shat = vec![Z0; 128];
        for bank in 0..64 { for v in 0..128 { shat[v] += e6[bank] * fold8[bank * 128 + v]; } }
        let w_c = bit_weights_c(self.p, &ev, &self.r);
        self.vc = dot(&w_c, &shat);
        self.run = run0.0;
        self.cc = dot(&s, &ev.wmsg) + self.vc;
        self.vsg = dot(&m, &ev.wmask);
        *zk.fold_weights.lock().unwrap() = Some(ev.la.clone());
        self.ev = Some(ev);
        z
    }
    /// step 3 on the stacked instance: `ab`, `c` are already the combinations over the sub-instances
    fn skip1(&mut self, ab: &[F], c: &[F]) -> F {
        let n = 1usize << self.p.ks;
        let comb: Vec<F> = (0..n).map(|i| ab[i] + c[i]).collect();
        let g = self.co.g(self.p);
        self.skip = (0..n).map(|i| comb[i] + self.dom.vs_lam[i] * horner(g, self.dom.lam[i])).collect();
        let skip: Vec<El> = self.skip.iter().map(|x| El(*x)).collect();
        let (run0, (z, ev)) = ark_sc::verify_step(&SkipRule { p: self.p, dom: self.dom }, &mut crate::zc::sc::Ch(&mut *self.ch), El(Z0), &skip)
            .expect("round one (Reed-Solomon skip)");
        self.z = z;
        let wall = self.dom.lag_comb(z);
        let wl = self.dom.lag_l(z);
        self.run = run0.0;
        debug_assert_eq!(self.run, dot(&self.skip, &wall));
        self.vc = dot(c, &wl);
        self.cc = dot(&comb, &wall) + self.vc;
        self.vsg = self.dom.vs(z) * horner(g, z);
        self.ev = Some(ev);
        z
    }
    /// step 4, every round (the two sub-instance rounds included): (G(1), G(inf)) of the stacked instance
    fn round1(&mut self, s1: F, si: F) -> F {
        let j = self.rho.len() + 1;
        let rj = self.r[j - 1];
        let g0 = (self.cc + rj * s1) * (ONE + rj).inv();
        let lin = g0 + s1 + si;
        let p0 = self.epre * (ONE + rj) * g0;
        let p2 = self.epre * ((ONE + rj) * si + lin);
        let p3 = self.epre * si;
        let rho = self.emit(p0, p2, p3);
        self.cc = g0 + rho * (lin + rho * si);
        self.epre *= ONE + rj + rho;
        rho
    }
}
struct StackCh<'z, 'a, Ch: Challenger> { drv: &'z mut Zc<'a, Ch>, zk: Option<&'z flock_core::ZookZc<'z>>, ag_s: &'z AgSuffix, pend: Vec<F>, stage: usize, mism: usize }
impl<'z, 'a, Ch: Challenger> StackCh<'z, 'a, Ch> {
    fn request(&mut self, n: usize) -> Vec<F> {
        let pend = std::mem::take(&mut self.pend);
        let nl = 1usize << self.drv.p.ks;
        let ans = match self.stage {
            // Flock's r_skip: six values its protocol never uses (PROTOCOL_Q step 2); not drawn from the transcript
            0 => { if n != self.drv.p.ks { self.mism += 1; } vec![Z0; n] }
            1 => { let r = self.drv.start(); let np = self.drv.p.pins.len(); if n != r.len() - np { self.mism += 1; } r[np..np + n].to_vec() }
            2 => { if pend.len() != 2 * nl { self.mism += 1; } if self.drv.p.nmsg != nl { vec![self.drv.skip_ag(self.zk.expect("AG hooks"), self.ag_s)] } else { vec![self.drv.skip1(&pend[..nl], &pend[nl..])] } }
            _ => { if pend.len() != 2 { self.mism += 1; } vec![self.drv.round1(pend[0], pend[1])] }
        };
        self.stage += 1;
        ans
    }
}
impl<'z, 'a, Ch: Challenger> Challenger for StackCh<'z, 'a, Ch> {
    fn observe_f128(&mut self, v: F) { self.pend.push(v) }
    fn observe_f128_slice(&mut self, v: &[F]) { self.pend.extend_from_slice(v) }
    fn sample_f128(&mut self) -> F { self.request(1)[0] }
    fn sample_f128_vec(&mut self, n: usize) -> Vec<F> { self.request(n) }
}
struct SendPtr<T>(*mut T);
unsafe impl<T> Send for SendPtr<T> {}
/// The whole front end at full size on the stacked buffers (2^25 cells each; cells [3 * 2^23, 2^25) are zero).
fn front_stacked<Ch: Challenger>(p: &Par, dom: &Dom, lc: &LinkConst, co: &Coins, z: &[F], a: &[F], b: &[F], ab_pre: Option<flock_core::zerocheck::univariate_skip_optimized::Round1AbInner>, ch: &mut Ch, circ: &Circuit, live3: bool, commit_w2: &mut dyn FnMut(&[F]) -> [u8; 32]) -> RealOut {
    const MS: usize = 32;
    let t_all = Instant::now();
    let cells1 = 1usize << 23;
    assert!(z.len() == 4 * cells1 && a.len() == 4 * cells1 && b.len() == 4 * cells1);
    let padding = PaddingSpec { k_log: 14, useful_bits_per_block: q4::USEFUL };
    let mut drv = Zc::new(p, dom, co, ch);
    let t0 = Instant::now();
    // the round-one AB projection: taken during witness generation (fast generator), or computed here from the stacked a, b
    let ab_inner = match ab_pre { Some(x) => x, None => flock_core::in_pool(|| crate::zc::precompute_ab(bytes_of(a), bytes_of(b), MS, zerocheck::K_SKIP, &padding)) };
    let t_ab = t0.elapsed().as_secs_f64();
    // the AG skip's inputs and outputs for Flock's round one (`None` at the Reed-Solomon shape)
    let ag_s: AgSuffix = std::sync::Mutex::new(None);
    let zook = (p.nmsg != 1 << p.ks).then(|| {
        let live = if live3 { 3usize } else { 4 };
        let ag_s = &ag_s;
        flock_core::ZookZc {
            pins: p.pins[..7].try_into().unwrap(),
            ab_hook: Box::new(move |rf: &[F]| {
                use rayon::prelude::*;
                // SAFETY: as before this change: each F is read as two u64 words; a and b are borrowed for the whole zero-check
                let (aw, bw) = unsafe { (std::slice::from_raw_parts(a.as_ptr() as *const u64, 2 * a.len()), std::slice::from_raw_parts(b.as_ptr() as *const u64, 2 * b.len())) };
                // group weights eq(r[7..26), g), g = (cell bit 6, block, quarter), as an outer product of two halves
                let rz = &rf[13..32];
                let (lo, hi) = (eqtab(&rz[..9]), eqtab(&rz[9..]));
                let ng = live << 17;
                let w: Vec<F> = (0..ng).into_par_iter().map(|g| lo[g & 511] * hi[g >> 9]).collect();
                crate::zc::um("r1 AG: group weights (3 * 2^17 products)");
                let d7inv = F { lo: !0, hi: !0 }.inv();
                let s = ag_kernel::ag_suffix(aw, bw, &w);
                crate::zc::um("r1 AG: suffix kernel returns");
                *ag_s.lock().unwrap() = Some(s.into_iter().map(|x| x * d7inv).collect());
            }),
            fold8_out: std::sync::Mutex::new(None),
            fold_weights: std::sync::Mutex::new(None),
        }
    });
    let (claim, cap, mism, stage) = {
        let mut sch = StackCh { drv: &mut drv, zk: zook.as_ref(), ag_s: &ag_s, pend: Vec::new(), stage: 0, mism: 0 };
        // the adapter is used by one thread at a time (the zero-check's transcript owner); the raw pointer only carries it into the pool
        let sp = SendPtr(&mut sch as *mut StackCh<Ch>);
        // `live3`: the caller guarantees the fourth quarter is uniform (A and z zero, B the same in every block), so the big
        // zero-check passes skip it (flock_core::ZOOK_LIVE_QUARTERS; same messages and claims).
        flock_core::ZOOK_LIVE_QUARTERS.store(if live3 { 3 } else { 4 }, std::sync::atomic::Ordering::Relaxed);
        crate::zc::um("front: setup (Zc, hooks)");
        // T12: the zero-check starts its own keep-awake guard after round one; ours is released for its duration
        hot_off();
        let zk = zook.as_ref();
        let (_proof, claim, cap) = flock_core::in_pool(move || { let sp = sp; let s = unsafe { &mut *sp.0 }; crate::zc::prove_zc(bytes_of(a), bytes_of(b), bytes_of(z), &[], MS, &padding, ab_inner, zk, s) });
        flock_core::ZOOK_LIVE_QUARTERS.store(4, std::sync::atomic::Ordering::Relaxed);
        if rayon::current_thread_index().is_some() { hot_on(); }
        crate::zc::um("zc: return to the main thread");
        (claim, cap, sch.mism, sch.stage)
    };
    let mism = mism + (stage != 3 + p.l()) as usize;
    drv.a = claim.a_eval; drv.b = claim.b_eval; drv.e = drv.epre;
    let t0 = Instant::now();
    assert_eq!(claim.mlv_challenges.len(), 8 + 16 + 2);
    let eq = flock_core::lincheck::build_eq_table(&claim.mlv_challenges[8..24]);
    crate::zc::um("z-fold: eq table 2^16");
    let mut zvec = Vec::with_capacity(3 * KB);
    let mut tail_pre_out: Option<TailPre> = None;
    if std::env::var_os("ZC_ZFOLD_SEQ").is_some() {
        for k in 0..3 { zvec.extend_from_slice(&flock_core::in_pool(|| flock_core::lincheck::partial_fold_packed_z_block_major_padded(&z[k * cells1..(k + 1) * cells1], M, 14, q4::USEFUL, &eq))); }
    } else {
        // the three sub-instance folds side by side in one pool visit (same values; no idle tail between them)
        use rayon::prelude::*;
        // T12: beside them, on one worker, the tail's challenge-independent work (`tail_pre`; ZC_TAIL_PRE=0: in the tail)
        let side = crate::envflag("ZC_TAIL_PRE", true);
        // SAFETY: the job only reads `drv`'s finished round data and calls the circuit's transpose (a pure function); it
        // runs to completion inside the join below, on one thread
        let job = crate::AssertSend(|| tail_pre(p, lc, drv.ev.as_ref().expect("round one ran"), &drv.r, &drv.rho, circ.tr));
        let (parts, pre): (Vec<Vec<F>>, Option<crate::AssertSend<TailPre>>) = flock_core::in_pool(|| rayon::join(
            || (0..3usize).into_par_iter().map(|k| flock_core::lincheck::partial_fold_packed_z_block_major_padded(&z[k * cells1..(k + 1) * cells1], M, 14, q4::USEFUL, &eq)).collect(),
            move || { let job = job; if side { let f = job.0; Some(crate::AssertSend(f())) } else { None } }));
        tail_pre_out = pre.map(|x| x.0);
        for part in &parts { zvec.extend_from_slice(part); }
    }
    let t_zf = t0.elapsed().as_secs_f64();
    crate::zc::um("z-fold x3 (one region)");
    let t_lock = t_all.elapsed().as_secs_f64();
    let t0 = Instant::now();
    let banks = cap.fold8.as_deref().expect("64-bank C capture (DirectFold8 on)");
    let out = tail_with_dummy(p, lc, co, drv, &zvec, [banks, &[], &[]], 6, circ.tr, circ.pin, circ.dummy_b, tail_pre_out, commit_w2);
    let t_tail = t0.elapsed().as_secs_f64();
    RealOut { out, subs: Vec::new(), mism, t_total: t_all.elapsed().as_secs_f64(), t_ab, t_zf, t_lock, t_tail }
}
