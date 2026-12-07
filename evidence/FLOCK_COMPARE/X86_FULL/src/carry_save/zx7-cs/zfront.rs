// x86 port: the three sub-instances as ONE stacked zero-check instance (m = 32: sub-instances 0, 1, 2 in the first three quarters, the
// fourth quarter zero). PROTOCOL_Q's zero-check is already the zero-check of this stacked instance: the last two coordinates of the
// point select the sub-instance (`ek = eqtab(r[l-2..])`), the round messages are the ek-combinations, and the last two rounds run over
// the sub-instance index. So one run of Flock's kernels at Flock's own ranked shape yields the combined messages directly; the
// transcript (masked messages, challenges) is the one the lockstep hub produces. Checked by the unchanged verifier and self-checks.
/// AG skip: the unmasked 158-cell round-one message, computed by the round-one AB-arm hook.
static AG_S: std::sync::Mutex<Option<Vec<F>>> = std::sync::Mutex::new(None);
/// carry-save screen: the round-one W' fold at r (repair (a): reused after the zero-check instead of a later pass)
static CS_WR: std::sync::Mutex<Option<Vec<F>>> = std::sync::Mutex::new(None);
impl<'a, Ch: Challenger> Zc<'a, Ch> {
    /// step 3 with the AG skip: mask the suffix message, draw the curve point, and hand Flock the fold weights phi(P)
    fn skip_ag(&mut self) -> F {
        let s = AG_S.lock().unwrap().take().expect("AG suffix from the round-one hook");
        let m = self.co.g(self.p).to_vec();
        assert_eq!(s.len(), m.len());
        self.skip = (0..s.len()).map(|t| s[t] + m[t]).collect();
        self.ch.observe_f128_slice(&self.skip);
        let (z, ev) = ag_r1_challenge(self.ch);
        self.z = z;
        // vc = sum_x eq(r, x) sum_(s < 64) psi_s(P) c(x, s), from the identity-C 64-bank capture (banks = the six cell pins)
        let fold8 = flock_core::ZOOK_FOLD8_OUT.lock().unwrap().take().expect("identity-C capture");
        let e6 = eqtab(&self.r[1..7]);
        let mut shat = vec![Z0; 128];
        for bank in 0..64 { for v in 0..128 { shat[v] += e6[bank] * fold8[bank * 128 + v]; } }
        let w_c = bit_weights_c(self.p, &ev, &self.r);
        self.vc = dot(&w_c, &shat);
        self.run = dot(&self.skip, &ev.wmsg);
        self.cc = dot(&s, &ev.wmsg) + self.vc;
        self.vsg = dot(&m, &ev.wmask);
        *flock_core::ZOOK_FOLD_WEIGHTS.lock().unwrap() = Some(ev.la.clone());
        self.ev = Some(ev);
        z
    }
    /// step 3 on the stacked instance: `ab`, `c` are already the combinations over the sub-instances
    fn skip1(&mut self, ab: &[F], c: &[F]) -> F {
        let n = 1usize << self.p.ks;
        let comb: Vec<F> = (0..n).map(|i| ab[i] + c[i]).collect();
        let g = self.co.g(self.p);
        self.skip = (0..n).map(|i| comb[i] + self.dom.vs_lam[i] * horner(g, self.dom.lam[i])).collect();
        self.ch.observe_f128_slice(&self.skip);
        let z = self.ch.sample_f128();
        self.z = z;
        let wall = self.dom.lag_comb(z);
        let wl = self.dom.lag_l(z);
        self.run = dot(&self.skip, &wall);
        self.vc = dot(c, &wl);
        self.cc = dot(&comb, &wall) + self.vc;
        self.vsg = self.dom.vs(z) * horner(g, z);
        self.ev = Some(R1Ev::rs(self.dom, z));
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
struct StackCh<'z, 'a, Ch: Challenger> { drv: &'z mut Zc<'a, Ch>, pend: Vec<F>, stage: usize, mism: usize }
impl<'z, 'a, Ch: Challenger> StackCh<'z, 'a, Ch> {
    fn request(&mut self, n: usize) -> Vec<F> {
        let pend = std::mem::take(&mut self.pend);
        let nl = 1usize << self.drv.p.ks;
        let ans = match self.stage {
            // Flock's r_skip: six values its protocol never uses (PROTOCOL_Q step 2); not drawn from the transcript
            0 => { if n != self.drv.p.ks { self.mism += 1; } vec![Z0; n] }
            1 => { let r = self.drv.start(); let np = self.drv.p.pins.len(); if n != r.len() - np { self.mism += 1; } r[np..np + n].to_vec() }
            2 => { if pend.len() != 2 * nl { self.mism += 1; } if self.drv.p.nmsg != nl { vec![self.drv.skip_ag()] } else { vec![self.drv.skip1(&pend[..nl], &pend[nl..])] } }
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
    let (claim, cap, mism, stage) = {
        let mut sch = StackCh { drv: &mut drv, pend: Vec::new(), stage: 0, mism: 0 };
        // the adapter is used by one thread at a time (the zero-check's transcript owner); the raw pointer only carries it into the pool
        let sp = SendPtr(&mut sch as *mut StackCh<Ch>);
        // `live3`: the caller guarantees the fourth quarter is uniform (A and z zero, B the same in every block), so the big
        // zero-check passes skip it (flock_core::ZOOK_LIVE_QUARTERS; same messages and claims).
        // Round 5 T1 carry-save Gate C screen knobs (TIMING ONLY; proofs from these modes are INVALID and are labelled so):
        //   CS_LIVE=q   q live quarters (2: the main zero-check on two live halves, 2^31 rows; 1: one 2^30-row instance = W' size)
        //   CS_RAND=1   no pins: r fully random; round one uses the trimmed random-point AG kernel with in-group weights eq(r[6..13])
        //   CS_WFOLD=1  repair (a): round one's AB arm also folds a 2^30-bit W' stand-in (quarter 2 of z) at r's block bits
        let cs_live: Option<usize> = std::env::var("CS_LIVE").ok().and_then(|s| s.parse().ok());
        let cs_rand = std::env::var_os("CS_RAND").is_some();
        let cs_wfold = std::env::var_os("CS_WFOLD").is_some();
        let live_q = cs_live.unwrap_or(if live3 { 3 } else { 4 });
        if cs_live.is_some() { println!("[cs] SCREEN MODE (invalid proofs): live quarters {live_q}, random r {cs_rand}, round-one W' fold {cs_wfold}"); }
        flock_core::ZOOK_LIVE_QUARTERS.store(live_q, std::sync::atomic::Ordering::Relaxed);
        if p.nmsg != 1 << p.ks {
            let pins: [F; 7] = p.pins[..7].try_into().unwrap();
            if !cs_rand { *flock_core::ZOOK_PINS.lock().unwrap() = Some(pins); }
            let (ap, bp, nw) = (a.as_ptr() as usize, b.as_ptr() as usize, 2 * a.len());
            let zq2 = z[2 * cells1..3 * cells1].as_ptr() as usize;
            let live = live_q;
            *flock_core::ZOOK_AB_HOOK.lock().unwrap() = Some(Box::new(move |rf: &[F]| {
                use rayon::prelude::*;
                // SAFETY: a and b outlive prove_zc; the hook is removed right after it returns
                let (aw, bw) = unsafe { (std::slice::from_raw_parts(ap as *const u64, nw), std::slice::from_raw_parts(bp as *const u64, nw)) };
                // group weights eq(r[7..26), g), g = (cell bit 6, block, quarter), as an outer product of two halves
                let rz = &rf[13..32];
                let (lo, hi) = (eqtab(&rz[..9]), eqtab(&rz[9..]));
                let ng = live << 17;
                let w: Vec<F> = (0..ng).into_par_iter().map(|g| lo[g & 511] * hi[g >> 9]).collect();
                let d7inv = F { lo: !0, hi: !0 }.inv();
                let kern = || if cs_rand { let om = eqtab(&rf[6..13]); ag_kernel::ag_suffix_rand_trim(aw, bw, &w, &om) } else { ag_kernel::ag_suffix(aw, bw, &w) };
                let s = if cs_wfold {
                    let t = Instant::now();
                    let (s, dw) = rayon::join(kern, || {
                        let t = Instant::now();
                        // SAFETY: z outlives prove_zc
                        let zw = unsafe { std::slice::from_raw_parts(zq2 as *const F, cells1) };
                        let eqb = flock_core::lincheck::build_eq_table(&rf[14..30]);
                        let v = flock_core::lincheck::partial_fold_packed_z_block_major_padded(zw, M, 14, q4::USEFUL, &eqb);
                        *CS_WR.lock().unwrap() = Some(v);
                        t.elapsed().as_secs_f64()
                    });
                    println!("[cs] round-one AB arm: kernel || W' fold at r: {:.2} ms (fold alone {:.2} ms)", t.elapsed().as_secs_f64() * 1e3, dw * 1e3);
                    s
                } else { kern() };
                *AG_S.lock().unwrap() = Some(s.into_iter().map(|x| x * d7inv).collect());
            }));
        }
        let (_proof, claim, cap) = flock_core::in_pool(move || { let sp = sp; let s = unsafe { &mut *sp.0 }; crate::zc::prove_zc(bytes_of(a), bytes_of(b), bytes_of(z), &[], MS, &padding, ab_inner, s) });
        flock_core::ZOOK_LIVE_QUARTERS.store(4, std::sync::atomic::Ordering::Relaxed);
        *flock_core::ZOOK_AB_HOOK.lock().unwrap() = None;
        *flock_core::ZOOK_PINS.lock().unwrap() = None;
        (claim, cap, sch.mism, sch.stage)
    };
    let mism = mism + (stage != 3 + p.l()) as usize;
    drv.a = claim.a_eval; drv.b = claim.b_eval; drv.e = drv.epre;
    let t0 = Instant::now();
    assert_eq!(claim.mlv_challenges.len(), 8 + 16 + 2);
    let eq = flock_core::lincheck::build_eq_table(&claim.mlv_challenges[8..24]);
    let mut zvec = Vec::with_capacity(3 * KB);
    if std::env::var_os("CS_WFOLD").is_some() {
        // carry-save screen: z halves (quarters 0, 1) at rho and at a second point (rho2 stand-in), the W' stand-in (quarter 2) at
        // rho; zvec = the three rho folds (as the incumbent's, so the unchanged tail runs); then the line-trick pass on W'.
        use rayon::prelude::*;
        let t = Instant::now();
        let pt2: Vec<F> = claim.mlv_challenges[8..24].iter().map(|x| *x * *x + ONE).collect();
        let eq2 = flock_core::lincheck::build_eq_table(&pt2);
        let calls: [(usize, &Vec<F>); 5] = [(0, &eq), (1, &eq), (2, &eq), (0, &eq2), (1, &eq2)];
        let parts: Vec<Vec<F>> = flock_core::in_pool(|| calls.par_iter().map(|&(k, e)| flock_core::lincheck::partial_fold_packed_z_block_major_padded(&z[k * cells1..(k + 1) * cells1], M, 14, q4::USEFUL, e)).collect());
        let d5 = t.elapsed().as_secs_f64();
        for part in &parts[..3] { zvec.extend_from_slice(part); }
        let t = Instant::now();
        let pin: Vec<F> = claim.mlv_challenges[..14].to_vec();
        let line = flock_core::in_pool(|| cs_inblock_dot(&z[2 * cells1..3 * cells1], &pin));
        let dl = t.elapsed().as_secs_f64();
        let wr = CS_WR.lock().unwrap().take().map(|v| v.len()).unwrap_or(0);
        println!("[cs] post-ZC passes: 5 folds (z halves at rho and rho2, W' at rho) {:.2} ms; W' line-trick in-block pass {:.2} ms (2^16 outputs {}); round-one W' fold kept: {} cells", d5 * 1e3, dl * 1e3, line.len(), wr);
    } else if std::env::var_os("ZC_ZFOLD_SEQ").is_some() {
        for k in 0..3 { zvec.extend_from_slice(&flock_core::in_pool(|| flock_core::lincheck::partial_fold_packed_z_block_major_padded(&z[k * cells1..(k + 1) * cells1], M, 14, q4::USEFUL, &eq))); }
    } else {
        // the three sub-instance folds side by side in one pool visit (same values; no idle tail between them)
        use rayon::prelude::*;
        let parts: Vec<Vec<F>> = flock_core::in_pool(|| (0..3usize).into_par_iter().map(|k| flock_core::lincheck::partial_fold_packed_z_block_major_padded(&z[k * cells1..(k + 1) * cells1], M, 14, q4::USEFUL, &eq)).collect());
        for part in &parts { zvec.extend_from_slice(part); }
    }
    let t_zf = t0.elapsed().as_secs_f64();
    let t_lock = t_all.elapsed().as_secs_f64();
    let t0 = Instant::now();
    let banks = cap.fold8.as_deref().expect("64-bank C capture (DirectFold8 on)");
    let out = tail_with_dummy(p, dom, lc, co, drv, &zvec, [banks, &[], &[]], 6, circ.tr, circ.pin, circ.dummy_b, commit_w2);
    let t_tail = t0.elapsed().as_secs_f64();
    RealOut { out, subs: Vec::new(), mism, t_total: t_all.elapsed().as_secs_f64(), t_ab, t_zf, t_lock, t_tail }
}
