//! qverify: shape parameters of the Design Q back end (levels, oracles, queries, proof-of-work), full size and reduced test sizes.
//! Isolated rate-2/3 profile from parameter-model/output.json, L0_rate_two_thirds_retuned_pads.
//! 32 lanes, sixteenths 7..15, 19-bit PoW before each query round; assumed UD ledger 100.784662653 bits.
//! Expected 475411.548 B / modeled maximum 496192 B. These are sizing calculations, not a cryptographic proof.
use crate::qverify_code::Domain;

#[derive(Clone, Debug)]
pub struct LevelShape {
    pub mu: usize,
    /// body rows per column B (3 * 2^x at the real levels), carried rows C, pads kappa, queries t_s (with replacement, INV-6)
    pub b: usize,
    pub c: usize,
    pub kappa: usize,
    pub t: usize,
    pub domain: Domain,
    /// INTERFACES section 6. Rule 1: pads at [B, B+kappa), carried at [B+kappa, B+kappa+C), K = B+kappa+C (needs kappa <= 2^x,
    /// x = trailing zeros of B). Rule 2: carried at [B, B+C), pads at [2^p, 2^p+kappa), 2^p >= max(B+C, kappa) minimal,
    /// K = 2^p + kappa; rows in between are zero.
    pub pad_rule: u8,
}
impl LevelShape {
    pub fn m(&self) -> usize { 1 << self.mu }
    /// 2^p of rule 2
    pub fn p2(&self) -> usize { (self.b + self.c).max(self.kappa).next_power_of_two() }
    pub fn pad_start(&self) -> usize { if self.pad_rule == 1 { self.b } else { self.p2() } }
    pub fn carried_start(&self) -> usize { if self.pad_rule == 1 { self.b + self.kappa } else { self.b } }
    pub fn k(&self) -> usize { if self.pad_rule == 1 { self.b + self.kappa + self.c } else { self.p2() + self.kappa } }
    /// x with B = top * 2^x, top odd
    pub fn x(&self) -> usize { self.b.trailing_zeros() as usize }
}

/// The auxiliary word W2 = Enc_2(pads || aux cells || M_0 || ... || M_{S-1}), pad-first, one column.
#[derive(Clone, Debug)]
pub struct W2Shape {
    pub kappa: usize,
    /// cells between the pads and the fold masks (Design Q: the four gadget cells rho1, rho2, rho1 rho2, rho1 b + rho2 a)
    pub n_aux: usize,
    pub t: usize,
    pub domain: Domain,
}

#[derive(Clone, Debug)]
pub struct Params {
    pub name: &'static str,
    pub levels: Vec<LevelShape>,
    pub w2: W2Shape,
    /// proof-of-work bits before each query round: one per switch (s < S-1) and one before the terminal queries (length S)
    pub pow_bits: Vec<u32>,
    /// cells of the front-end messages (3 lm + 3), carried opaquely in the proof; Design Q: lm = 25
    pub front_cells: usize,
    /// LD profile: OOD samples at the switch s -> s+1 (empty = none). See `qopen_params::OpenShape::ood`.
    pub ood: Vec<usize>,
    /// LD profile: proof-of-work bits before every fold challenge of level s (and, for the last level, before gamma). Empty = none.
    pub fold_pow_bits: Vec<u32>,
}

impl Params {
    pub fn s(&self) -> usize { self.levels.len() }
    pub fn k2(&self) -> usize { self.w2.kappa + self.w2.n_aux + 2 * self.levels.iter().map(|l| l.mu).sum::<usize>() }
    /// index in W2's coefficient vector of the first cell of the fold mask M_s
    pub fn mask_offset(&self, s: usize) -> usize {
        self.w2.kappa + self.w2.n_aux + 2 * self.levels[..s].iter().map(|l| l.mu).sum::<usize>()
    }
    /// terminal message length N_S = K_{S-1}
    pub fn n_s(&self) -> usize { self.levels.last().unwrap().k() }
    pub fn ood_at(&self, s: usize) -> usize { self.ood.get(s).copied().unwrap_or(0) }
    pub fn fold_bits(&self, s: usize) -> u32 { self.fold_pow_bits.get(s).copied().unwrap_or(0) }
    /// number of OOD point coordinates for the message of level `s` (s >= 1): ceil(log2 K_s) row bits (low first), then mu_s column bits
    pub fn ood_vars(&self, s: usize) -> (usize, usize) {
        let l = &self.levels[s];
        let k = l.k();
        let nr = if k <= 1 { 0 } else { (usize::BITS - (k - 1).leading_zeros()) as usize };
        (nr, l.mu)
    }

    pub fn validate(&self) -> Result<(), String> {
        if self.levels.is_empty() || self.pow_bits.len() != self.s() { return Err("pow_bits must have one entry per level".into()); }
        if !self.ood.is_empty() && self.ood.len() + 1 != self.s() { return Err("ood must have one entry per switch".into()); }
        if !self.fold_pow_bits.is_empty() && self.fold_pow_bits.len() != self.s() { return Err("fold_pow_bits must have one entry per level".into()); }
        for (s, l) in self.levels.iter().enumerate() {
            l.domain.validate()?;
            if l.mu == 0 { return Err("mu = 0 stages are not supported".into()); }
            if l.k() > (1usize << l.domain.d) || l.k() > l.domain.n() { return Err(format!("level {s}: K = {} does not fit the domain", l.k())); }
            if l.t == 0 || l.t > l.domain.n() { return Err(format!("level {s}: bad t")); }
            if l.pad_rule == 1 && l.kappa > (1usize << l.x()) { return Err(format!("level {s}: rule 1 needs kappa <= 2^x")); }
            if l.pad_rule != 1 && l.pad_rule != 2 { return Err(format!("level {s}: pad rule")); }
            if s > 0 {
                let p = &self.levels[s - 1];
                if l.b * l.m() != p.b { return Err(format!("level {s}: m_s B_s != B_(s-1)")); }
                if p.x() < l.mu { return Err(format!("level {s}: column bits must lie below the sub-instance digit (x_(s-1) >= mu_s)")); }
                if l.c != (p.k() - p.b + self.ood_at(s - 1)).div_ceil(l.m()) { return Err(format!("level {s}: C_s != ceil((K_(s-1) - B_(s-1) + t_ood)/m_s)")); }
            }
        }
        self.w2.domain.validate()?;
        if self.k2() > self.w2.domain.n() || self.k2() > (1usize << self.w2.domain.d) { return Err("W2 does not fit its domain".into()); }
        Ok(())
    }

    /// Rate-2/3 candidate: 32 lanes, all-UD sizing model, 19-bit query PoW x4. All pad counts cover the query budgets.
    pub fn design_q() -> Self {
        let lv = |mu, b, c, kappa, t, d: usize, trees: Vec<(usize, usize)>, pad_rule| LevelShape { mu, b, c, kappa, t, domain: Domain { d, trees, affine: true }, pad_rule };
        let sx = 1usize << 17; // one sixteenth of the 2^21 ambient domain
        let mut me = Self {
            name: "design_q_rate_two_thirds_ud_pow19x4_20261129",
            // Modeled ledger 100.784662653 bits; maximum 496192 B within the retained serializer model.
            // Packed-protocol and compiled security remain unproved; this is a new parameter profile.
            levels: vec![
                lv(5, 786_432, 9, 320, 320, 21, vec![(7 * sx, sx), (8 * sx, 8 * sx)], 1),
                lv(4, 49_152, 21, 112, 112, 18, vec![(0, 1 << 18)], 1),
                lv(4, 3_072, 9, 114, 114, 14, vec![(0, 1 << 14)], 1),
                lv(4, 192, 8, 111, 111, 11, vec![(0, 1 << 11)], 2),
            ],
            w2: W2Shape { kappa: 102, n_aux: 129, t: 102, domain: Domain::single(11, true) },
            pow_bits: vec![19; 4],
            front_cells: 257, // AG: 158-cell round-one message
            ood: vec![],
            fold_pow_bits: vec![],
        };
        me.levels[0].domain.affine = false; // INV-7': level 0 is the LINEAR standard domain, ambient positions [7 * 2^17, 2^21)
        me
    }

    /// LD profile (zx6-ld); mirrors `qopen_params::OpenShape::design_q_ld` (checked equal in `Ctx::new`). Modeled ledger 100.651 bits
    /// (eq zero-evader; 100.530 with the univariate bound of ld_model.py), modeled maximum 498,520 B. UNPROVED for packed Zook.
    pub fn design_q_ld() -> Self {
        let lv = |mu, b, c, kappa, t, d: usize, trees: Vec<(usize, usize)>, pad_rule| LevelShape { mu, b, c, kappa, t, domain: Domain { d, trees, affine: true }, pad_rule };
        let sx = 1usize << 17;
        let mut me = Self {
            name: "design_q_ld_eta035_l1l2half_ood1_fold19_17_14_20261130",
            levels: vec![
                lv(5, 786_432, 9, 320, 320, 21, vec![(7 * sx, sx), (8 * sx, 8 * sx)], 1),
                lv(4, 49_152, 21, 135, 135, 17, vec![(0, 1 << 17)], 1),
                lv(4, 3_072, 10, 142, 142, 13, vec![(0, 1 << 13)], 1),
                lv(4, 192, 10, 70, 70, 11, vec![(0, 1 << 11)], 2),
            ],
            w2: W2Shape { kappa: 102, n_aux: 129, t: 102, domain: Domain::single(11, true) },
            pow_bits: vec![19; 4],
            front_cells: 257,
            ood: vec![1, 1, 1],
            fold_pow_bits: vec![0, 19, 17, 14],
        };
        me.levels[0].domain.affine = false;
        me
    }

    /// Reduced size, three levels, bodies 3 * 2^x (48, 12, 3), carried rows at every level, last level pad rule 2.
    pub fn reduced_a() -> Self {
        let lv = |mu, b, c, kappa, t, d: usize, trees: Vec<(usize, usize)>, pad_rule| LevelShape { mu, b, c, kappa, t, domain: Domain { d, trees, affine: true }, pad_rule };
        let mut me = Self {
            name: "reduced_a",
            levels: vec![
                lv(2, 48, 2, 6, 6, 9, vec![(192, 64), (256, 256)], 1),
                lv(2, 12, 2, 4, 5, 7, vec![(0, 128)], 1),
                lv(2, 3, 2, 4, 4, 5, vec![(0, 32)], 2),
            ],
            w2: W2Shape { kappa: 6, n_aux: 4, t: 5, domain: Domain::single(6, true) },
            pow_bits: vec![8; 3],
            front_cells: 9,
            ood: vec![],
            fold_pow_bits: vec![],
        };
        me.levels[0].domain.affine = false; // as design_q: level 0 on a linear ambient range
        me
    }

    /// Reduced size, two levels with different column counts (mu 3 then 1), body 24 then 12, last level pad rule 2.
    pub fn reduced_b() -> Self {
        let lv = |mu, b, c, kappa, t, d: usize, trees: Vec<(usize, usize)>, pad_rule| LevelShape { mu, b, c, kappa, t, domain: Domain { d, trees, affine: true }, pad_rule };
        Self {
            name: "reduced_b",
            levels: vec![
                lv(3, 24, 1, 5, 5, 8, vec![(0, 128)], 1),
                lv(1, 12, 3, 6, 4, 6, vec![(0, 64)], 2),
            ],
            w2: W2Shape { kappa: 5, n_aux: 2, t: 4, domain: Domain::single(5, true) },
            pow_bits: vec![6, 6],
            front_cells: 5,
            ood: vec![],
            fold_pow_bits: vec![],
        }
    }

    /// Reduced size, power-of-two bodies (top digit count 1), three levels, rule 1 then rule 2 on the last level.
    pub fn reduced_c() -> Self {
        let lv = |mu, b, c, kappa, t, d: usize, trees: Vec<(usize, usize)>, pad_rule| LevelShape { mu, b, c, kappa, t, domain: Domain { d, trees, affine: true }, pad_rule };
        let mut me = Self {
            name: "reduced_c",
            levels: vec![
                lv(2, 32, 2, 5, 5, 8, vec![(64, 64), (128, 128)], 1),
                lv(2, 8, 2, 8, 4, 6, vec![(0, 64)], 1),
                lv(1, 4, 5, 5, 4, 5, vec![(0, 32)], 2),
            ],
            w2: W2Shape { kappa: 5, n_aux: 3, t: 4, domain: Domain::single(5, true) },
            pow_bits: vec![6; 3],
            front_cells: 4,
            ood: vec![],
            fold_pow_bits: vec![],
        };
        me.levels[0].domain.affine = false;
        me
    }

    /// Reduced size, a rule-2 level in the MIDDLE (so the `rest` of INTERFACES 6 contains the unused rows), bodies 48, 12, 6.
    pub fn reduced_d() -> Self {
        let lv = |mu, b, c, kappa, t, d: usize, trees: Vec<(usize, usize)>, pad_rule| LevelShape { mu, b, c, kappa, t, domain: Domain { d, trees, affine: true }, pad_rule };
        let mut me = Self {
            name: "reduced_d",
            levels: vec![
                lv(2, 48, 2, 6, 6, 9, vec![(192, 64), (256, 256)], 1),
                lv(2, 12, 2, 6, 5, 6, vec![(0, 64)], 2),
                lv(1, 6, 5, 2, 4, 5, vec![(0, 32)], 1),
            ],
            w2: W2Shape { kappa: 5, n_aux: 3, t: 4, domain: Domain::single(5, true) },
            pow_bits: vec![6; 3],
            front_cells: 4,
            ood: vec![],
            fold_pow_bits: vec![],
        };
        me.levels[0].domain.affine = false;
        me
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn shapes_are_consistent() {
        for p in [Params::design_q(), Params::reduced_a(), Params::reduced_b(), Params::reduced_c(), Params::reduced_d()] {
            p.validate().unwrap_or_else(|e| panic!("{}: {e}", p.name));
        }
        let q = Params::design_q();
        assert_eq!(q.levels.iter().map(|l| l.k()).collect::<Vec<_>>(), vec![786_758, 49_285, 3_195, 367]);
        assert_eq!(q.levels[0].domain.n(), 1_179_648);
        assert_eq!(q.k2(), 265);
        assert_eq!(q.n_s(), 367);
        assert_eq!(q.levels[3].pad_start(), 256);
        assert_eq!(q.levels[3].carried_start(), 192);
    }
}
