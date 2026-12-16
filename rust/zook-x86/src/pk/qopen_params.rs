//! qopen_params: shape of the Design Q opening (levels, oracles, queries, proof-of-work) at full size and at reduced test sizes.
//! Full size: isolated rate-2/3 candidate, 32 lanes, level-0 sixteenths 7..15, 19-bit query PoW at all four levels.
//! Exact profile: parameter-model/output.json, L0_rate_two_thirds_retuned_pads. The documented UD ledger models
//! 100.784662653 bits; expected proof 475411.548 B, maximum 496192 B within its serializer model. UNPROVED prototype.
use crate::qopen_code::QDomain;

/// One stage / oracle level (SPEC section 3.3 LAY-DP): `m = 2^mu` columns, `b` body rows, `kappa` fresh pad rows at the aligned high
/// block `[b, b + kappa)`, `c` carried rows; message length `K = b + kappa + c`; `t` queries (drawn with replacement).
#[derive(Clone, Debug)]
pub struct LevelShape {
    pub mu: usize,
    pub b: usize,
    pub c: usize,
    pub kappa: usize,
    pub t: usize,
    pub domain: QDomain,
    /// INTERFACES section 6 pad rule 2: carried rows at `[b, b + c)`, pads at `[2^p, 2^p + kappa)` with `2^p >= max(b + c, kappa)`
    /// minimal (rows in between are zero). Rule 1 (false): pads at `[b, b + kappa)`, carried at `[b + kappa, K)`.
    pub rule2: bool,
}
impl LevelShape {
    pub fn m(&self) -> usize { 1 << self.mu }
    pub fn pad_at(&self) -> usize { if self.rule2 { (self.b + self.c).max(self.kappa).next_power_of_two() } else { self.b } }
    pub fn carried_at(&self) -> usize { if self.rule2 { self.b } else { self.b + self.kappa } }
    pub fn k(&self) -> usize { if self.rule2 { self.pad_at() + self.kappa } else { self.b + self.kappa + self.c } }
    pub fn n(&self) -> usize { self.domain.n() }
}

/// W2 = Enc_2(pads || aux || M_0 || ... || M_{S-1}), pad-first, one column.
#[derive(Clone, Debug)]
pub struct W2Shape {
    pub kappa: usize,
    pub n_aux: usize,
    pub t: usize,
    pub domain: QDomain,
}

/// Row structure of the level-0 message (the packed witness): `nsub` sub-instances, `2^log_blocks` blocks each, `hrows` rows per block,
/// `m0` lanes per row. Row `r = (k * nblk + blk) * hrows + h`, lane `c`, committed cell `j = h * m0 + c` of block `blk` of sub-instance `k`.
/// Design Q: 3 sub-instances x 2^16 blocks x 4 rows x 32 lanes = 3 * 2^23 cells.
#[derive(Clone, Copy, Debug)]
pub struct L0Geom {
    pub nsub: usize,
    pub log_blocks: usize,
    pub hrows: usize,
}
impl L0Geom {
    pub fn nblk(&self) -> usize { 1 << self.log_blocks }
    pub fn body_rows(&self) -> usize { self.nsub * self.nblk() * self.hrows }
}

#[derive(Clone, Debug)]
pub struct OpenShape {
    pub name: &'static str,
    pub levels: Vec<LevelShape>,
    pub w2: W2Shape,
    /// proof-of-work bits before each query round: switches s < S-1 and the terminal queries (length S)
    pub pow_bits: Vec<u32>,
    pub geom: L0Geom,
}

impl OpenShape {
    pub fn s(&self) -> usize { self.levels.len() }
    pub fn m0(&self) -> usize { self.levels[0].m() }
    /// ZK_OFF >= 2 (revealed claims): there is no W2, so K2 = 0.
    pub fn k2(&self) -> usize { if !crate::zc::hidden() { return 0; } self.w2.kappa + self.w2.n_aux + 2 * self.levels.iter().map(|l| l.mu).sum::<usize>() }
    /// first index in W2's coefficient vector of the fold mask M_s
    pub fn mask_offset(&self, s: usize) -> usize { self.w2.kappa + self.w2.n_aux + 2 * self.levels[..s].iter().map(|l| l.mu).sum::<usize>() }
    /// terminal message length N_S = K_{S-1}
    #[cfg(test)] pub fn n_s(&self) -> usize { self.levels.last().unwrap().k() }

    pub fn validate(&self) -> Result<(), String> {
        if self.levels.is_empty() || self.pow_bits.len() != self.s() { return Err("pow_bits must have one entry per level".into()); }
        let l0 = &self.levels[0];
        if self.geom.body_rows() != l0.b { return Err(format!("level 0: nsub*nblk*hrows = {} != B_0 = {}", self.geom.body_rows(), l0.b)); }
        for (s, l) in self.levels.iter().enumerate() {
            l.domain.validate()?;
            if l.mu == 0 { return Err("mu = 0 stages are not supported".into()); }
            if l.t == 0 { return Err(format!("level {s}: t = 0")); }
            if s > 0 {
                if l.k() > l.n() { return Err(format!("level {s}: K = {} > n = {}", l.k(), l.n())); }
                if l.domain.trees.len() != 1 || l.domain.trees[0] != (l.n(), l.n()) || l.domain.dim != ceil_log2_exact(l.n()) + 1 { return Err(format!("level {s}: later levels use the upper half of dimension d+1")); }
                let p = &self.levels[s - 1];
                if l.b * l.m() != p.b { return Err(format!("level {s}: m_s B_s != B_(s-1)")); }
                if l.c != (p.k() - p.b).div_ceil(l.m()) { return Err(format!("level {s}: C_s != ceil((K_(s-1) - B_(s-1))/m_s)")); }
                let top = if p.b % 3 == 0 && (p.b / 3).is_power_of_two() { 3 } else { 1 };
                if !(p.b / top).is_power_of_two() || (p.b / top) % l.m() != 0 { return Err(format!("level {s}: B_(s-1) must be top * 2^x with 2^x divisible by m_s")); }
            }
        }
        if !crate::zc::hidden() {
            // revealed claims: no pads, no carried rows, no W2 (its entry is a placeholder)
            if self.levels.iter().any(|l| l.c != 0 || l.kappa != 0 || l.rule2) { return Err("revealed shape: pads / carried rows present".into()); }
            return Ok(());
        }
        self.w2.domain.validate()?;
        let d2 = &self.w2.domain;
        if d2.trees.len() != 1 || d2.trees[0] != (d2.n(), d2.n()) { return Err("W2 uses the upper half".into()); }
        if self.k2() > d2.n() { return Err("W2 does not fit its domain".into()); }
        Ok(())
    }

    /// DIAGNOSTIC ONLY (ZK_OFF >= 2, X86_FULL/ZK_OFF.md; NOT zero knowledge): the revealed-claims shape. Same bodies, lanes and
    /// level-0..2 domains as `design_q`; no pad rows and no carried rows (the level-0 message is the 786,432 body rows, K_3 = 192);
    /// no W2 (the `w2` entry is a placeholder that is never committed, absorbed or queried). `t` (queries per level), `pow`
    /// (grinding bits per query round) and `d` (log2 of the domain size of levels 1, 2, 3) are the caller's: mode 2 keeps
    /// design_q's, mode 3 takes the retuned profile.
    pub fn revealed(t: [usize; 4], pow: [u32; 4], d: [usize; 3]) -> Self {
        let up = |mu, b, t, d: usize| LevelShape { mu, b, c: 0, kappa: 0, t, domain: QDomain::upper_half(d), rule2: false };
        Self {
            name: "zk_off_revealed_claims_diagnostic_20261206",
            levels: vec![
                LevelShape { mu: 5, b: 786_432, c: 0, kappa: 0, t: t[0], domain: QDomain::sixteenths(21, 7), rule2: false },
                up(4, 49_152, t[1], d[0]),
                up(4, 3_072, t[2], d[1]),
                up(4, 192, t[3], d[2]),
            ],
            w2: W2Shape { kappa: 0, n_aux: 0, t: 0, domain: QDomain::upper_half(1) },
            pow_bits: pow.to_vec(),
            geom: L0Geom { nsub: 3, log_blocks: 16, hrows: 4 },
        }
    }

    /// Rate-2/3 candidate: 32 lanes, 19-bit query PoW x4, all levels unique-decoding in the sizing model.
    /// Pads >= distinct query budgets: [320,112,114,111]; W2 has 102 pads and 102 queries.
    /// Last-level rule 2 gives K_3=367; W2 has 129 auxiliary cells, K2=265, n2=2048.
    pub fn design_q() -> Self {
        let up = |mu, b, c, kappa, t, d: usize, rule2| LevelShape { mu, b, c, kappa, t, domain: QDomain::upper_half(d), rule2 };
        Self {
            name: "design_q_hg_ud_l1half_q320_156_114_111_node28_20261130",
            // Independent retained model closes the assumed UD ledger at 100.784662653 bits.
            // This is parameter arithmetic, not a security proof for packed Zook or Fiat-Shamir.
            // The new domain removes sixteenth 6; both prover and verifier use sixteenths 7..15.
            levels: vec![
                LevelShape { mu: 5, b: 786_432, c: 9, kappa: 320, t: 320, domain: QDomain::sixteenths(21, 7), rule2: false }, // AG: 9 carried rows (257 coins)
                up(4, 49_152, 21, 156, 156, 17, false),  // HASH_GEOM: L1 domain halved (2^17), UD, 156 queries (28-byte nodes pay for it)
                up(4, 3_072, 12, 114, 114, 14, false),   // C_2 = ceil((K_1 - B_1)/16) = ceil(177/16) = 12
                up(4, 192, 8, 111, 111, 11, true),
            ],
            w2: W2Shape { kappa: 102, n_aux: 129, t: 102, domain: QDomain::upper_half(11) },
            pow_bits: vec![19; 4],
            geom: L0Geom { nsub: 3, log_blocks: 16, hrows: 4 },
        }
    }

    /// Reduced size A: 4 lanes (mu 2), body 3 x 4 blocks x 2 rows = 24... see tests; three later levels, carried rows at level 0.
    #[cfg(test)] pub fn reduced_a() -> Self {
        let up = |mu, b, c, kappa, t, d: usize| LevelShape { mu, b, c, kappa, t, domain: QDomain::upper_half(d), rule2: false };
        // level 0: B0 = 3 * 16 * 2 = 96 rows, kappa 6, C0 = 3 -> K0 = 105; dim 9, sixteenths 6..15 (n0 = 320)
        // level 1: m = 4, B1 = 24, C1 = ceil(9/4) = 3, kappa 5 -> K1 = 32 (d = 6, n = 64)
        // level 2: m = 4, B2 = 6, C2 = ceil(8/4) = 2, kappa 4 -> K2 = 12 (d = 5)
        // level 3: m = 2, B3 = 3, C3 = ceil(6/2) = 3, kappa 3 -> K3 = 9 (d = 4)
        Self {
            name: "reduced_a",
            levels: vec![
                LevelShape { mu: 2, b: 96, c: 3, kappa: 6, t: 7, domain: QDomain::sixteenths(9, 6), rule2: false },
                up(2, 24, 3, 5, 6, 6),
                up(2, 6, 2, 4, 5, 5),
                up(1, 3, 3, 3, 4, 4),
            ],
            w2: W2Shape { kappa: 5, n_aux: 4, t: 5, domain: QDomain::upper_half(6) },
            pow_bits: vec![6; 4],
            geom: L0Geom { nsub: 3, log_blocks: 4, hrows: 2 },
        }
    }

    /// Reduced size B: 8 lanes (mu 3), no carried rows at level 0, two later levels.
    #[cfg(test)] pub fn reduced_b() -> Self {
        let up = |mu, b, c, kappa, t, d: usize| LevelShape { mu, b, c, kappa, t, domain: QDomain::upper_half(d), rule2: false };
        // level 0: B0 = 3 * 8 * 2 = 48... use nblk 8 hrows 2 -> 48, kappa 5, C0 = 0 -> K0 = 53, dim 8 (n0 = 10 * 16 = 160)
        // level 1: m = 4, B1 = 12, C1 = ceil(5/4) = 2, kappa 4 -> K1 = 18 (d = 5)
        // level 2: m = 2, B2 = 6, C2 = ceil(6/2) = 3, kappa 3 -> K2 = 12 (d = 4)
        Self {
            name: "reduced_b",
            levels: vec![
                LevelShape { mu: 3, b: 48, c: 0, kappa: 5, t: 6, domain: QDomain::sixteenths(8, 6), rule2: false },
                up(2, 12, 2, 4, 5, 5),
                up(1, 6, 3, 3, 4, 4),
            ],
            w2: W2Shape { kappa: 4, n_aux: 3, t: 4, domain: QDomain::upper_half(5) },
            pow_bits: vec![5; 3],
            geom: L0Geom { nsub: 3, log_blocks: 3, hrows: 2 },
        }
    }
}

impl OpenShape {
    /// Reduced size C: like Design Q (bodies 3 * 2^x, carried rows at level 0, rule-2 last level).
    #[cfg(test)] pub fn reduced_c() -> Self {
        let up = |mu, b, c, kappa, t, d: usize, rule2| LevelShape { mu, b, c, kappa, t, domain: QDomain::upper_half(d), rule2 };
        // level 0: B0 = 3 * 16 * 2 = 96, kappa 6, C0 = 3 (K0 = 105); level 1: m 4, B1 = 24, C1 = 3, kappa 5 (K1 = 32);
        // level 2: m 4, B2 = 6, C2 = 2, kappa 4 (K2 = 12); level 3 (rule 2): m 2, B3 = 3, C3 = ceil(6/2) = 3, kappa 5:
        // pads at 2^p >= max(6, 5) = 8, K3 = 13
        Self {
            name: "reduced_c",
            levels: vec![
                LevelShape { mu: 2, b: 96, c: 3, kappa: 6, t: 7, domain: QDomain::sixteenths(9, 6), rule2: false },
                up(2, 24, 3, 5, 6, 6, false),
                up(2, 6, 2, 4, 5, 5, false),
                up(1, 3, 3, 5, 6, 4, true),
            ],
            w2: W2Shape { kappa: 5, n_aux: 6, t: 5, domain: QDomain::upper_half(6) },
            pow_bits: vec![6; 4],
            geom: L0Geom { nsub: 3, log_blocks: 4, hrows: 2 },
        }
    }
}

fn ceil_log2_exact(n: usize) -> usize { assert!(n.is_power_of_two()); n.trailing_zeros() as usize }

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn shapes_are_consistent() {
        for p in [OpenShape::design_q(), OpenShape::reduced_a(), OpenShape::reduced_b(), OpenShape::reduced_c()] {
            p.validate().unwrap_or_else(|e| panic!("{}: {e}", p.name));
        }
        let q = OpenShape::design_q();
        assert_eq!(q.levels[0].k(), 786_758);
        assert_eq!(q.levels[1].k(), 49_329);
        assert_eq!(q.levels[3].k(), 367);
        assert_eq!(q.levels[3].pad_at(), 256);
        assert_eq!(q.levels[0].n(), 1_179_648);
        assert_eq!(q.k2(), 265);
        assert_eq!(q.n_s(), 367);
        assert_eq!(q.m0() * q.geom.body_rows(), 3 * (1 << 23));
    }
}
