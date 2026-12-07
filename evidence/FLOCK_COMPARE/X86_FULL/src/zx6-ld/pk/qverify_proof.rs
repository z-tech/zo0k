//! qverify: the back-end proof object, its wire serialisation and the proof-size accountant.
//!
//! WIRE FORMAT (implicit lengths: every length is a function of `Params` and of the Fiat-Shamir queries the verifier derives, so no
//! framing bytes are counted; there is NO parser in this prototype, the verifier takes the struct). Field cells are 16 bytes
//! (lo, hi little endian), salts 16, digests 32, nonces 8. Order = transcript order:
//!   w1 roots | front cells except the last | w2 root | last front cell (z_sq) | per stage: fold (c0,c2) pairs | per switch s<S-1: O_{s+1} roots, nonce, rows(O_s) cells,
//!   salts, siblings | terminal: mu', u_a, u2, nonce, rows(O_{S-1}) [m+1 lanes: data then the G_a blinder lane] cells/salts/siblings,
//!   W2 [2 lanes: W2 then the G2 blinder lane] cells/salts/siblings.
//!   LD PROFILE (zx6-ld): after each fold message (c0, c2) of a level with fold grinding, that round's 8-byte nonce; after the roots of
//!   O_{s+1}, the t_ood OOD answers (16 B each) before the query nonce; after mu', the gamma nonce when the last level grinds.
//!   MERGED BLINDERS (change (A)): no separate G_a/G2 roots or openings; G_a is the last lane of O_{S-1} and G2 the second lane of W2,
//!   so their roots are O_{S-1}'s (already absorbed at the last switch) and W2's (absorbed after eta).
use crate::qverify_code::F;
use crate::qverify_params::Params;
use flock_core::merkle::Hash;

/// An opening of distinct sorted positions: `cells` is `positions x cells_per_row`, row-major.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Opening {
    pub cells: Vec<F>,
    pub salts: Vec<[u8; 16]>,
    pub siblings: Vec<Hash>,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Proof {
    pub w1_roots: Vec<Hash>,
    pub w2_roots: Vec<Hash>,
    /// opaque front-end messages (3 lm + 3 cells); absorbed, not checked here
    pub front_cells: Vec<F>,
    /// folds[s][j] = (c0, c2)
    pub folds: Vec<Vec<[F; 2]>>,
    /// roots of O_{s+1}, s = 0..S-2
    pub next_roots: Vec<Vec<Hash>>,
    /// proof-of-work nonces: one before each of the S query rounds (S-1 switches, then the terminal)
    pub nonces: Vec<u64>,
    /// opening of O_s at Q_s, s = 0..S-1. The last (s = S-1) has `m+1` cells per row: the m data lanes then the G_a blinder lane.
    pub open: Vec<Opening>,
    pub mu_prime: F,
    pub u_a: Vec<F>,
    pub u2: Vec<F>,
    /// opening of W2 at Q_{S-1}: 2 cells per row, the W2 cell then the G2 blinder cell.
    pub w2_open: Opening,
    /// LD: OOD answers at the switch s -> s+1 (`ood[s]`, length `p.ood_at(s)`), s = 0..S-2
    pub ood: Vec<Vec<F>>,
    /// LD: fold-grinding nonces, `fold_nonces[s][j]` for every fold round j of a level with `fold_bits(s) > 0` (else empty)
    pub fold_nonces: Vec<Vec<u64>>,
    /// LD: grinding nonce before gamma (one entry when the last level grinds, else empty)
    pub gamma_nonce: Vec<u64>,
}

fn put_cells(out: &mut Vec<u8>, c: &[F]) {
    for x in c {
        out.extend_from_slice(&x.lo.to_le_bytes());
        out.extend_from_slice(&x.hi.to_le_bytes());
    }
}
fn put_hashes(out: &mut Vec<u8>, h: &[Hash]) {
    for x in h {
        out.extend_from_slice(x);
    }
}
fn put_open(out: &mut Vec<u8>, o: &Opening) {
    put_cells(out, &o.cells);
    for s in &o.salts {
        out.extend_from_slice(s);
    }
    put_hashes(out, &o.siblings);
}

impl Proof {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut o = Vec::new();
        put_hashes(&mut o, &self.w1_roots);
        // INTERFACES 4: the W2 root comes after all front cells but the last (z_sq), which follows it
        let nf = self.front_cells.len().saturating_sub(1);
        put_cells(&mut o, &self.front_cells[..nf]);
        put_hashes(&mut o, &self.w2_roots);
        put_cells(&mut o, &self.front_cells[nf..]);
        let s = self.folds.len();
        for st in 0..s {
            for (j, f) in self.folds[st].iter().enumerate() {
                put_cells(&mut o, f);
                if let Some(n) = self.fold_nonces.get(st).and_then(|v| v.get(j)) { o.extend_from_slice(&n.to_le_bytes()); }
            }
            if st + 1 < s {
                put_hashes(&mut o, &self.next_roots[st]);
                if let Some(a) = self.ood.get(st) { put_cells(&mut o, a); }
                o.extend_from_slice(&self.nonces[st].to_le_bytes());
                put_open(&mut o, &self.open[st]);
            }
        }
        put_cells(&mut o, &[self.mu_prime]);
        for n in &self.gamma_nonce { o.extend_from_slice(&n.to_le_bytes()); }
        put_cells(&mut o, &self.u_a);
        put_cells(&mut o, &self.u2);
        o.extend_from_slice(&self.nonces[s - 1].to_le_bytes());
        put_open(&mut o, &self.open[s - 1]); // O_{S-1} | G_a, m+1 lanes
        put_open(&mut o, &self.w2_open);     // W2 | G2, 2 lanes
        o
    }

    /// Byte count by the categories of `DESIGN_Q_CHECK/qprofile.py::bytes_model` (+ nonces, + front cells). Sums to `to_bytes().len()`.
    pub fn breakdown(&self) -> Vec<(&'static str, usize)> {
        let c = |v: usize| v * 16;
        let h = |v: usize| v * 32;
        let l0 = &self.open[0];
        let mut later_cells = 0;
        let mut later_salts = 0;
        let mut later_sib = 0;
        // later levels 1..S-1 (the last carries the merged G_a lane) and the merged W2|G2 opening
        for o in self.open[1..].iter().chain(std::iter::once(&self.w2_open)) {
            later_cells += o.cells.len();
            later_salts += o.salts.len();
            later_sib += o.siblings.len();
        }
        let roots = self.w1_roots.len() + self.w2_roots.len() + self.next_roots.iter().map(|r| r.len()).sum::<usize>();
        vec![
            ("L0 opened cells", c(l0.cells.len())),
            ("L0 salts", 16 * l0.salts.len()),
            ("L0 siblings", h(l0.siblings.len())),
            ("later levels (+G_a lane) + W2|G2 cells", c(later_cells)),
            ("later salts", 16 * later_salts),
            ("later siblings", h(later_sib)),
            ("roots", h(roots)),
            ("front msgs cells", c(self.front_cells.len())),
            ("fold msgs", c(2 * self.folds.iter().map(|f| f.len()).sum::<usize>())),
            ("1 cell (mu')", 16),
            ("terminal N_S cells (u_a)", c(self.u_a.len())),
            ("W2 explicit K2 cells (u2)", c(self.u2.len())),
            ("proof-of-work nonces", 8 * self.nonces.len()),
            ("LD: OOD answers", c(self.ood.iter().map(|v| v.len()).sum::<usize>())),
            ("LD: fold + gamma grinding nonces", 8 * (self.fold_nonces.iter().map(|v| v.len()).sum::<usize>() + self.gamma_nonce.len())),
        ]
    }

    pub fn size(&self) -> usize {
        self.breakdown().iter().map(|x| x.1).sum()
    }

    /// Shape check against the parameters (lengths only).
    pub fn shape_ok(&self, p: &Params) -> bool {
        let s = p.s();
        self.folds.len() == s
            && self.folds.iter().zip(&p.levels).all(|(f, l)| f.len() == l.mu)
            && self.next_roots.len() == s - 1
            && self.nonces.len() == s
            && self.open.len() == s
            && self.u_a.len() == p.n_s()
            && self.u2.len() == p.k2()
            && self.front_cells.len() == p.front_cells
            && (if p.ood.is_empty() { self.ood.iter().all(|v| v.is_empty()) } else { self.ood.len() == s - 1 && (0..s - 1).all(|i| self.ood[i].len() == p.ood_at(i)) })
            && (0..s).all(|i| self.fold_nonces.get(i).map_or(0, |v| v.len()) == if p.fold_bits(i) > 0 { p.levels[i].mu } else { 0 })
            && self.fold_nonces.len() <= s
            && self.gamma_nonce.len() == (p.fold_bits(s - 1) > 0) as usize
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn breakdown_sums_to_serialised_length() {
        let p = Proof {
            w1_roots: vec![[1; 32]; 2],
            w2_roots: vec![[2; 32]],
            front_cells: vec![F::ONE; 3],
            folds: vec![vec![[F::ONE; 2]; 2], vec![[F::ONE; 2]; 1]],
            next_roots: vec![vec![[3; 32]]],
            nonces: vec![5, 6],
            open: vec![Opening { cells: vec![F::ONE; 8], salts: vec![[0; 16]; 2], siblings: vec![[4; 32]; 5] }, Opening { cells: vec![F::ONE; 2], salts: vec![[0; 16]; 1], siblings: vec![[4; 32]; 3] }],
            mu_prime: F::ONE,
            u_a: vec![F::ONE; 4],
            u2: vec![F::ONE; 6],
            w2_open: Opening { cells: vec![F::ONE; 4], salts: vec![[0; 16]; 2], siblings: vec![[4; 32]; 2] },
            ..Default::default()
        };
        assert_eq!(p.to_bytes().len(), p.size());
    }
}
