//! B02 read-only probe (no proving, no timing). Prints bizook3's OWN `Layout` at the
//! credential shape and at the SPEC v3.3.1 / V04 exhibited sizes N = 2^16/19/20/23/24
//! (pure linear-opening statement: n = N, no triples, no members). SEC = 110 (crate default).
//! These are parameters of the Rust protocol, NOT of B^sm[Σ]; B02 withholds them from
//! any statement about the theorem (see B02.md §6).
use bizook3::protocol::{Layout, Triple};

fn credential() -> (Vec<Triple>, Vec<u32>) {
    // identical to src/tests.rs `full_size_statement()` (120 squarings, 18 general, 64 members)
    let mut t = Vec::new();
    for k in 0..120u32 {
        t.push(Triple { left: 2 * k, right: 2 * k, output: 2 * k + 1 });
    }
    for k in 0..18u32 {
        t.push(Triple { left: 240 + 3 * k, right: 241 + 3 * k, output: 242 + 3 * k });
    }
    (t, (0..64u32).map(|k| 1000 + k).collect())
}

fn show(name: &str, n: usize, tr: &[Triple], mem: &[u32]) {
    match Layout::new(n, tr, mem, 110) {
        Err(e) => println!("{name} n={n} ERR {e}"),
        Ok(l) => {
            let general = l.general.len();
            // explicit cells: z (1 + general), c_r, stage-0 (c0,c2) x3, stage-1 (c0,c2) x4, v2 (L1)
            let explicit = (1 + general) + 1 + 2 * 3 + 2 * 4 + l.l1;
            // opened row cells (16 per row in both trees; repeated indices counted)
            let opened = 16 * (l.t0 + l.t1);
            let oracle = 16 * (1usize << l.d0) + 16 * (1usize << l.d1);
            // accumulate_points multiplications (code.rs:219-268): per hit 2^lg block,
            // (lg - 6) transposed levels of 2^(lg-1) mults; per point what() 12 + low tree 63.
            let lg = l.m0.next_power_of_two().trailing_zeros() as usize;
            let blocks = (1usize << l.d0) >> lg;
            let acc = blocks * (lg - 6) * (1usize << (lg - 1)) + l.t0 * (12 + 63);
            println!(
                "{name} n={n} L0={} P0={} m0={} D0=2^{} t0={} L1={} D1=2^{} t1={} proof_len={} \
                 explicit_cells={} opened_cells={} reads={} oracle_cells={} squarings={} general={} \
                 accumulate_points_mults(all {} blocks hit)={}",
                l.l0, l.p0, l.m0, l.d0, l.t0, l.l1, l.d1, l.t1, l.proof_len(), explicit, opened,
                explicit + opened, oracle, l.squares.len(), general, blocks, acc
            );
        }
    }
}

fn main() {
    let (t, m) = credential();
    show("credential", 80_724, &t, &m);
    for k in [16u32, 19, 20, 23, 24] {
        show(&format!("2^{k}"), 1usize << k, &[], &[]);
    }
}
