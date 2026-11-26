//! qopen_probe: where the time of a level-1 salted commitment goes (2^18 leaves of 16 lanes + 16-byte salt = 272 B), single thread.
use bizook_pk::qopen_code::*;
use flock_core::hash::HashKind;
use flock_core::merkle;
use std::time::Instant;
fn med(mut v: Vec<f64>) -> f64 { v.sort_by(f64::total_cmp); v[v.len() / 2] }
fn main() {
    let n = 1usize << 18;
    let lanes = 16;
    let mut r = QRand::from_seed([1; 32]);
    let rows = r.vec(n * lanes);
    let mut salts = vec![0u8; n * 16];
    r.fill(&mut salts);
    for &(leaf, name) in &[(272usize, "272 B (row + salt, exact)"), (320, "320 B (row + salt + zero pad; not batchable in the vendored dispatch)"), (384, "384 B (padded, batchable)"), (256, "256 B (row only, batchable)")] {
        let (mut ta, mut tm, mut tt) = (vec![], vec![], vec![]);
        for _ in 0..5 {
            let t = Instant::now();
            let mut data = vec![0u8; n * leaf];
            for i in 0..n {
                data[i * leaf..i * leaf + 256].copy_from_slice(cells_as_bytes(&rows[i * lanes..(i + 1) * lanes]));
                if leaf >= 272 { data[i * leaf + 256..i * leaf + 272].copy_from_slice(&salts[i * 16..(i + 1) * 16]); }
            }
            ta.push(t.elapsed().as_secs_f64());
            let t = Instant::now();
            let tree = merkle::merkle_tree(&data, n, HashKind::Blake3);
            tm.push(t.elapsed().as_secs_f64());
            std::hint::black_box(&tree);
            // parents only (leaf hashes taken from the tree)
            let t = Instant::now();
            let mut level: Vec<[u8; 32]> = tree[..n].to_vec();
            while level.len() > 1 { level = level.chunks(2).map(|p| merkle::hash_pair(&p[0], &p[1], HashKind::Blake3)).collect(); }
            tt.push(t.elapsed().as_secs_f64());
            std::hint::black_box(&level);
        }
        println!("leaf {name}: assembly {:.4} s | merkle_tree (leaves + parents) {:.4} s | parents alone (scalar loop) {:.4} s", med(ta), med(tm), med(tt));
    }
}
