// SCRATCH, STEP 1 (d): dump Flock's per-block matrices A0, B0 (rows -> column lists) for comparison with the symbolic circuit.
use std::io::Write;
fn main() {
    let (a, b) = flock_prover::r1cs_hashes::blake3::build_matrices();
    let path = std::env::args().nth(1).unwrap();
    let mut f = std::io::BufWriter::new(std::fs::File::create(path).unwrap());
    let mut put = |v: u32| f.write_all(&v.to_le_bytes()).unwrap();
    for m in [&a, &b] {
        put(m.num_rows as u32); put(m.num_cols as u32);
        let mut nnz = 0usize;
        for r in &m.rows { put(r.len() as u32); for &c in r { put(c as u32); } nnz += r.len(); }
        eprintln!("rows {} cols {} nnz {}", m.num_rows, m.num_cols, nnz);
    }
}
