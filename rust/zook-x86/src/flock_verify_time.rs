// Times Flock's verifier (Blake3Setup::verify, the call the pinned challenge verifier makes after its commitment reconstruction)
// on a proof file written by the leaderboard worker. Parse + verify, median of 15.
use flock_prover::challenger::FsChallenger;
use flock_prover::merkle::HashKind;
use flock_prover::proof_io::R1csProofBundleLigerito;
use flock_prover::r1cs_hashes::blake3::Blake3Setup;
fn main() {
    let path = std::env::args().nth(1).expect("proof path");
    let bytes = std::fs::read(&path).expect("read proof");
    let _ = flock_prover::init_perf_thread_pool();
    let mut setup = Blake3Setup::new(1usize << 18);
    setup.pcs_params.merkle_hash = HashKind::Blake3;
    let (mut tp, mut tv) = (vec![], vec![]);
    for _ in 0..15 {
        let t = std::time::Instant::now();
        let bundle = R1csProofBundleLigerito::from_bytes(&bytes).expect("parse");
        let p = t.elapsed().as_secs_f64();
        let mut ch = FsChallenger::with_hash(b"flock-bench-v0", HashKind::Blake3);
        let r = setup.verify(&bundle.commitment, &bundle.proof, &mut ch);
        let v = t.elapsed().as_secs_f64() - p;
        assert!(r.is_ok(), "Flock verifier rejected the proof");
        tp.push(p); tv.push(v);
    }
    tp.sort_by(f64::total_cmp); tv.sort_by(f64::total_cmp);
    println!("flock proof {} bytes; threads {}; verifier median: parse {:.4} s + verify {:.4} s = {:.4} s (min verify {:.4}, max {:.4})",
        bytes.len(), rayon::current_num_threads(), tp[7], tv[7], tp[7] + tv[7], tv[0], tv[14]);
}
