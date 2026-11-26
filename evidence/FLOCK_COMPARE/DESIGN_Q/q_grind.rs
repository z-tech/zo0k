//! Proof-of-work cost with Flock's own routine (`FsChallenger::grind_pow`, BLAKE3 transcript).
//! Usage: q_grind <trials> <bits> [<bits> ...]
//! For each bit count: `trials` fresh transcripts, one grind each. Reports mean / median / max seconds,
//! the mean nonce (expected 2^bits - 1 for a geometric search) and the implied scan rate.
use flock_core::hash::HashKind;
use flock_prover::challenger::{Challenger, FsChallenger};
use std::time::Instant;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let trials: usize = args.get(1).and_then(|s| s.parse().ok()).unwrap_or(100);
    let bits_list: Vec<u32> = if args.len() > 2 { args[2..].iter().filter_map(|s| s.parse().ok()).collect() } else { vec![16, 19] };
    for bits in bits_list {
        let mut ts = Vec::with_capacity(trials);
        let mut nonce_sum: u128 = 0;
        for i in 0..trials {
            let mut ch = FsChallenger::with_hash(b"q-grind-v0", HashKind::Blake3);
            ch.observe_bytes(&(i as u64).to_le_bytes());
            ch.observe_bytes(&(bits as u64).to_le_bytes());
            let t = Instant::now();
            let nonce = ch.grind_pow(bits);
            ts.push(t.elapsed().as_secs_f64());
            nonce_sum += nonce as u128;
            // verifier mirror must accept
            let mut cv = FsChallenger::with_hash(b"q-grind-v0", HashKind::Blake3);
            cv.observe_bytes(&(i as u64).to_le_bytes());
            cv.observe_bytes(&(bits as u64).to_le_bytes());
            assert!(cv.verify_pow(nonce, bits));
        }
        let total: f64 = ts.iter().sum();
        let mean = total / trials as f64;
        let mut s = ts.clone();
        s.sort_by(|a, b| a.partial_cmp(b).unwrap());
        let mean_nonce = nonce_sum as f64 / trials as f64;
        println!(
            "bits={bits} trials={trials} mean_s={mean:.5} median_s={:.5} p90_s={:.5} max_s={:.5} mean_nonce={:.0} (2^bits={}) scan_rate={:.2} M hashes/s",
            s[trials / 2],
            s[trials * 9 / 10],
            s[trials - 1],
            mean_nonce,
            1u64 << bits,
            (nonce_sum as f64 + trials as f64) / total / 1e6
        );
    }
}
