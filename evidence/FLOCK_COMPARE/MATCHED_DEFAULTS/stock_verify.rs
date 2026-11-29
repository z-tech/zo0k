//! Post-worker diagnostic verification using pristine Apple Flock source.
//! This is not the checksum-pinned challenge verifier and produces no score.
//! The commitment check and strict decoder are copied from the stock harness.

use bincode::Options;
use flock_benchmark_common::{DOMAIN, generate_compressions};
use flock_prover::challenger::FsChallenger;
use flock_prover::merkle::HashKind;
use flock_prover::pcs;
use flock_prover::proof_io::R1csProofBundleLigerito;
use flock_prover::r1cs_hashes::blake3::Blake3Setup;

const MAX_PROOF_BYTES: u64 = 500_000;
const BENCHMARK_HASH: HashKind = HashKind::Blake3;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut args = std::env::args().skip(1);
    let log2_size: u32 = args.next().ok_or("missing LOG2")?.parse()?;
    let seed: u64 = args.next().ok_or("missing SEED")?.parse()?;
    let path = args.next().ok_or("missing PROOF_PATH")?;
    if args.next().is_some() || !(8..=20).contains(&log2_size) {
        return Err("usage: flock-stock-postverify LOG2 SEED PROOF_PATH".into());
    }
    let _ = flock_prover::init_perf_thread_pool();
    let bytes = std::fs::read(path)?;
    let size = verify_proof(log2_size, seed, &bytes)?;
    println!("stock_verify=PASS input_commitment=PASS proof_bytes={size} seed={seed}");
    Ok(())
}

fn verify_proof(
    log2_size: u32,
    seed: u64,
    bytes: &[u8],
) -> Result<usize, Box<dyn std::error::Error>> {
    if bytes.is_empty() || bytes.len() as u64 > MAX_PROOF_BYTES {
        return Err(format!("proof size {} is outside the allowed range", bytes.len()).into());
    }

    let bundle = deserialize_bundle(bytes)?;
    let mut setup = Blake3Setup::new(1usize << log2_size);
    setup.pcs_params.merkle_hash = BENCHMARK_HASH;
    let blocks = generate_compressions(log2_size, seed);
    let witness = setup.generate_witness_packed(&blocks);
    let (expected, _) = pcs::commit(&witness, &setup.pcs_params);

    if bundle.commitment.root != expected.root
        || bundle.commitment.params.m != setup.pcs_params.m
        || bundle.commitment.params.log_inv_rate != setup.pcs_params.log_inv_rate
        || bundle.commitment.params.log_batch_size != setup.pcs_params.log_batch_size
        || bundle.commitment.params.profile != setup.pcs_params.profile
        || bundle.commitment.params.merkle_hash != BENCHMARK_HASH
    {
        return Err("proof commitment does not match the trusted BLAKE3 witness".into());
    }

    let mut challenger = FsChallenger::with_hash(DOMAIN, BENCHMARK_HASH);
    setup
        .verify(&bundle.commitment, &bundle.proof, &mut challenger)
        .map_err(|error| format!("trusted verifier rejected proof: {error:?}"))?;
    Ok(bytes.len())
}

fn deserialize_bundle(bytes: &[u8]) -> Result<R1csProofBundleLigerito, Box<dyn std::error::Error>> {
    const HEADER_LEN: usize = 7;
    if bytes.len() < HEADER_LEN
        || bytes[..5] != flock_prover::proof_io::MAGIC
        || bytes[5] != flock_prover::proof_io::VERSION
        || bytes[6] != 2
    {
        return Err("invalid FLOCK R1CS proof header".into());
    }
    Ok(bincode::DefaultOptions::new()
        .with_fixint_encoding()
        .with_limit(MAX_PROOF_BYTES)
        .reject_trailing_bytes()
        .deserialize(&bytes[HEADER_LEN..])?)
}
