"""Generate an isolated Zook worker; this script does not compile or run it.

Usage: python3 build_zook.py OUTPUT_DIR DESIGN_Q_FLOCK_TREE [--gpu-zfold] [--hot-lifecycle]
The tree must have the existing Design Q support patch applied. Its Cargo
manifest, protected worker, verifier and benchmark harness are not edited.
"""
from pathlib import Path
import argparse
import hashlib
import json

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("output_dir", type=Path)
parser.add_argument("design_q_tree", type=Path)
parser.add_argument("--gpu-zfold", action="store_true",
                    help="use the shared GPU/CPU z-fold selector; needs gpu-zfold-api.patch")
parser.add_argument("--hot-lifecycle", action="store_true",
                    help="use stock keepalive around readiness and global-pool work")
args = parser.parse_args()

here = Path(__file__).resolve().parent
original = here.parent / "DESIGN_Q" / "e2e"
out = args.output_dir.resolve()
tree = args.design_q_tree.resolve()
out.mkdir(parents=True, exist_ok=True)

fe = (original / "qe2e_fe.rs").read_text()
needle = "ThreadPoolBuilder::new().num_threads(1)"
assert fe.count(needle) == 1
fe = fe.replace(needle, '''ThreadPoolBuilder::new().num_threads(
        std::env::var("Q_FRONT_THREADS").ok()
            .map(|s| s.parse::<usize>().expect("Q_FRONT_THREADS must be an integer"))
            .unwrap_or_else(rayon::current_num_threads)
    )''')
(out / "qe2e_fe.rs").write_text(fe)

common = tree / "benchmark-tools" / "common" / "src" / "lib.rs"
common_bytes = common.read_bytes()
(out / "challenge_inputs.rs").write_bytes(common_bytes)
main = (original / "qe2e_main.rs").read_text()
assert main.count("fn main() {") == 1
main = main.replace("fn main() {", "fn original_e2e_main() {")
main = main.replace(str(original / "qe2e_fe.rs"), str(out / "qe2e_fe.rs"))
if args.gpu_zfold:
    needle = "let zvec = flock_core::lincheck::partial_fold_packed_z_neon_oblock_padded(&stripe, M, 14, q4::USEFUL, &eq);"
    assert main.count(needle) == 1
    main = main.replace(needle, '''let zvec = flock_core::lincheck::partial_fold_packed_z_best_gpu_split(&stripe, M, 14, q4::USEFUL, &eq);
                if std::env::var_os("Q_ZFOLD_CHECK").is_some() {
                    let oracle = flock_core::lincheck::partial_fold_packed_z_neon_oblock_padded(&stripe, M, 14, q4::USEFUL, &eq);
                    assert_eq!(zvec, oracle, "GPU z-fold must match CPU for every cell");
                    eprintln!("ZFOLD_CHECK_PASS sub={i} cells={}", zvec.len());
                }''')
if args.hot_lifecycle:
    def replace_once(text, before, after):
        assert text.count(before) == 1, before
        return text.replace(before, after)

    main = replace_once(main, "    let mut wit = gen_wit(bl);", '''    let mut wit = gen_wit(bl);
    if matched_hot_active() {
        flock_core::cpu_keepalive::pool_spin_witness_done();
    }''')
    main = replace_once(main, "    // 5. front end on the transcript", '''    // The front end uses private pools. Release global-pool keepalive here
    // so its idle workers do not compete with the active private pool.
    if matched_hot_active() {
        flock_core::cpu_keepalive::pool_spin_release();
    }
    // 5. front end on the transcript''')
    main = replace_once(main, "    // 6. opening\n", '''    // 6. opening
    if matched_hot_active() {
        flock_core::epool::set_linger_phase(true);
    }
''')
    main = replace_once(main, "    tm.open = t.elapsed().as_secs_f64();", '''    tm.open = t.elapsed().as_secs_f64();
    if matched_hot_active() {
        flock_core::epool::set_linger_phase(false);
    }''')

# Snapshot the worker include so generating a variant cannot mutate an example
# another process is already compiling. The protocol source remains unchanged.
worker_modes = (here / "zook_worker_modes.rs").read_text()
if args.hot_lifecycle:
    worker_modes = '''const MATCHED_HOT_LIFECYCLE: bool = true;
static MATCHED_HOT_TIMED: std::sync::atomic::AtomicBool =
    std::sync::atomic::AtomicBool::new(false);
fn matched_hot_active() -> bool {
    MATCHED_HOT_LIFECYCLE && MATCHED_HOT_TIMED.load(std::sync::atomic::Ordering::Relaxed)
}
struct MatchedHotCleanup;
impl Drop for MatchedHotCleanup {
    fn drop(&mut self) {
        MATCHED_HOT_TIMED.store(false, std::sync::atomic::Ordering::Relaxed);
        flock_core::cpu_keepalive::keepalive_stop();
        flock_core::cpu_keepalive::pool_spin_release();
        flock_core::epool::set_linger_phase(false);
        flock_core::gpu_commit::gpu_keepwarm_prove_started();
    }
}

''' + worker_modes
    worker_modes = replace_once(worker_modes,
        '    std::fs::write(ready, b"ready\\n")?;', '''    let _hot_cleanup = MatchedHotCleanup;
    if MATCHED_HOT_LIFECYCLE {
        flock_core::gpu_commit::gpu_keepwarm_resume();
        flock_core::cpu_keepalive::keepalive_start();
    }
    std::fs::write(ready, b"ready\\n")?;''')
    worker_modes = replace_once(worker_modes,
        "    let seed: u64 = request.trim().parse()?;", '''    // Stock stops detached CPU keepalive on seed receipt. The global pool's
    // hot workers continue through its witness/commit work, then are released
    // before Zook enters its separate front-end pools.
    if MATCHED_HOT_LIFECYCLE {
        flock_core::cpu_keepalive::keepalive_stop();
        flock_core::gpu_commit::gpu_keepwarm_prove_started();
        MATCHED_HOT_TIMED.store(true, std::sync::atomic::Ordering::Relaxed);
    }
    let seed: u64 = request.trim().parse()?;''')
(out / "zook_worker_modes.rs").write_text(worker_modes)
main += '\n#[path = ' + json.dumps(str(out / "challenge_inputs.rs")) + ']\nmod matched_inputs;\n'
main += 'include!(' + json.dumps(str(out / "zook_worker_modes.rs")) + ');\n'
example_name = "qe2e_matched" + ("_gpu" if args.gpu_zfold else "") + ("_hot" if args.hot_lifecycle else "")
target = tree / "crates" / "flock-prover" / "examples" / (example_name + ".rs")
target.write_text(main)
manifest = {
    "generated_example": str(target),
    "gpu_zfold": args.gpu_zfold,
    "hot_lifecycle": args.hot_lifecycle,
    "input_generator_source": str(common),
    "input_generator_sha256": hashlib.sha256(common_bytes).hexdigest(),
    "original_main_sha256": hashlib.sha256((original / "qe2e_main.rs").read_bytes()).hexdigest(),
    "original_front_sha256": hashlib.sha256((original / "qe2e_fe.rs").read_bytes()).hexdigest(),
    "worker_modes_sha256": hashlib.sha256((here / "zook_worker_modes.rs").read_bytes()).hexdigest(),
    "generated_worker_modes_sha256": hashlib.sha256(worker_modes.encode()).hexdigest(),
}
(out / "source_manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
print(json.dumps(manifest, indent=2))
