// Included after the existing end-to-end implementation in the isolated example.
// Keep protocol/circuit/proof code unchanged. Match the stock worker's lifecycle:
// one fixed-input warmup, ready file, private seed on stdin, atomic proof publish.

fn matched_statement(cx: &Ctx, circ: &Circuit) -> Stmt {
    Stmt {
        circuit_id: circuit_digest(circ),
        log_triples: LG as u32,
        n_compressions: 4u64 << LG,
        pin: q4::C0 as u32,
        profile_id: profile_digest(&cx.p, &cx.dom, &cx.params),
    }
}

fn matched_check_proved(pv: &Proved) -> Result<(), Box<dyn std::error::Error>> {
    if !pv.selfchecks.iter().all(|x| *x) || pv.mism != 0 {
        return Err(format!("front-end selfcheck failed: {:?}, mism={}", pv.selfchecks, pv.mism).into());
    }
    if pv.bytes.len() >= 500_000 {
        return Err(format!("proof too large: {} bytes", pv.bytes.len()).into());
    }
    Ok(())
}

fn matched_worker(log2: u32, ready: &str, proof: &str) -> Result<(), Box<dyn std::error::Error>> {
    use std::io::BufRead;
    assert_eq!(log2, 18, "the current Zook protocol has a fixed 2^18 workload");
    assert_eq!(4usize << LG, 1usize << log2);
    let mut e = setup();
    let tr = |v: &[F]| q4::transpose_triple(v);
    let circ = Circuit { tr: &tr, pin: q4::C0 };
    {
        let blocks = matched_inputs::generate_compressions(log2, 0x00C0_FFEE_BEEF_D15C);
        let warmup = prove(&e.cx, &e.st, &circ, &e.pools, &mut e.ws,
                           &blocks, os_seed(), Bad2::None, false);
        matched_check_proved(&warmup)?;
        std::hint::black_box(warmup);
    }
    println!("matched worker: warmup passed; global_threads={} front_threads={} helper_chunks_warmup={}",
        rayon::current_num_threads(), e.pools[0].current_num_threads(),
        flock_core::epool::helper_chunks_claimed());
    std::fs::write(ready, b"ready\n")?;
    let mut request = String::new();
    if std::io::stdin().lock().read_line(&mut request)? == 0 {
        return Err("missing seed on stdin".into());
    }
    let seed: u64 = request.trim().parse()?;
    // Both exact challenge input generation and fresh OS randomness are after
    // stdin, inside the driver's seed-send -> proof-publication interval.
    let blocks = matched_inputs::generate_compressions(log2, seed);
    let pv = prove(&e.cx, &e.st, &circ, &e.pools, &mut e.ws,
                   &blocks, os_seed(), Bad2::None, false);
    matched_check_proved(&pv)?;
    let temporary = format!("{proof}.tmp");
    std::fs::write(&temporary, &pv.bytes)?;
    std::fs::rename(temporary, proof)?;
    // The driver may kill us as soon as the rename is visible, like the judge.
    println!("matched worker: published bytes={} selfchecks={:?} mism={} helper_chunks_total={}",
        pv.bytes.len(), pv.selfchecks, pv.mism, flock_core::epool::helper_chunks_claimed());
    Ok(())
}

fn matched_verify(log2: u32, _seed: u64, proof: &str) -> Result<(), Box<dyn std::error::Error>> {
    assert_eq!(log2, 18, "the current Zook protocol has a fixed 2^18 workload");
    // This mode is launched only after the worker has exited. Do not call
    // setup(): verification needs neither its Work buffers nor private pools.
    let cx = Ctx::new();
    let tr = |v: &[F]| q4::transpose_triple(v);
    let circ = Circuit { tr: &tr, pin: q4::C0 };
    let st = matched_statement(&cx, &circ);
    let bytes = std::fs::read(proof)?;
    if bytes.len() >= 500_000 {
        return Err(format!("proof too large: {} bytes", bytes.len()).into());
    }
    let v = verify(&cx, &st, &circ, &bytes, Engine::Factored);
    v.res.map_err(|error| format!("proof verification failed: {error}"))?;
    println!("RESULT verify: PASS bytes={} compressions={} circuit_id={} profile_id={}",
        bytes.len(), st.n_compressions, hex(&st.circuit_id), hex(&st.profile_id));
    // Current Zook does not bind the generated private inputs to its statement.
    // Accepting SEED gives this mode the same driver API; do not imply that it
    // validates seed ownership, or that this proof passes the Flock judge.
    println!("statement_scope=current Zook circuit/profile; no challenge seed-binding check");
    Ok(())
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<String> = std::env::args().collect();
    if args.len() != 5 {
        return Err("usage: qe2e_matched worker LOG2 READY PROOF | verify LOG2 SEED PROOF".into());
    }
    let log2: u32 = args[2].parse()?;
    assert!(std::env::var_os("Q_SKIP_L0_COMMIT").is_some() && flock_core::ranked_m(M),
        "set FLOCK_WIDE_M=30 Q_SKIP_L0_COMMIT=1");
    // Stock init_perf_thread_pool gates this pause on its exact binary name
    // and three-argument ABI. Our explicit worker mode has a different ABI;
    // mirror the same untimed pause before creating threads or buffers.
    if args[1] == "worker" && std::env::var_os("FLOCK_NO_READY_PAUSE").as_deref()
        != Some(std::ffi::OsStr::new("1"))
    {
        std::thread::sleep(std::time::Duration::from_millis(2100));
    }
    let _ = flock_prover::init_perf_thread_pool();
    match args[1].as_str() {
        "worker" => matched_worker(log2, &args[3], &args[4]),
        "verify" => matched_verify(log2, args[3].parse()?, &args[4]),
        _ => Err("mode must be worker or verify".into()),
    }
}
