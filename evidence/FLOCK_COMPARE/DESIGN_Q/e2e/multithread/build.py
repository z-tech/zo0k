"""Generate a configurable-thread example in an existing Design Q scratch tree."""
from pathlib import Path
import sys
here=Path(__file__).resolve().parent
out=Path(sys.argv[1]).resolve();out.mkdir(parents=True,exist_ok=True)
tree=Path(sys.argv[2]).resolve()
s=(here.parent/'qe2e_fe.rs').read_text().replace('ThreadPoolBuilder::new().num_threads(1)','ThreadPoolBuilder::new().num_threads(std::env::var("Q_FRONT_THREADS").ok().map(|s| s.parse::<usize>().expect("Q_FRONT_THREADS integer")).unwrap_or_else(rayon::current_num_threads))')
(out/'qe2e_fe.rs').write_text(s)
s=(here.parent/'qe2e_main.rs').read_text().replace(str(here.parent/'qe2e_fe.rs'),str(out/'qe2e_fe.rs'))
s=s.replace('    let mode = a.get(1)', '    println!("global_threads={} front_threads={}", rayon::current_num_threads(), std::env::var("Q_FRONT_THREADS").unwrap_or_else(|_| rayon::current_num_threads().to_string()));\n    let mode = a.get(1)')
(tree/'crates/flock-prover/examples/qe2e_mt.rs').write_text(s)
