#!/usr/bin/env python3
"""T12 utilization table. Input: a directory with run.log (UTIL <run> <mono_ns> <cpu_ns> <label> lines of one process) and
samples.txt (perf script --ns -F comm,pid,tid,cpu,time,ip,sym,dso; fixed-period cycles, CLOCK_MONOTONIC).
A UTIL mark closes the section named by its label.  Per label, over the measured runs (run >= 1):
  wall  : median over runs of the summed duration of the label's sections (ms)            [measured, marks]
  busy  : prover samples in those sections / (sampling rate x their wall time): threads on a CPU [measured, samples]
  work  : the same for samples outside scheduler / spin / idle-loop code: threads doing the work  [measured, samples]
  idle-eq: (16 - work) x wall / 16 : wall ms the section would lose if its idle threads did useful work [derived]
"""
import sys, re, bisect, statistics as st, collections
d = sys.argv[1]
dm = sys.argv[2] if len(sys.argv) > 2 else d   # directory whose marks give wall and cpu/w (an unprofiled run); samples come from d
NCPU = 16
def load(path):
    marks = collections.defaultdict(list)
    for line in open(f"{path}/run.log", errors="replace"):
        if line.startswith("UTIL "):
            _, r, w, c, lab = line.rstrip("\n").split(" ", 4)
            marks[int(r)].append((int(w), int(c), lab))
    runs = sorted(r for r in marks if r >= 1)
    secs = []  # (t0, t1, cpu, run, label): sections of the measured runs
    order = {}
    for r in runs:
        m = sorted(marks[r])
        for i in range(1, len(m)):
            lab = m[i][2]
            if lab == "BEGIN": continue
            order.setdefault(lab, len(order))
            secs.append((m[i - 1][0], m[i][0], m[i][1] - m[i - 1][1], r, lab))
    secs.sort()
    return runs, secs, order
runs, secs, order = load(d)            # the profiled run: sample attribution
starts = [s[0] for s in secs]
mruns, msecs, order = load(dm)         # the run that supplies wall and cpu/w
SCHED = re.compile(r"^(rayon_core::|<rayon_core::|crossbeam_|<crossbeam_|flock_core::hot_pool::spinner|flock_core::flat_par::team_poll|flock_core::flat_par::enter|std::thread::yield_now|std::sys::.*futex|__sched_yield|sched_yield|syscall$|__lll_|pthread_cond|pthread_mutex|do_sched_yield|__x64_sys_sched_yield|schedule|__schedule|pick_next|put_prev|update_curr|update_rq|entry_SYSCALL|syscall_|do_syscall|futex|__futex|try_to_wake|ttwu|wake_up|native_queued_spin|_raw_spin|psi_|__switch_to|finish_task_switch|dequeue_|enqueue_|select_task|native_sched_clock|sched_clock|raw_spin|yield_|do_idle|cpuidle|intel_idle|mwait|rcu_|__rseq|exit_to_user|restore_fpregs|switch_fpu|__cgroup_account|cpuacct|update_load|update_cfs|update_min|check_preempt|resched|set_next|newidle|load_balance|__get_user_8|__put_user_8|get_futex|hash_futex|plist_|mark_wake|wake_q|__x64_sys_futex|do_futex|cpu_startup_entry|x86_pmu|perf_|native_write_msr|intel_pmu|amd_pmu|ctx_sched|__perf|event_sched|visit_groups|merge_sched|group_sched|x86_perf)")
WAITFN = re.compile(r"^(flock_core::flat_par::map_reduce_idle|flock_core::flat_par::map_reduce|flock_core::flat_par::team_map_reduce(_aff)?)$")
FAULT = re.compile(r"^(clear_page|handle_mm_fault|__handle_mm_fault|do_user_addr_fault|exc_page_fault|asm_exc_page_fault|__alloc_pages|alloc_pages|get_page_from_freelist|do_anonymous_page|__mem_cgroup|charge_memcg|try_charge|lru_|folio_|__mod_|rmqueue|prep_new_page|vma_|__pte_alloc|pte_alloc|native_flush_tlb|flush_tlb|zap_|unmap_|free_|release_pages|__free|tlb_|page_remove|do_wp_page|filemap|error_entry|sync_regs|irqentry|up_read|down_read|mas_|__count_memcg|page_add|mm_|lock_vma|find_vma|do_madvise|madvise|__x64_sys_madvise|__x64_sys_munmap|__x64_sys_mmap|do_mmap|mmap_region|__vm_munmap|do_vmi)")
line_re = re.compile(r"^\s*(.+?)\s+(\d+)/(\d+)\s+(\d+)\.(\d+):\s+([0-9a-f]+)\s+(.*?)\s+\((.*)\)\s*$")
cnt = collections.defaultdict(lambda: collections.Counter())      # label -> class counter
syms = collections.defaultdict(lambda: collections.Counter())     # label -> symbol counter (prover, work class)
tot = collections.Counter()
prover = None
bad = 0
for line in open(f"{d}/samples.txt", errors="replace"):
    m = line_re.match(line)
    if not m: bad += 1; continue
    comm, pid, tid, s, ns, ip, sym, dso = m.groups()
    t = int(s) * 1_000_000_000 + int(ns.ljust(9, "0")[:9])
    i = bisect.bisect_right(starts, t) - 1
    if i < 0 or t >= secs[i][1]: continue
    lab = secs[i][4]
    isp = comm.startswith("qe2e_p4")
    if not isp:
        k = "idle-task" if comm.startswith("swapper") else "other-proc"
    else:
        sy = sym if sym and sym != "[unknown]" else f"[{dso.split('/')[-1]}]"
        if SCHED.match(sy) or WAITFN.match(sy): k = "sched"
        elif FAULT.match(sy): k = "fault"
        else: k = "work"
        syms[lab][(k, sy)] += 1
    cnt[lab][k] += 1; tot[k] += 1
print(f"# samples from {d} ({len(runs)} measured runs); wall and cpu/w from {dm} ({len(mruns)} measured runs); samples outside any section or unparsed lines: {bad}; totals {dict(tot)}", file=sys.stderr)
# calibrate: prover samples per CPU-second over all sections
cpu_all = sum(s[2] for s in secs) / 1e9
psamp = tot["work"] + tot["sched"] + tot["fault"]
rate = psamp / cpu_all if cpu_all else 0.0
print(f"# prover samples {psamp} over {cpu_all:.3f} CPU-s of marked sections: {rate:.0f} samples per CPU-second", file=sys.stderr)
rows = []
for lab, o in sorted(order.items(), key=lambda kv: kv[1]):
    per_run_w = collections.defaultdict(float); per_run_c = collections.defaultdict(float); n = collections.Counter()
    for (t0, t1, c, r, l) in msecs:
        if l == lab: per_run_w[r] += (t1 - t0) / 1e6; per_run_c[r] += c / 1e6; n[r] += 1
    if not per_run_w: continue
    wall = st.median(per_run_w[r] for r in mruns if r in per_run_w)
    wsum = sum(per_run_w.values()); csum = sum(per_run_c.values())
    cw = csum / wsum if wsum else 0.0
    c = cnt[lab]; ps = c["work"] + c["sched"] + c["fault"]
    wshare = c["work"] / ps if ps else float("nan")
    # threads from the samples: samples of the label's sections in the profiled run / (sampling rate x their wall time).
    # (The process CPU clock is exact only over long spans: the kernel accounts a running thread's time at ticks and
    # switches, so cpu/w of a section shorter than a few ms is smeared into its neighbours.)
    pw = sum((t1 - t0) for (t0, t1, _c, _r, l) in secs if l == lab) / 1e9
    busy = ps / (rate * pw) if pw and rate else float("nan")
    work = c["work"] / (rate * pw) if pw and rate else float("nan")
    cw = busy
    top = [f"{sy[:58]} {100 * v / ps:.0f}%" for (k, sy), v in syms[lab].most_common(3)] if ps else []
    rows.append((lab, wall, cw, work, wshare, c, ps, max(n.values()), top))
print(f"{'section (closing mark)':72s} {'n':>3s} {'wall ms':>8s} {'busy':>6s} {'work':>6s} {'idle-eq ms':>10s} {'samples':>7s}  top symbols (share of the prover samples)")
tw = ti = 0.0
for lab, wall, cw, work, wshare, c, ps, n, top in rows:
    eff = work if work == work else cw
    idle = (NCPU - min(eff, NCPU)) * wall / NCPU
    tw += wall; ti += idle
    print(f"{lab[:72]:72s} {n:3d} {wall:8.3f} {cw:6.2f} {work:6.2f} {idle:10.3f} {ps:7d}  {' | '.join(top)}")
print(f"{'TOTAL (sum of medians)':72s} {'':3s} {tw:8.3f} {'':6s} {'':6s} {ti:10.3f}")
