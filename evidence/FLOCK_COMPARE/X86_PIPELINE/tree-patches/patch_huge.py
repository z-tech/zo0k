import sys
p = sys.argv[1]
s = open(p).read()
assert "zook_advise_huge" not in s
old1 = """                return unsafe { align_up(System.alloc(system_layout), &layout) };
            }
        }
        unsafe { System.alloc(layout) }
    }
"""
new1 = """                return unsafe { let b = System.alloc(system_layout); zook_advise_huge(b, system_layout.size()); align_up(b, &layout) };
            }
        }
        unsafe { let b = System.alloc(layout); zook_advise_huge(b, layout.size()); b }
    }
"""
assert s.count(old1) == 1
s = s.replace(old1, new1)
old2 = """                return unsafe { align_up(System.alloc_zeroed(system_layout), &layout) };
            }
        }
        unsafe { System.alloc_zeroed(layout) }
    }
"""
new2 = """                return unsafe { let b = System.alloc_zeroed(system_layout); zook_advise_huge(b, system_layout.size()); align_up(b, &layout) };
            }
        }
        unsafe { let b = System.alloc_zeroed(layout); zook_advise_huge(b, layout.size()); b }
    }
"""
assert s.count(old2) == 1
s = s.replace(old2, new2)
old3 = "pub struct RecycleAlloc;\n"
new3 = """/// Zook x86 port: every fresh block of at least 2 MiB is advised for transparent huge pages before its first touch (Flock's
/// own scratch pool does the same for its buffers; the Zook buffers come from this allocator instead). `zook_set_hugepages(false)`
/// before the first large allocation switches it off (same-binary comparison).
static ZOOK_HUGE: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(true);
pub fn zook_set_hugepages(on: bool) { ZOOK_HUGE.store(on, std::sync::atomic::Ordering::Relaxed); }
#[inline]
unsafe fn zook_advise_huge(p: *mut u8, size: usize) {
    #[cfg(target_os = "linux")]
    unsafe {
        unsafe extern "C" { fn madvise(addr: *mut core::ffi::c_void, len: usize, advice: i32) -> i32; }
        if p.is_null() || size < (2 << 20) || !ZOOK_HUGE.load(std::sync::atomic::Ordering::Relaxed) { return; }
        let start = (p as usize + 4095) & !4095;
        let end = (p as usize + size) & !4095;
        if end > start { let _ = madvise(start as *mut core::ffi::c_void, end - start, 14); }
    }
    #[cfg(not(target_os = "linux"))]
    { let _ = (p, size); }
}

pub struct RecycleAlloc;
"""
assert s.count(old3) == 1
s = s.replace(old3, new3)
open(p, "w").write(s)
print("patched")
