    #[inline(always)]
    pub unsafe fn copy_out(src: *const u64, dst: *mut u64, n: usize) {
        unsafe {
            if (dst as usize) % 64 == 0 {
                let mut i = 0;
                while i < n { _mm512_stream_si512(dst.add(i).cast(), _mm512_loadu_si512(src.add(i).cast())); i += 8; }
            } else if (dst as usize) % 16 == 0 {
                // F128 buffers need not have 64-byte alignment. XMM streaming stores retain the
                // non-temporal path for 16-byte-aligned allocations without over-aligned Vec ownership.
                let mut i = 0;
                while i < n { _mm_stream_si128(dst.add(i).cast(), _mm_loadu_si128(src.add(i).cast())); i += 2; }
            } else { std::ptr::copy_nonoverlapping(src, dst, n); }
        }
    }
