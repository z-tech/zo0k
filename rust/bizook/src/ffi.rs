//! C interface (include/bizook3.h). Inputs stay owned by the caller. Panics
//! never cross the boundary; errors are reported through `bz3_last_error`.
use crate::field::{from_bytes_vec, F128};
use crate::protocol::{commit, security_bits, verify, Committed, Triple};
use std::cell::RefCell;
use std::ffi::CString;
use std::os::raw::c_char;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::slice::from_raw_parts;

pub struct Bz3Handle(Committed);
#[repr(C)]
pub struct Bz3Buffer {
    pub data: *mut u8,
    pub len: usize,
}
thread_local! {
    static LAST: RefCell<CString> = RefCell::new(CString::default());
}
fn fail(message: &str) -> i32 {
    LAST.with(|l| *l.borrow_mut() = CString::new(message.replace('\0', " ")).unwrap_or_default());
    -1
}
fn guard(f: impl FnOnce() -> Result<i32, String>) -> i32 {
    match catch_unwind(AssertUnwindSafe(f)) {
        Ok(Ok(code)) => code,
        Ok(Err(e)) => fail(&e),
        Err(_) => fail("internal panic"),
    }
}
unsafe fn slice<'a, T>(p: *const T, n: usize) -> Result<&'a [T], String> {
    if n == 0 {
        Ok(&[])
    } else if p.is_null() {
        Err("null pointer".into())
    } else {
        Ok(from_raw_parts(p, n))
    }
}
unsafe fn elements(p: *const u8, n: usize) -> Result<Vec<F128>, String> {
    let bytes = slice(p, n.checked_mul(16).ok_or("length overflow")?)?;
    from_bytes_vec(bytes).ok_or_else(|| "element encoding".into())
}

/// # Safety
/// Pointers must be valid for the stated lengths; `out` and `root` must be writable.
#[no_mangle]
pub unsafe extern "C" fn bz3_commit(
    witness: *const u8,
    n: usize,
    triples: *const Triple,
    ntriples: usize,
    members: *const u32,
    nmembers: usize,
    out: *mut *mut Bz3Handle,
    root: *mut u8,
) -> i32 {
    guard(|| {
        if out.is_null() || root.is_null() {
            return Err("null output pointer".into());
        }
        *out = std::ptr::null_mut();
        let w = elements(witness, n)?;
        let committed = commit(&w, slice(triples, ntriples)?, slice(members, nmembers)?)?;
        std::ptr::copy_nonoverlapping(committed.root().as_ptr(), root, 32);
        *out = Box::into_raw(Box::new(Bz3Handle(committed)));
        Ok(0)
    })
}
/// # Safety
/// `h` must come from `bz3_commit`; `form` holds n elements, `target` one.
#[no_mangle]
pub unsafe extern "C" fn bz3_prove(
    h: *mut Bz3Handle,
    form: *const u8,
    target: *const u8,
    context: *const u8,
    context_len: usize,
    out: *mut Bz3Buffer,
) -> i32 {
    guard(|| {
        if h.is_null() || out.is_null() {
            return Err("null pointer".into());
        }
        *out = Bz3Buffer {
            data: std::ptr::null_mut(),
            len: 0,
        };
        let handle = &mut (*h).0;
        let form = elements(form, handle.layout.n)?;
        let target = elements(target, 1)?[0];
        let proof = handle.prove(&form, target, slice(context, context_len)?)?;
        let mut boxed = proof.into_boxed_slice();
        *out = Bz3Buffer {
            data: boxed.as_mut_ptr(),
            len: boxed.len(),
        };
        std::mem::forget(boxed);
        Ok(0)
    })
}
/// Returns 1 if the proof is accepted, 0 if rejected, -1 on an unusable call.
/// # Safety
/// Pointers must be valid for the stated lengths.
#[no_mangle]
pub unsafe extern "C" fn bz3_verify(
    n: usize,
    triples: *const Triple,
    ntriples: usize,
    members: *const u32,
    nmembers: usize,
    root: *const u8,
    form: *const u8,
    target: *const u8,
    context: *const u8,
    context_len: usize,
    proof: *const u8,
    proof_len: usize,
) -> i32 {
    guard(|| {
        if proof_len > 1 << 30 {
            return Err("proof bound".into());
        }
        let root: [u8; 32] = slice(root, 32)?.try_into().unwrap();
        let form = elements(form, n)?;
        let target = elements(target, 1)?[0];
        let ok = verify(
            n,
            slice(triples, ntriples)?,
            slice(members, nmembers)?,
            &root,
            &form,
            target,
            slice(context, context_len)?,
            slice(proof, proof_len)?,
        );
        Ok(i32::from(ok))
    })
}
/// # Safety
/// `h` must be null or an unfreed handle from `bz3_commit`.
#[no_mangle]
pub unsafe extern "C" fn bz3_handle_free(h: *mut Bz3Handle) {
    if !h.is_null() {
        drop(Box::from_raw(h));
    }
}
/// # Safety
/// `buffer` must be null or a buffer filled by `bz3_prove` and not yet freed.
#[no_mangle]
pub unsafe extern "C" fn bz3_buffer_free(buffer: *mut Bz3Buffer) {
    if !buffer.is_null() && !(*buffer).data.is_null() {
        drop(Box::from_raw(std::ptr::slice_from_raw_parts_mut(
            (*buffer).data,
            (*buffer).len,
        )));
        *buffer = Bz3Buffer {
            data: std::ptr::null_mut(),
            len: 0,
        };
    }
}
/// NUL-terminated text of the last error on this thread; valid until the next failing call.
#[no_mangle]
pub extern "C" fn bz3_last_error() -> *const c_char {
    LAST.with(|l| l.borrow().as_ptr())
}
#[no_mangle]
pub extern "C" fn bz3_security_bits() -> u32 {
    security_bits()
}
