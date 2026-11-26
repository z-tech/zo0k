use crate::{
    mldsa_bridge::{Setup, State},
    mldsa_q6::{decode, Q6},
    transcript::Proof,
};
use std::{
    panic::{catch_unwind, AssertUnwindSafe},
    ptr, slice,
};
pub struct Handle {
    setup: Setup,
    state: Option<State>,
}
#[repr(C)]
pub struct Bytes {
    pub data: *mut u8,
    pub len: usize,
}
unsafe fn layout(n: usize, t: *const u32, nt: usize, m: *const u32, nm: usize) -> Option<Setup> {
    if n == 0
        || n > 65536
        || nt > 64
        || nm > 65536
        || (nt > 0 && t.is_null())
        || (nm > 0 && m.is_null())
    {
        return None;
    }
    let ts = if nt == 0 {
        &[]
    } else {
        slice::from_raw_parts(t, 3 * nt)
    };
    let ms = if nm == 0 {
        &[]
    } else {
        slice::from_raw_parts(m, nm)
    };
    Setup::new(
        n,
        ts.chunks_exact(3)
            .map(|a| [a[0] as usize, a[1] as usize, a[2] as usize])
            .collect(),
        ms.iter().map(|x| *x as usize).collect(),
        crate::mldsa_bridge::SECURITY_BITS,
    )
    .ok()
}
unsafe fn fields(p: *const u8, n: usize) -> Option<Vec<Q6>> {
    if p.is_null() {
        return None;
    }
    slice::from_raw_parts(p, 18 * n)
        .chunks_exact(18)
        .map(decode)
        .collect()
}
#[no_mangle]
pub unsafe extern "C" fn zq_commit(
    n: usize,
    t: *const u32,
    nt: usize,
    m: *const u32,
    nm: usize,
    w: *const u8,
    token: *mut u8,
) -> *mut Handle {
    catch_unwind(AssertUnwindSafe(|| {
        if token.is_null() {
            return ptr::null_mut();
        }
        let Some(setup) = layout(n, t, nt, m, nm) else {
            return ptr::null_mut();
        };
        let Some(w) = fields(w, n) else {
            return ptr::null_mut();
        };
        let Ok((state, root)) = setup.commit(&w, &[0; 32]) else {
            return ptr::null_mut();
        };
        ptr::copy_nonoverlapping(root.as_ptr(), token, 32);
        Box::into_raw(Box::new(Handle {
            setup,
            state: Some(state),
        }))
    }))
    .unwrap_or(ptr::null_mut())
}
/// Configured round-by-round target of the native opening, in bits.
#[no_mangle]
pub extern "C" fn zq_security_bits() -> u32 {
    std::env::var("ZQ_SEC")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(crate::mldsa_bridge::SECURITY_BITS)
}
#[no_mangle]
pub unsafe extern "C" fn zq_free(p: *mut Handle) {
    if !p.is_null() {
        drop(Box::from_raw(p));
    }
}
#[no_mangle]
pub unsafe extern "C" fn zq_bytes_free(b: Bytes) {
    if !b.data.is_null() {
        drop(Box::from_raw(slice::from_raw_parts_mut(b.data, b.len)));
    }
}
#[no_mangle]
pub unsafe extern "C" fn zq_prove(
    p: *mut Handle,
    context: *const u8,
    a: *const u8,
    b: *const u8,
    out: *mut Bytes,
) -> bool {
    catch_unwind(AssertUnwindSafe(|| {
        if p.is_null() || context.is_null() || b.is_null() || out.is_null() {
            return false;
        }
        let h = &mut *p;
        let Some(state) = h.state.take() else {
            return false;
        };
        let Some(a) = fields(a, h.setup.n) else {
            return false;
        };
        let Some(b) = decode(slice::from_raw_parts(b, 18)) else {
            return false;
        };
        let ctx = slice::from_raw_parts(context, 32).try_into().unwrap();
        let Ok(proof) = h.setup.prove(state, ctx, &a, b) else {
            return false;
        };
        let mut bytes = b"ZQ03".to_vec();
        bytes.extend((proof.narg_string.len() as u64).to_le_bytes());
        bytes.extend((proof.hints.len() as u64).to_le_bytes());
        bytes.extend(proof.narg_string);
        bytes.extend(proof.hints);
        let mut bytes = bytes.into_boxed_slice();
        *out = Bytes {
            data: bytes.as_mut_ptr(),
            len: bytes.len(),
        };
        std::mem::forget(bytes);
        true
    }))
    .unwrap_or(false)
}
#[no_mangle]
pub unsafe extern "C" fn zq_verify(
    n: usize,
    t: *const u32,
    nt: usize,
    m: *const u32,
    nm: usize,
    token: *const u8,
    context: *const u8,
    a: *const u8,
    b: *const u8,
    wire: *const u8,
    len: usize,
) -> bool {
    catch_unwind(AssertUnwindSafe(|| {
        if token.is_null()
            || context.is_null()
            || b.is_null()
            || wire.is_null()
            || len < 20
            || len > 32 * 1024 * 1024
        {
            return false;
        }
        let Some(s) = layout(n, t, nt, m, nm) else {
            return false;
        };
        let Some(a) = fields(a, n) else {
            return false;
        };
        let Some(b) = decode(slice::from_raw_parts(b, 18)) else {
            return false;
        };
        let bytes = slice::from_raw_parts(wire, len);
        if &bytes[..4] != b"ZQ03" {
            return false;
        }
        let n = u64::from_le_bytes(bytes[4..12].try_into().unwrap()) as usize;
        let h = u64::from_le_bytes(bytes[12..20].try_into().unwrap()) as usize;
        if n > len - 20 || h != len - 20 - n {
            return false;
        }
        let proof = Proof {
            narg_string: bytes[20..20 + n].to_vec(),
            hints: bytes[20 + n..].to_vec(),
            #[cfg(debug_assertions)]
            pattern: Vec::new(),
        };
        s.verify(
            &[0; 32],
            slice::from_raw_parts(token, 32).try_into().unwrap(),
            slice::from_raw_parts(context, 32).try_into().unwrap(),
            &a,
            b,
            &proof,
        )
    }))
    .unwrap_or(false)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mldsa_q6::encode;
    #[test]
    fn public_api_and_one_use() {
        unsafe {
            let mut w = vec![Q6::from(3u64); 16];
            w[2] = Q6::from(9u64);
            let bytes = w.iter().flat_map(|x| encode(*x)).collect::<Vec<_>>();
            let a = vec![Q6::from(1u64); 16]
                .iter()
                .flat_map(|x| encode(*x))
                .collect::<Vec<_>>();
            let b = encode(Q6::from(54u64));
            let triples = [0u32, 1, 2];
            let members = [3u32];
            let mut root = [0u8; 32];
            let ctx = [12u8; 32];
            let h = zq_commit(
                16,
                triples.as_ptr(),
                1,
                members.as_ptr(),
                1,
                bytes.as_ptr(),
                root.as_mut_ptr(),
            );
            assert!(!h.is_null());
            let mut out = Bytes {
                data: ptr::null_mut(),
                len: 0,
            };
            assert!(zq_prove(h, ctx.as_ptr(), a.as_ptr(), b.as_ptr(), &mut out));
            let proof = slice::from_raw_parts(out.data, out.len).to_vec();
            zq_bytes_free(out);
            let check = |root: &[u8], context: &[u8], proof: &[u8]| {
                zq_verify(
                    16,
                    triples.as_ptr(),
                    1,
                    members.as_ptr(),
                    1,
                    root.as_ptr(),
                    context.as_ptr(),
                    a.as_ptr(),
                    b.as_ptr(),
                    proof.as_ptr(),
                    proof.len(),
                )
            };
            assert!(check(&root, &ctx, &proof));
            let mut wrong = root;
            wrong[0] ^= 1;
            assert!(!check(&wrong, &ctx, &proof));
            let mut wrongctx = ctx;
            wrongctx[0] ^= 1;
            assert!(!check(&root, &wrongctx, &proof));
            let mut bad = proof.clone();
            bad.push(0);
            assert!(!check(&root, &ctx, &bad));
            assert!(!check(&root, &ctx, &proof[..proof.len() - 1]));
            let mut out = Bytes {
                data: ptr::null_mut(),
                len: 0,
            };
            assert!(!zq_prove(h, ctx.as_ptr(), a.as_ptr(), b.as_ptr(), &mut out));
            zq_free(h);
        }
    }
}
