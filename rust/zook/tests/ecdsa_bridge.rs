//! Cross-language ABI contract: no witness is passed to zg_verify.
use whir::ecdsa_bridge::*;

fn number(n: u64) -> [u8; 32] {
    let mut b = [0; 32];
    b[..8].copy_from_slice(&n.to_le_bytes());
    b
}

#[test]
fn complete_residual_abi_and_negative_controls() {
    unsafe {
        let n = 1000;
        let products = [0usize, 1, 2];
        let setup = zg_setup(n, products.as_ptr(), 1, 4, 2, 128);
        assert!(!setup.is_null());
        let instance = [1u8; 32];
        let outer = [2u8; 32];
        let mut token = [0u8; 32];
        let mut raw = vec![0u8; 32 * n];
        raw[0..32].copy_from_slice(&number(2));
        raw[32..64].copy_from_slice(&number(3));
        raw[64..96].copy_from_slice(&number(6));
        let mut coeff = vec![0u8; 32 * n];
        coeff[..32].copy_from_slice(&number(1));
        let rhs = number(2);
        let state = zg_commit(setup, instance.as_ptr(), raw.as_ptr(), token.as_mut_ptr());
        assert!(!state.is_null());
        let mut proof = Bytes {
            data: std::ptr::null_mut(),
            len: 0,
        };
        assert!(zg_finish(
            setup,
            state,
            outer.as_ptr(),
            1,
            coeff.as_ptr(),
            rhs.as_ptr(),
            &mut proof
        ));
        let check = |instance: &[u8; 32],
                     token: &[u8; 32],
                     outer: &[u8; 32],
                     coeff: &[u8],
                     rhs: &[u8],
                     wire: &[u8]| {
            zg_verify(
                setup,
                instance.as_ptr(),
                token.as_ptr(),
                outer.as_ptr(),
                1,
                coeff.as_ptr(),
                rhs.as_ptr(),
                wire.as_ptr(),
                wire.len(),
            )
        };
        let wire = std::slice::from_raw_parts(proof.data, proof.len).to_vec();
        assert!(check(&instance, &token, &outer, &coeff, &rhs, &wire));
        let mut other = instance;
        other[0] ^= 1;
        assert!(!check(&other, &token, &outer, &coeff, &rhs, &wire));
        let mut other = token;
        other[0] ^= 1;
        assert!(!check(&instance, &other, &outer, &coeff, &rhs, &wire));
        let mut other = outer;
        other[0] ^= 1;
        assert!(!check(&instance, &token, &other, &coeff, &rhs, &wire));
        assert!(!check(&instance, &token, &outer, &coeff, &number(3), &wire));
        let mut other = coeff.clone();
        other[0] = 2;
        assert!(!check(&instance, &token, &outer, &other, &rhs, &wire));
        assert!(!check(
            &instance,
            &token,
            &outer,
            &coeff,
            &rhs,
            &wire[..wire.len() - 1]
        ));
        let mut other = wire.clone();
        other.push(0);
        assert!(!check(&instance, &token, &outer, &coeff, &rhs, &other));
        for offset in [0, 8, 16, wire.len() / 2, wire.len() - 1] {
            let mut other = wire.clone();
            other[offset] ^= 1;
            assert!(!check(&instance, &token, &outer, &coeff, &rhs, &other));
        }
        let swapped = [0usize, 2, 1];
        let wrong_setup = zg_setup(n, swapped.as_ptr(), 1, 4, 2, 128);
        assert!(!wrong_setup.is_null());
        assert!(!zg_verify(
            wrong_setup,
            instance.as_ptr(),
            token.as_ptr(),
            outer.as_ptr(),
            1,
            coeff.as_ptr(),
            rhs.as_ptr(),
            wire.as_ptr(),
            wire.len()
        ));
        zg_setup_free(wrong_setup);
        // Honest API rejects invalid products and noncanonical field encodings.
        let mut bad = raw.clone();
        bad[64..96].copy_from_slice(&number(7));
        assert!(zg_commit(setup, instance.as_ptr(), bad.as_ptr(), token.as_mut_ptr()).is_null());
        bad[..32].fill(255);
        assert!(zg_commit(setup, instance.as_ptr(), bad.as_ptr(), token.as_mut_ptr()).is_null());
        let state = zg_commit(setup, instance.as_ptr(), raw.as_ptr(), token.as_mut_ptr());
        assert!(!state.is_null());
        let mut out = Bytes {
            data: std::ptr::null_mut(),
            len: 0,
        };
        assert!(!zg_finish(
            setup,
            state,
            outer.as_ptr(),
            1,
            coeff.as_ptr(),
            number(3).as_ptr(),
            &mut out
        ));
        zg_bytes_free(proof);
        zg_setup_free(setup);
    }
}
