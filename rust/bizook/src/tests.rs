//! End-to-end and adversarial tests. Negative cases run the real prover with
//! its honest-witness checks switched off and require the verifier to reject.
use crate::ffi::*;
use crate::field::{as_bytes, dot, F128};
use crate::protocol::*;
use crate::sha::Rng;

const SEC: u32 = 110;

pub(crate) struct Instance {
    pub w: Vec<F128>,
    pub triples: Vec<Triple>,
    pub members: Vec<u32>,
    pub form: Vec<F128>,
    pub target: F128,
}
/// Random element of GF(2^16): the norm of a random field element.
pub(crate) fn subfield(rng: &mut Rng) -> F128 {
    let e: u128 = (0..8).map(|k| 1u128 << (16 * k)).sum();
    rng.field().pow(e)
}
/// Random consistent witness with the requested relation counts on disjoint cells.
pub(crate) fn instance(
    n: usize,
    squares: usize,
    general: usize,
    members: usize,
    seed: u8,
) -> Instance {
    assert!(n >= 2 * squares + 3 * general + members + 1);
    let mut rng = Rng::from_seed([seed; 32]);
    let mut w = rng.fields(n);
    let mut next = 0u32;
    let mut fresh = || {
        next += 1;
        next - 1
    };
    let mut triples = Vec::new();
    for k in 0..squares + general {
        // Interleave the two kinds so their order in the list is mixed.
        if k % 2 == 0
            && triples
                .iter()
                .filter(|t: &&Triple| t.left == t.right)
                .count()
                < squares
            || triples
                .iter()
                .filter(|t: &&Triple| t.left != t.right)
                .count()
                >= general
        {
            let (a, o) = (fresh(), fresh());
            w[o as usize] = w[a as usize].square();
            triples.push(Triple {
                left: a,
                right: a,
                output: o,
            });
        } else {
            let (l, r, o) = (fresh(), fresh(), fresh());
            w[o as usize] = w[l as usize] * w[r as usize];
            triples.push(Triple {
                left: l,
                right: r,
                output: o,
            });
        }
    }
    let members: Vec<u32> = (0..members).map(|_| fresh()).collect();
    for &m in &members {
        w[m as usize] = subfield(&mut rng);
    }
    let form = rng.fields(n);
    let target = dot(&form, &w);
    Instance {
        w,
        triples,
        members,
        form,
        target,
    }
}
impl Instance {
    fn commit(&self, seed: u8, check: bool) -> Result<Committed, String> {
        commit_with(
            &self.w,
            &self.triples,
            &self.members,
            SEC,
            &mut Rng::from_seed([seed; 32]),
            check,
        )
    }
    fn verify(&self, root: &[u8; 32], context: &[u8], proof: &[u8]) -> bool {
        verify_with(
            self.w.len(),
            &self.triples,
            &self.members,
            SEC,
            root,
            &self.form,
            self.target,
            context,
            proof,
        )
    }
    /// Proof from the unchecked prover for whatever this instance claims.
    fn forge(&self, seed: u8) -> ([u8; 32], Vec<u8>) {
        let mut c = self.commit(seed, false).unwrap();
        let proof = c
            .prove_with(&self.form, self.target, b"ctx", false)
            .unwrap();
        (c.root(), proof)
    }
}

#[test]
fn accepts_valid_openings_of_several_shapes() {
    for (n, sq, gen, mem, seed) in [
        (1, 0, 0, 0, 1u8),
        (2, 0, 0, 1, 2),
        (60, 3, 2, 2, 3),
        (300, 0, 0, 0, 4),
        (2500, 40, 0, 0, 5),
        (2500, 0, 9, 0, 6),
        (6000, 20, 5, 8, 7),
        (40000, 30, 6, 16, 8),
    ] {
        let x = instance(n, sq, gen, mem, seed);
        let mut c = x.commit(seed, true).unwrap();
        let root = c.root();
        let proof = c.prove(&x.form, x.target, b"ctx").unwrap();
        assert_eq!(proof.len(), c.layout.proof_len());
        assert!(x.verify(&root, b"ctx", &proof), "n {n}");
        assert!(
            c.prove(&x.form, x.target, b"ctx").is_err(),
            "second opening must fail"
        );
        assert!(!x.verify(&root, b"other", &proof));
    }
}

#[test]
fn accepts_many_random_shapes() {
    let mut rng = Rng::from_seed([77; 32]);
    for round in 0..120u32 {
        let pick = |rng: &mut Rng, bound: u128| (rng.field().0 % bound) as usize;
        let (sq, gen, mem) = (pick(&mut rng, 12), pick(&mut rng, 6), pick(&mut rng, 5));
        let n =
            2 * sq + 3 * gen + mem + 1 + pick(&mut rng, if round % 10 == 0 { 9000 } else { 300 });
        let x = instance(n, sq, gen, mem, (round % 250) as u8);
        let mut c = x.commit(round as u8, true).unwrap();
        let proof = c.prove(&x.form, x.target, &round.to_le_bytes()).unwrap();
        assert!(
            x.verify(&c.root(), &round.to_le_bytes(), &proof),
            "round {round} n {n}"
        );
        // The same proof never verifies against a neighbouring claim.
        let mut y = Instance {
            w: x.w.clone(),
            triples: x.triples.clone(),
            members: x.members.clone(),
            form: x.form.clone(),
            target: x.target + F128(1 << (round % 128)),
        };
        assert!(!y.verify(&c.root(), &round.to_le_bytes(), &proof));
        y.target = x.target;
        y.form[n - 1] += F128::ONE;
        assert!(!y.verify(&c.root(), &round.to_le_bytes(), &proof));
    }
}

#[test]
fn layout_rules_and_full_size_parameters() {
    for n in [1usize, 17, 2047, 2048, 80724, 300_000] {
        let lay = Layout::new(n, &[], &[], SEC).unwrap();
        assert!(lay.l0 % 256 == 0 && WCOLS * lay.l0 >= n + 2);
        assert!(lay.p0 >= lay.t0 + 8 && lay.p0 <= 256 && lay.m0 == lay.l0 + lay.p0);
        assert!(4 * lay.m0 <= 1 << lay.d0 && 8 * lay.l1 <= 1 << lay.d1 && COLS1 * lay.l1 >= lay.m0);
        for (len, log, t) in [(lay.m0, lay.d0, lay.t0), (lay.l1, lay.d1, lay.t1)] {
            let keep = (1.0 + len as f64 / (1u64 << log) as f64) / 2.0;
            assert!(t as f64 * -keep.log2() >= f64::from(SEC));
            assert!((t - 2) as f64 * -keep.log2() < f64::from(SEC));
        }
    }
    // The credential's binary domain: 80,724 cells, 138 triples (120 squarings), 64 members.
    let x = full_size_statement();
    let lay = Layout::new(80724, &x.0, &x.1, SEC).unwrap();
    assert_eq!((lay.l0, lay.p0, lay.d0, lay.t0), (10240, 150, 16, 141));
    assert_eq!((lay.l1, lay.d1, lay.t1), (650, 13, 125));
    assert_eq!(lay.squares.len(), 120 + 16 * 64);
    assert_eq!(lay.general.len(), 18);
    assert_eq!(lay.proof_len(), 151_876);
    assert!(Layout::new(0, &[], &[], SEC).is_err());
    assert!(Layout::new(
        5,
        &[Triple {
            left: 0,
            right: 1,
            output: 5
        }],
        &[],
        SEC
    )
    .is_err());
    assert!(Layout::new(5, &[], &[3, 3], SEC).is_err());
    assert!(Layout::new(5, &[], &[4, 2], SEC).is_err());
    assert!(Layout::new(5, &[], &[], 400).is_err());
}
pub(crate) fn full_size_statement() -> (Vec<Triple>, Vec<u32>) {
    let mut triples = Vec::new();
    for k in 0..120u32 {
        triples.push(Triple {
            left: 2 * k,
            right: 2 * k,
            output: 2 * k + 1,
        });
    }
    for k in 0..18u32 {
        triples.push(Triple {
            left: 240 + 3 * k,
            right: 241 + 3 * k,
            output: 242 + 3 * k,
        });
    }
    (triples, (0..64u32).map(|k| 1000 + k).collect())
}

#[test]
fn commitments_and_proofs_use_fresh_randomness() {
    let x = instance(200, 2, 2, 2, 11);
    let mut a = commit(&x.w, &x.triples, &x.members).unwrap();
    let mut b = commit(&x.w, &x.triples, &x.members).unwrap();
    assert_ne!(a.root(), b.root());
    let (pa, pb) = (
        a.prove(&x.form, x.target, b"").unwrap(),
        b.prove(&x.form, x.target, b"").unwrap(),
    );
    assert_ne!(pa, pb);
    let sec = security_bits();
    for (c, p) in [(&a, &pa), (&b, &pb)] {
        assert!(verify_with(
            200,
            &x.triples,
            &x.members,
            sec,
            &c.root(),
            &x.form,
            x.target,
            b"",
            p
        ));
    }
    // No witness cell appears verbatim in the proof.
    for cell in &x.w {
        assert!(!pa.windows(16).any(|win| win == cell.to_bytes()));
    }
}

#[test]
fn honest_prover_refuses_invalid_witnesses() {
    let x = instance(300, 4, 3, 3, 12);
    let mut y = instance(300, 4, 3, 3, 12);
    y.w[y.triples[0].output as usize] += F128::ONE;
    assert!(y.commit(1, true).is_err());
    let mut y = instance(300, 4, 3, 3, 12);
    y.w[y.members[1] as usize] = F128(0x1_0000_0000);
    assert!(y.commit(1, true).err().unwrap().contains("GF(2^16)"));
    let mut c = x.commit(1, true).unwrap();
    assert!(c.prove(&x.form, x.target + F128::ONE, b"ctx").is_err());
    assert!(
        c.prove(&x.form, x.target, b"ctx").is_err(),
        "a failed attempt consumes the commitment"
    );
    let mut c = x.commit(1, true).unwrap();
    assert!(c.prove(&x.form[1..], x.target, b"ctx").is_err());
}

#[test]
fn rejects_false_linear_claim() {
    let mut x = instance(700, 5, 4, 4, 13);
    x.target += F128::ONE;
    let (root, proof) = x.forge(1);
    assert!(!x.verify(&root, b"ctx", &proof));
    // The same commitment opened honestly is accepted, so the rejection is due to the claim.
    x.target += F128::ONE;
    let (root, proof) = x.forge(1);
    assert!(x.verify(&root, b"ctx", &proof));
}

#[test]
fn rejects_false_general_product() {
    for which in [0usize, 1, 2] {
        let mut x = instance(700, 5, 4, 4, 14);
        let t = *x
            .triples
            .iter()
            .filter(|t| t.left != t.right)
            .nth(1)
            .unwrap();
        let cell = [t.left, t.right, t.output][which] as usize;
        x.w[cell] += F128(3);
        x.target = dot(&x.form, &x.w);
        let (root, proof) = x.forge(2);
        assert!(!x.verify(&root, b"ctx", &proof), "changed operand {which}");
    }
}

#[test]
fn rejects_false_squaring() {
    for which in [0usize, 1] {
        let mut x = instance(700, 5, 4, 4, 15);
        let t = *x
            .triples
            .iter()
            .filter(|t| t.left == t.right)
            .nth(2)
            .unwrap();
        x.w[[t.left, t.output][which] as usize] += F128(1 << 77);
        x.target = dot(&x.form, &x.w);
        let (root, proof) = x.forge(3);
        assert!(!x.verify(&root, b"ctx", &proof), "changed operand {which}");
    }
}

#[test]
fn rejects_member_outside_subfield() {
    for bad in [
        F128(1 << 16),
        F128(u128::MAX),
        F128(0x1234_5678_9abc_def0_0fed_cba9_8765_4321),
    ] {
        assert!(!bad.in_gf16());
        let mut x = instance(700, 5, 4, 4, 16);
        x.w[x.members[2] as usize] = bad;
        x.target = dot(&x.form, &x.w);
        let (root, proof) = x.forge(4);
        assert!(!x.verify(&root, b"ctx", &proof));
    }
    // Control: any subfield value in that cell is accepted.
    let mut x = instance(700, 5, 4, 4, 16);
    x.w[x.members[2] as usize] = F128(0);
    x.target = dot(&x.form, &x.w);
    let (root, proof) = x.forge(4);
    assert!(x.verify(&root, b"ctx", &proof));
}

#[test]
fn rejects_commitment_far_from_the_code() {
    use crate::merkle::{hash_rows, Tree};
    // The prover commits to a matrix that is not a codeword in one column on a
    // fraction of the rows, then runs the rest of the protocol unchanged.
    for (column, every) in [(0usize, 2usize), (5, 2), (8, 2), (13, 3)] {
        let x = instance(700, 5, 4, 4, 21);
        let mut c = x.commit(9, true).unwrap();
        let rows = 1usize << c.layout.d0;
        for i in (0..rows).step_by(every) {
            c.code[column * rows + i] += F128(1 + i as u128);
        }
        c.tree = Tree::build(hash_rows(0, c.layout.d0, 2 * WCOLS, &c.code));
        let root = c.root();
        let proof = c.prove_with(&x.form, x.target, b"ctx", false).unwrap();
        assert!(
            !x.verify(&root, b"ctx", &proof),
            "column {column} every {every}"
        );
    }
    // Control: rebuilding the tree over the untouched matrix changes nothing.
    let x = instance(700, 5, 4, 4, 21);
    let mut c = x.commit(9, true).unwrap();
    c.tree = Tree::build(hash_rows(0, c.layout.d0, 2 * WCOLS, &c.code));
    let root = c.root();
    let proof = c.prove(&x.form, x.target, b"ctx").unwrap();
    assert!(x.verify(&root, b"ctx", &proof));
}

#[test]
fn rejects_changed_public_statement() {
    let x = instance(700, 5, 4, 4, 17);
    let (root, proof) = x.forge(5);
    assert!(x.verify(&root, b"ctx", &proof));
    let v =
        |n: usize,
         tr: &[Triple],
         mem: &[u32],
         sec: u32,
         root: &[u8; 32],
         form: &[F128],
         target: F128,
         ctx: &[u8]| { verify_with(n, tr, mem, sec, root, form, target, ctx, &proof) };
    assert!(!v(
        700, &x.triples, &x.members, SEC, &root, &x.form, x.target, b"ctX"
    ));
    assert!(!v(
        700, &x.triples, &x.members, SEC, &root, &x.form, x.target, b""
    ));
    let mut other = root;
    other[31] ^= 0x80;
    assert!(!v(
        700, &x.triples, &x.members, SEC, &other, &x.form, x.target, b"ctx"
    ));
    assert!(!v(
        700,
        &x.triples,
        &x.members,
        SEC,
        &root,
        &x.form,
        x.target + F128::ONE,
        b"ctx"
    ));
    let mut form = x.form.clone();
    form[699] += F128::ONE;
    assert!(!v(
        700, &x.triples, &x.members, SEC, &root, &form, x.target, b"ctx"
    ));
    assert!(!v(
        700,
        &x.triples,
        &x.members,
        SEC,
        &root,
        &x.form[..699],
        x.target,
        b"ctx"
    ));
    let mut triples = x.triples.clone();
    triples[0].output += 1;
    assert!(!v(
        700, &triples, &x.members, SEC, &root, &x.form, x.target, b"ctx"
    ));
    assert!(!v(
        700,
        &x.triples[1..],
        &x.members,
        SEC,
        &root,
        &x.form,
        x.target,
        b"ctx"
    ));
    triples = x.triples.clone();
    triples.swap(0, 1);
    assert!(!v(
        700, &triples, &x.members, SEC, &root, &x.form, x.target, b"ctx"
    ));
    assert!(!v(
        700,
        &x.triples,
        &x.members[1..],
        SEC,
        &root,
        &x.form,
        x.target,
        b"ctx"
    ));
    let mut members = x.members.clone();
    members[3] += 1;
    assert!(!v(
        700, &x.triples, &members, SEC, &root, &x.form, x.target, b"ctx"
    ));
    assert!(!v(
        700,
        &x.triples,
        &x.members,
        SEC - 1,
        &root,
        &x.form,
        x.target,
        b"ctx"
    ));
    assert!(!v(
        700,
        &x.triples,
        &x.members,
        SEC + 1,
        &root,
        &x.form,
        x.target,
        b"ctx"
    ));
    let mut longer = x.form.clone();
    longer.push(F128::ZERO);
    assert!(!v(
        701, &x.triples, &x.members, SEC, &root, &longer, x.target, b"ctx"
    ));
    // A proof for another commitment to the same witness does not transfer.
    let (root2, proof2) = x.forge(6);
    assert!(x.verify(&root2, b"ctx", &proof2));
    assert!(!x.verify(&root, b"ctx", &proof2));
    assert!(!x.verify(&root2, b"ctx", &proof));
}

#[test]
fn rejects_modified_truncated_and_extended_proofs() {
    let x = instance(60, 3, 2, 2, 18);
    let (root, proof) = x.forge(7);
    assert!(x.verify(&root, b"ctx", &proof));
    let lay = Layout::new(60, &x.triples, &x.members, SEC).unwrap();
    // Every byte of the scalar sections, then a stride through the openings,
    // plus the first and last byte of each section.
    let mut offsets: Vec<usize> = (0..900.min(proof.len())).collect();
    offsets.extend((900..proof.len()).step_by(197));
    let mut at = 0;
    for (_, len) in lay.sections() {
        offsets.extend([at, at + len - 1]);
        at += len;
    }
    assert_eq!(at, proof.len());
    let mut flipped = 0;
    for &i in &offsets {
        for bit in [0u8, 7] {
            let mut bad = proof.clone();
            bad[i] ^= 1 << bit;
            assert!(
                !x.verify(&root, b"ctx", &bad),
                "flip at byte {i} bit {bit} accepted"
            );
            flipped += 1;
        }
    }
    assert!(flipped > 2000);
    for cut in [0, 1, 4, 100, proof.len() - 1] {
        assert!(!x.verify(&root, b"ctx", &proof[..cut]));
    }
    let mut longer = proof.clone();
    longer.push(0);
    assert!(!x.verify(&root, b"ctx", &longer));
    longer.extend_from_slice(&proof);
    assert!(!x.verify(&root, b"ctx", &longer));
    // Swapping two opened rows (with their paths) breaks the index binding.
    let start: usize = lay.sections()[..6].iter().map(|s| s.1).sum();
    let row = lay.sections()[6].1 / lay.t0;
    let mut swapped = proof.clone();
    let (a, b) = (start, start + row);
    let first = swapped[a..a + row].to_vec();
    swapped.copy_within(b..b + row, a);
    swapped[b..b + row].copy_from_slice(&first);
    assert!(!x.verify(&root, b"ctx", &swapped));
}

#[test]
fn rejects_spliced_sections_from_another_valid_proof() {
    let x = instance(60, 3, 2, 2, 19);
    let (root_a, a) = x.forge(8);
    let (root_b, b) = x.forge(9);
    let lay = Layout::new(60, &x.triples, &x.members, SEC).unwrap();
    let mut at = 0;
    for (name, len) in lay.sections() {
        if name != "magic" {
            let mut mixed = a.clone();
            mixed[at..at + len].copy_from_slice(&b[at..at + len]);
            assert!(!x.verify(&root_a, b"ctx", &mixed), "spliced {name}");
            assert!(!x.verify(&root_b, b"ctx", &mixed), "spliced {name}");
        }
        at += len;
    }
}

#[test]
fn c_interface_roundtrip_and_misuse() {
    unsafe {
        let x = instance(400, 3, 2, 3, 20);
        let triples: Vec<Triple> = x.triples.clone();
        let mut root = [0u8; 32];
        let mut handle: *mut Bz3Handle = std::ptr::null_mut();
        let w = as_bytes(&x.w);
        let commit_call = |w: *const u8, handle: &mut *mut Bz3Handle, root: &mut [u8; 32]| {
            bz3_commit(
                w,
                400,
                triples.as_ptr(),
                triples.len(),
                x.members.as_ptr(),
                x.members.len(),
                handle,
                root.as_mut_ptr(),
            )
        };
        assert_eq!(commit_call(w.as_ptr(), &mut handle, &mut root), 0);
        assert!(!handle.is_null());
        let target = x.target.to_bytes();
        let form = as_bytes(&x.form);
        let mut out = Bz3Buffer {
            data: std::ptr::null_mut(),
            len: 0,
        };
        assert_eq!(
            bz3_prove(
                handle,
                form.as_ptr(),
                target.as_ptr(),
                b"abc".as_ptr(),
                3,
                &mut out
            ),
            0
        );
        let proof = std::slice::from_raw_parts(out.data, out.len).to_vec();
        bz3_buffer_free(&mut out);
        assert!(out.data.is_null());
        bz3_buffer_free(&mut out);
        let check = |root: &[u8; 32], target: &[u8; 16], ctx: &[u8], proof: &[u8]| {
            bz3_verify(
                400,
                triples.as_ptr(),
                triples.len(),
                x.members.as_ptr(),
                x.members.len(),
                root.as_ptr(),
                form.as_ptr(),
                target.as_ptr(),
                ctx.as_ptr(),
                ctx.len(),
                proof.as_ptr(),
                proof.len(),
            )
        };
        assert_eq!(check(&root, &target, b"abc", &proof), 1);
        assert_eq!(check(&root, &target, b"abd", &proof), 0);
        assert_eq!(check(&root, &target, b"", &proof), 0);
        assert_eq!(
            check(&root, &(x.target + F128::ONE).to_bytes(), b"abc", &proof),
            0
        );
        assert_eq!(check(&root, &target, b"abc", &proof[1..]), 0);
        assert_eq!(check(&[0; 32], &target, b"abc", &proof), 0);
        // Misuse: reuse, null pointers, out-of-range statement.
        assert_eq!(
            bz3_prove(
                handle,
                form.as_ptr(),
                target.as_ptr(),
                b"abc".as_ptr(),
                3,
                &mut out
            ),
            -1
        );
        let message = std::ffi::CStr::from_ptr(bz3_last_error())
            .to_str()
            .unwrap()
            .to_owned();
        assert!(message.contains("already opened"), "{message}");
        bz3_handle_free(handle);
        bz3_handle_free(std::ptr::null_mut());
        assert_eq!(
            bz3_prove(
                std::ptr::null_mut(),
                form.as_ptr(),
                target.as_ptr(),
                std::ptr::null(),
                0,
                &mut out
            ),
            -1
        );
        let mut h2: *mut Bz3Handle = std::ptr::null_mut();
        assert_eq!(commit_call(std::ptr::null(), &mut h2, &mut root), -1);
        assert!(h2.is_null());
        let bad = [5u32];
        assert_eq!(
            bz3_verify(
                4,
                std::ptr::null(),
                0,
                bad.as_ptr(),
                1,
                root.as_ptr(),
                form.as_ptr(),
                target.as_ptr(),
                std::ptr::null(),
                0,
                proof.as_ptr(),
                proof.len()
            ),
            0
        );
        assert_eq!(
            bz3_verify(
                400,
                std::ptr::null(),
                1,
                std::ptr::null(),
                0,
                root.as_ptr(),
                form.as_ptr(),
                target.as_ptr(),
                std::ptr::null(),
                0,
                proof.as_ptr(),
                proof.len()
            ),
            -1
        );
        // A witness violating a product is refused at commitment, with a reason.
        let mut wrong = x.w.clone();
        wrong[x.triples[0].output as usize] += F128::ONE;
        assert_eq!(
            commit_call(as_bytes(&wrong).as_ptr(), &mut h2, &mut root),
            -1
        );
        assert!(std::ffi::CStr::from_ptr(bz3_last_error())
            .to_str()
            .unwrap()
            .contains("false product"));
        assert_eq!(bz3_security_bits(), security_bits());
    }
}
