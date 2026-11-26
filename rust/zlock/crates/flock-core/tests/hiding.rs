use flock_core::{pcs::hiding::*, field::F128};
    fn dot(a:&[F128],b:&[F128])->F128 { a.iter().zip(b).fold(F128::ZERO, |s,(&x,&y)|s+x*y) }
    #[test]
    fn native_roundtrip_and_statement_mutations() {
        let w:Vec<_>=(0..97).map(|i|F128::new(i*79+13,i)).collect();
        let a:Vec<_>=(0..w.len()).map(|i|F128::new(i as u64+1,3)).collect();
        let b=dot(&a,&w);
        let committed=commit(&w).unwrap();
        assert!(committed.initial_queries()+2 <= 512);
        let c=committed.commitment();
        let proof=committed.open(&a,b,b"context").unwrap();
        assert!(verify(&c,&a,b,b"context",&proof));
        assert!(!verify(&c,&a,b+F128::ONE,b"context",&proof));
        assert!(!verify(&c,&a,b,b"other",&proof));
        let mut bad=proof.clone(); bad.mask_claim+=F128::ONE;
        assert!(!verify(&c,&a,b,b"context",&bad));
        let mut bad=proof.clone(); bad.ligerito.final_proof.yr[0]+=F128::ONE;
        assert!(!verify(&c,&a,b,b"context",&bad));
        let mut bad=proof; bad.ligerito.sumcheck_transcript.clear();
        assert!(!verify(&c,&a,b,b"context",&bad));
    }
    #[test]
    fn rejects_false_claim_and_uses_fresh_commitments() {
        let w=vec![F128::ONE;33];let a=vec![F128::ONE;33];
        let c=commit(&w).unwrap();let d=commit(&w).unwrap();
        assert_ne!(c.commitment(),d.commitment());
        assert!(c.open(&a,F128::ZERO,b"").is_err());
        assert!(commit(&[]).is_err());
    }
    #[test]
    fn low_degree_pad_rank_includes_zero_domain_point() {
        // Obtain the actual native encoder's pad-column evaluation matrix.
        // Any prefix t coefficients span degree<t on this unshifted domain.
        use flock_core::ntt::AdditiveNttF128;
        let ntt=AdditiveNttF128::standard(5);
        let points=[0usize,1,3,7,16,23,30,31];
        let mut matrix=vec![vec![F128::ZERO;8];8];
        for j in 0..8 {
            let mut coeff=vec![F128::ZERO;32];coeff[j]=F128::ONE;
            ntt.forward_transform(&mut coeff);
            for (i,&p) in points.iter().enumerate(){matrix[i][j]=coeff[p];}
        }
        for col in 0..8 {
            let pivot=(col..8).find(|&i|matrix[i][col]!=F128::ZERO).expect("full pad rank");
            matrix.swap(col,pivot);let inv=matrix[col][col].inv();
            for j in col..8 {matrix[col][j]*=inv;}
            for i in 0..8 {if i!=col {let scale=matrix[i][col];for j in col..8 {let v=matrix[col][j];matrix[i][j]+=scale*v;}}}
        }
    }