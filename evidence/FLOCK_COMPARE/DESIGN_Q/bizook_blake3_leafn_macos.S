	.section	__TEXT,__literal16,16byte_literals
	.p2align	4, 0x0                          ; -- Begin function bizook_blake3_hash8_neon_leafn
lBZCPI0_0:
	.byte	1                               ; 0x1
	.byte	2                               ; 0x2
	.byte	3                               ; 0x3
	.byte	0                               ; 0x0
	.byte	5                               ; 0x5
	.byte	6                               ; 0x6
	.byte	7                               ; 0x7
	.byte	4                               ; 0x4
	.byte	9                               ; 0x9
	.byte	10                              ; 0xa
	.byte	11                              ; 0xb
	.byte	8                               ; 0x8
	.byte	13                              ; 0xd
	.byte	14                              ; 0xe
	.byte	15                              ; 0xf
	.byte	12                              ; 0xc
	.section	__TEXT,__text,regular,pure_instructions
	.private_extern	_bizook_blake3_hash8_neon_leafn
	.globl	_bizook_blake3_hash8_neon_leafn
	.p2align	2
_bizook_blake3_hash8_neon_leafn:        ; @bizook_blake3_hash8_neon_leafn
	.cfi_startproc
; %bb.0:
	cbz	x3, LBZBB0_9
; %bb.1:
	stp	d15, d14, [sp, #-160]!          ; 16-byte Folded Spill
	stp	d13, d12, [sp, #16]             ; 16-byte Folded Spill
	stp	d11, d10, [sp, #32]             ; 16-byte Folded Spill
	stp	d9, d8, [sp, #48]               ; 16-byte Folded Spill
	stp	x28, x27, [sp, #64]             ; 16-byte Folded Spill
	stp	x26, x25, [sp, #80]             ; 16-byte Folded Spill
	stp	x24, x23, [sp, #96]             ; 16-byte Folded Spill
	stp	x22, x21, [sp, #112]            ; 16-byte Folded Spill
	stp	x20, x19, [sp, #128]            ; 16-byte Folded Spill
	stp	x29, x30, [sp, #144]            ; 16-byte Folded Spill
	sub	sp, sp, #944
	.cfi_def_cfa_offset 1104
	.cfi_offset w30, -8
	.cfi_offset w29, -16
	.cfi_offset w19, -24
	.cfi_offset w20, -32
	.cfi_offset w21, -40
	.cfi_offset w22, -48
	.cfi_offset w23, -56
	.cfi_offset w24, -64
	.cfi_offset w25, -72
	.cfi_offset w26, -80
	.cfi_offset w27, -88
	.cfi_offset w28, -96
	.cfi_offset b8, -104
	.cfi_offset b9, -112
	.cfi_offset b10, -120
	.cfi_offset b11, -128
	.cfi_offset b12, -136
	.cfi_offset b13, -144
	.cfi_offset b14, -152
	.cfi_offset b15, -160
	mov	x8, #0                          ; =0x0
	lsl	x9, x4, #6
	lsl	x10, x4, #9
	cmp	x4, #0
	lsl	x11, x4, #7
	add	x20, x4, x4, lsl #1
	lsl	x12, x20, #6
	mov	w13, #2                         ; =0x2
	cinc	w14, w13, eq
	dup.4s	v0, w14
	str	q0, [sp, #16]                   ; 16-byte Folded Spill
	mov	w14, #58983                     ; =0xe667
	movk	w14, #27145, lsl #16
	dup.4s	v1, w14
	mov	w15, #52505                     ; =0xcd19
	movk	w15, #23520, lsl #16
	dup.4s	v0, w15
	stp	q0, q1, [sp, #128]              ; 32-byte Folded Spill
	lsl	x16, x4, #8
	mov	w17, #55723                     ; =0xd9ab
	movk	w17, #8067, lsl #16
	dup.4s	v1, w17
	mov	w5, #26764                      ; =0x688c
	movk	w5, #39685, lsl #16
	dup.4s	v0, w5
	stp	q0, q1, [sp, #96]               ; 32-byte Folded Spill
	mov	w6, #21119                      ; =0x527f
	movk	w6, #20750, lsl #16
	dup.4s	v1, w6
	add	x7, x4, x4, lsl #2
	lsl	x7, x7, #6
	mov	w19, #62778                     ; =0xf53a
	movk	w19, #42319, lsl #16
	lsl	x20, x20, #7
	dup.4s	v0, w19
	stp	q0, q1, [sp, #64]               ; 32-byte Folded Spill
	add	x0, x0, #48
	mov	w21, #62322                     ; =0xf372
	movk	w21, #15470, lsl #16
	dup.4s	v0, w21
	str	q0, [sp, #48]                   ; 16-byte Folded Spill
	sub	x22, x10, x4, lsl #6
LBZloh0:
	adrp	x23, lBZCPI0_0@PAGE
LBZloh1:
	ldr	q19, [x23, lBZCPI0_0@PAGEOFF]
	mov	w23, #44677                     ; =0xae85
	movk	w23, #47975, lsl #16
	dup.4s	v0, w23
	str	q0, [sp, #32]                   ; 16-byte Folded Spill
	str	q19, [sp, #928]                 ; 16-byte Folded Spill
	b	LBZBB0_3
LBZBB0_2:                                 ;   in Loop: Header=BB0_3 Depth=1
	trn1.4s	v0, v3, v23
	trn1.4s	v1, v22, v24
	zip2.2d	v2, v0, v1
	mov.16b	v5, v3
	mov.16b	v3, v0
	mov.d	v3[1], v1[0]
	trn2.4s	v1, v5, v23
	trn2.4s	v5, v22, v24
	zip2.2d	v0, v1, v5
	mov.d	v1[1], v5[0]
	add	x24, x2, x8, lsl #8
	trn1.4s	v5, v27, v26
	trn2.4s	v6, v27, v26
	trn1.4s	v16, v4, v7
	zip2.2d	v17, v5, v16
	mov.d	v5[1], v16[0]
	trn2.4s	v16, v4, v7
	zip2.2d	v18, v6, v16
	mov.d	v6[1], v16[0]
	stp	q3, q5, [x24]
	stp	q1, q6, [x24, #32]
	stp	q2, q17, [x24, #64]
	trn1.4s	v1, v13, v20
	trn2.4s	v2, v13, v20
	trn1.4s	v3, v12, v29
	zip2.2d	v5, v1, v3
	mov.d	v1[1], v3[0]
	trn2.4s	v3, v12, v29
	zip2.2d	v4, v2, v3
	mov.d	v2[1], v3[0]
	trn1.4s	v3, v25, v31
	trn2.4s	v6, v25, v31
	trn1.4s	v7, v28, v30
	zip2.2d	v16, v3, v7
	mov.d	v3[1], v7[0]
	trn2.4s	v7, v28, v30
	zip2.2d	v17, v6, v7
	mov.d	v6[1], v7[0]
	stp	q0, q18, [x24, #96]
	stp	q1, q3, [x24, #128]
	stp	q2, q6, [x24, #160]
	stp	q5, q16, [x24, #192]
	add	x8, x8, #1
	add	x0, x0, x10
	stp	q4, q17, [x24, #224]
	cmp	x8, x3
	b.eq	LBZBB0_8
LBZBB0_3:                                 ; =>This Loop Header: Depth=1
                                        ;     Child Loop BB0_5 Depth 2
	ldp	q16, q6, [sp, #32]              ; 32-byte Folded Reload
	mov.16b	v20, v16
	mov.16b	v12, v6
	ldp	q5, q3, [sp, #64]               ; 32-byte Folded Reload
	mov.16b	v29, v5
	mov.16b	v25, v3
	ldp	q26, q1, [sp, #96]              ; 32-byte Folded Reload
	mov.16b	v31, v26
	mov.16b	v28, v1
	ldr	q0, [sp, #128]                  ; 16-byte Folded Reload
	mov.16b	v30, v0
	mov.16b	v23, v16
	mov.16b	v22, v6
	mov.16b	v24, v5
	mov.16b	v27, v3
	mov.16b	v4, v1
	mov.16b	v7, v0
	ldr	q3, [sp, #144]                  ; 16-byte Folded Reload
	mov.16b	v13, v3
	mov.16b	v21, v19
	cbz	x4, LBZBB0_6
; %bb.4:                                ;   in Loop: Header=BB0_3 Depth=1
	mov	x24, #0                         ; =0x0
	dup.4s	v0, w23
	dup.4s	v1, w21
	dup.4s	v2, w19
	dup.4s	v25, w6
	dup.4s	v31, w5
	dup.4s	v28, w17
	mov	w15, #52505                     ; =0xcd19
	movk	w15, #23520, lsl #16
	dup.4s	v30, w15
	mov	x25, x0
	mov	x26, x4
	mov.16b	v29, v2
	mov.16b	v12, v1
	mov.16b	v20, v0
	mov.16b	v7, v30
	mov.16b	v4, v28
	mov.16b	v26, v31
	mov.16b	v27, v25
	stp	q2, q1, [sp, #176]              ; 32-byte Folded Spill
	mov.16b	v24, v2
	dup.4s	v13, w14
	mov.16b	v22, v1
	str	q0, [sp, #208]                  ; 16-byte Folded Spill
	mov.16b	v23, v0
	mov.16b	v3, v13
	str	q13, [sp, #160]                 ; 16-byte Folded Spill
LBZBB0_5:                                 ;   Parent Loop BB0_3 Depth=1
                                        ; =>  This Inner Loop Header: Depth=2
	stp	q4, q3, [sp, #384]              ; 32-byte Folded Spill
	str	q29, [sp, #240]                 ; 16-byte Folded Spill
	stp	q30, q23, [sp, #320]            ; 32-byte Folded Spill
	str	q12, [sp, #272]                 ; 16-byte Folded Spill
	stp	q24, q22, [sp, #352]            ; 32-byte Folded Spill
	add	x27, x25, x9
	ldp	q0, q1, [x25, #-48]
	ldp	q2, q3, [x27, #-48]
	trn1.4s	v5, v0, v2
	add	x28, x25, x11
	add	x30, x25, x12
	trn2.4s	v0, v0, v2
	ldp	q6, q2, [x28, #-48]
	ldp	q16, q17, [x30, #-48]
	trn1.4s	v18, v6, v16
	trn2.4s	v6, v6, v16
	zip2.2d	v22, v5, v18
	str	q22, [sp, #560]                 ; 16-byte Folded Spill
	zip2.2d	v11, v0, v6
	trn1.4s	v16, v1, v3
	trn2.4s	v14, v1, v3
	mov.d	v5[1], v18[0]
	mov.16b	v19, v5
	str	q5, [sp, #448]                  ; 16-byte Folded Spill
	trn1.4s	v3, v2, v17
	trn2.4s	v2, v2, v17
	zip2.2d	v4, v16, v3
	str	q4, [sp, #656]                  ; 16-byte Folded Spill
	mov.d	v0[1], v6[0]
	mov.16b	v23, v0
	str	q0, [sp, #528]                  ; 16-byte Folded Spill
	zip2.2d	v0, v14, v2
	str	q0, [sp, #912]                  ; 16-byte Folded Spill
	ldp	q0, q5, [x25, #-16]
	mov.d	v16[1], v3[0]
	mov.16b	v30, v16
	stp	q11, q16, [sp, #608]            ; 32-byte Folded Spill
	ldp	q3, q6, [x27, #-16]
	trn1.4s	v16, v0, v3
	mov.d	v14[1], v2[0]
	str	q14, [sp, #480]                 ; 16-byte Folded Spill
	trn2.4s	v0, v0, v3
	ldp	q1, q2, [x28, #-16]
	ldp	q3, q17, [x30, #-16]
	trn1.4s	v18, v1, v3
	trn2.4s	v1, v1, v3
	zip2.2d	v4, v16, v18
	mov.d	v16[1], v18[0]
	zip2.2d	v3, v0, v1
	str	q3, [sp, #688]                  ; 16-byte Folded Spill
	mov.d	v0[1], v1[0]
	stp	q0, q16, [sp, #800]             ; 32-byte Folded Spill
	trn1.4s	v0, v5, v6
	trn2.4s	v1, v5, v6
	trn1.4s	v3, v2, v17
	trn2.4s	v2, v2, v17
	zip2.2d	v5, v0, v3
	stp	q5, q4, [sp, #848]              ; 32-byte Folded Spill
	mov.d	v0[1], v3[0]
	str	q0, [sp, #432]                  ; 16-byte Folded Spill
	zip2.2d	v0, v1, v2
	str	q0, [sp, #704]                  ; 16-byte Folded Spill
	mov.d	v1[1], v2[0]
	str	q1, [sp, #896]                  ; 16-byte Folded Spill
	add	x27, x25, x16
	add	x28, x25, x7
	ldp	q0, q1, [x27, #-48]
	ldp	q2, q3, [x28, #-48]
	trn1.4s	v5, v0, v2
	trn2.4s	v0, v0, v2
	add	x30, x25, x20
	add	x15, x25, x22
	ldp	q2, q6, [x30, #-48]
	ldp	q16, q17, [x15, #-48]
	trn1.4s	v18, v2, v16
	trn2.4s	v2, v2, v16
	mov.16b	v24, v28
	zip2.2d	v28, v5, v18
	str	q28, [sp, #544]                 ; 16-byte Folded Spill
	mov.d	v5[1], v18[0]
	mov.16b	v15, v7
	mov.16b	v7, v5
	str	q5, [sp, #416]                  ; 16-byte Folded Spill
	zip2.2d	v8, v0, v2
	mov.d	v0[1], v2[0]
	mov.16b	v9, v0
	str	q0, [sp, #512]                  ; 16-byte Folded Spill
	trn1.4s	v0, v1, v3
	trn2.4s	v12, v1, v3
	trn1.4s	v2, v6, v17
	trn2.4s	v3, v6, v17
	zip2.2d	v29, v0, v2
	str	q29, [sp, #496]                 ; 16-byte Folded Spill
	mov.d	v0[1], v2[0]
	mov.16b	v4, v20
	mov.16b	v20, v0
	stp	q0, q8, [sp, #576]              ; 32-byte Folded Spill
	zip2.2d	v0, v12, v3
	str	q0, [sp, #752]                  ; 16-byte Folded Spill
	mov.d	v12[1], v3[0]
	str	q12, [sp, #464]                 ; 16-byte Folded Spill
	ldp	q0, q1, [x27, #-16]
	ldp	q2, q3, [x28, #-16]
	trn1.4s	v5, v0, v2
	trn2.4s	v0, v0, v2
	ldp	q2, q6, [x30, #-16]
	ldp	q16, q17, [x15, #-16]
	trn1.4s	v18, v2, v16
	mov.16b	v10, v27
	zip2.2d	v27, v5, v18
	mov.d	v5[1], v18[0]
	str	q5, [sp, #736]                  ; 16-byte Folded Spill
	trn2.4s	v2, v2, v16
	zip2.2d	v5, v0, v2
	str	q5, [sp, #640]                  ; 16-byte Folded Spill
	mov.d	v0[1], v2[0]
	str	q0, [sp, #720]                  ; 16-byte Folded Spill
	trn1.4s	v0, v1, v3
	trn2.4s	v1, v1, v3
	trn1.4s	v2, v6, v17
	zip2.2d	v3, v0, v2
	stp	q3, q27, [sp, #768]             ; 32-byte Folded Spill
	mov.d	v0[1], v2[0]
	str	q0, [sp, #832]                  ; 16-byte Folded Spill
	trn2.4s	v0, v6, v17
	zip2.2d	v2, v1, v0
	str	q2, [sp, #672]                  ; 16-byte Folded Spill
	mov.d	v1[1], v0[0]
	str	q1, [sp, #880]                  ; 16-byte Folded Spill
	ldr	q0, [sp, #400]                  ; 16-byte Folded Reload
	add.4s	v0, v0, v10
	add.4s	v0, v0, v19
	rev32.8h	v1, v0
	ldr	q17, [sp, #160]                 ; 16-byte Folded Reload
	add.4s	v2, v1, v17
	eor.16b	v3, v2, v10
	shl.4s	v5, v3, #20
	sri.4s	v5, v3, #12
	add.4s	v3, v13, v25
	add.4s	v6, v3, v7
	rev32.8h	v16, v6
	add.4s	v18, v16, v17
	eor.16b	v3, v18, v25
	shl.4s	v19, v3, #20
	sri.4s	v19, v3, #12
	add.4s	v0, v0, v23
	add.4s	v17, v0, v5
	eor.16b	v0, v17, v1
	tbl.16b	v25, { v0 }, v21
	add.4s	v0, v2, v25
	str	q0, [sp, #288]                  ; 16-byte Folded Spill
	eor.16b	v0, v0, v5
	shl.4s	v1, v0, #25
	sri.4s	v1, v0, #7
	str	q1, [sp, #400]                  ; 16-byte Folded Spill
	ldr	q0, [sp, #336]                  ; 16-byte Folded Reload
	add.4s	v0, v0, v26
	add.4s	v0, v0, v22
	rev32.8h	v1, v0
	ldr	q23, [sp, #208]                 ; 16-byte Folded Reload
	add.4s	v2, v1, v23
	eor.16b	v5, v2, v26
	shl.4s	v22, v5, #20
	sri.4s	v22, v5, #12
	add.4s	v5, v6, v9
	add.4s	v21, v5, v19
	eor.16b	v5, v21, v16
	ldr	q3, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v27, { v5 }, v3
	add.4s	v3, v18, v27
	str	q3, [sp, #256]                  ; 16-byte Folded Spill
	eor.16b	v6, v3, v19
	shl.4s	v13, v6, #25
	sri.4s	v13, v6, #7
	add.4s	v6, v4, v31
	add.4s	v6, v6, v28
	rev32.8h	v16, v6
	add.4s	v19, v16, v23
	eor.16b	v18, v19, v31
	shl.4s	v23, v18, #20
	sri.4s	v23, v18, #12
	add.4s	v0, v0, v11
	add.4s	v18, v0, v22
	eor.16b	v0, v18, v1
	ldr	q1, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v28, { v0 }, v1
	add.4s	v0, v2, v28
	str	q0, [sp, #304]                  ; 16-byte Folded Spill
	eor.16b	v0, v0, v22
	shl.4s	v5, v0, #25
	sri.4s	v5, v0, #7
	add.4s	v0, v6, v8
	add.4s	v26, v0, v23
	eor.16b	v0, v26, v16
	ldr	q1, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v9, { v0 }, v1
	add.4s	v0, v19, v9
	str	q0, [sp, #336]                  ; 16-byte Folded Spill
	eor.16b	v0, v0, v23
	shl.4s	v16, v0, #25
	sri.4s	v16, v0, #7
	ldp	q0, q4, [sp, #368]              ; 32-byte Folded Reload
	add.4s	v0, v0, v4
	add.4s	v0, v0, v30
	movi.4s	v3, #64
	eor.16b	v2, v0, v3
	rev32.8h	v2, v2
	ldr	q1, [sp, #192]                  ; 16-byte Folded Reload
	add.4s	v6, v2, v1
	eor.16b	v19, v6, v4
	shl.4s	v22, v19, #20
	sri.4s	v22, v19, #12
	ldr	q4, [sp, #272]                  ; 16-byte Folded Reload
	add.4s	v4, v4, v24
	add.4s	v19, v4, v20
	eor.16b	v4, v19, v3
	rev32.8h	v30, v4
	add.4s	v10, v30, v1
	eor.16b	v4, v10, v24
	shl.4s	v8, v4, #20
	sri.4s	v8, v4, #12
	add.4s	v0, v0, v14
	add.4s	v24, v0, v22
	eor.16b	v0, v24, v2
	ldr	q1, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v0, { v0 }, v1
	str	q0, [sp, #368]                  ; 16-byte Folded Spill
	add.4s	v6, v6, v0
	eor.16b	v0, v6, v22
	shl.4s	v22, v0, #25
	sri.4s	v22, v0, #7
	subs	x26, x26, #1
	ccmp	x1, #0, #0, eq
	csel	w15, w13, wzr, eq
	cmp	x24, #0
	cinc	w15, w15, eq
	ldr	q0, [sp, #352]                  ; 16-byte Folded Reload
	add.4s	v0, v0, v15
	ldr	q1, [sp, #656]                  ; 16-byte Folded Reload
	add.4s	v0, v0, v1
	dup.4s	v2, w15
	eor.16b	v23, v0, v2
	rev32.8h	v11, v23
	ldr	q1, [sp, #176]                  ; 16-byte Folded Reload
	add.4s	v14, v11, v1
	eor.16b	v23, v14, v15
	shl.4s	v15, v23, #20
	sri.4s	v15, v23, #12
	ldr	q3, [sp, #320]                  ; 16-byte Folded Reload
	ldr	q4, [sp, #240]                  ; 16-byte Folded Reload
	add.4s	v7, v4, v3
	add.4s	v20, v7, v29
	eor.16b	v2, v20, v2
	rev32.8h	v2, v2
	add.4s	v1, v2, v1
	eor.16b	v7, v1, v3
	shl.4s	v31, v7, #20
	sri.4s	v31, v7, #12
	add.4s	v7, v19, v12
	add.4s	v23, v7, v8
	eor.16b	v7, v23, v30
	ldp	q4, q3, [sp, #912]              ; 32-byte Folded Reload
	tbl.16b	v3, { v7 }, v3
	str	q3, [sp, #272]                  ; 16-byte Folded Spill
	add.4s	v3, v10, v3
	eor.16b	v19, v3, v8
	shl.4s	v10, v19, #25
	sri.4s	v10, v19, #7
	add.4s	v0, v0, v4
	add.4s	v19, v0, v15
	eor.16b	v0, v19, v11
	ldr	q4, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v8, { v0 }, v4
	add.4s	v11, v14, v8
	eor.16b	v0, v11, v15
	shl.4s	v30, v0, #25
	sri.4s	v30, v0, #7
	ldr	q0, [sp, #752]                  ; 16-byte Folded Reload
	add.4s	v0, v20, v0
	add.4s	v12, v0, v31
	eor.16b	v0, v12, v2
	ldr	q2, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v14, { v0 }, v2
	add.4s	v4, v1, v14
	eor.16b	v1, v4, v31
	shl.4s	v2, v1, #25
	sri.4s	v2, v1, #7
	ldr	q0, [sp, #816]                  ; 16-byte Folded Reload
	add.4s	v1, v17, v0
	add.4s	v1, v1, v5
	eor.16b	v17, v1, v8
	rev32.8h	v8, v17
	add.4s	v15, v6, v8
	eor.16b	v5, v15, v5
	shl.4s	v0, v5, #20
	sri.4s	v0, v5, #12
	ldr	q5, [sp, #736]                  ; 16-byte Folded Reload
	add.4s	v5, v21, v5
	add.4s	v21, v5, v16
	eor.16b	v5, v21, v14
	rev32.8h	v14, v5
	add.4s	v17, v3, v14
	eor.16b	v3, v17, v16
	shl.4s	v6, v3, #20
	sri.4s	v6, v3, #12
	ldr	q3, [sp, #864]                  ; 16-byte Folded Reload
	add.4s	v3, v18, v3
	add.4s	v31, v3, v22
	eor.16b	v3, v31, v25
	rev32.8h	v16, v3
	add.4s	v25, v11, v16
	eor.16b	v3, v25, v22
	shl.4s	v18, v3, #20
	sri.4s	v18, v3, #12
	ldr	q3, [sp, #800]                  ; 16-byte Folded Reload
	add.4s	v1, v1, v3
	add.4s	v1, v1, v0
	str	q1, [sp, #224]                  ; 16-byte Folded Spill
	eor.16b	v1, v1, v8
	ldr	q3, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v1, { v1 }, v3
	str	q1, [sp, #384]                  ; 16-byte Folded Spill
	add.4s	v1, v15, v1
	str	q1, [sp, #320]                  ; 16-byte Folded Spill
	eor.16b	v0, v1, v0
	shl.4s	v7, v0, #25
	sri.4s	v7, v0, #7
	ldr	q0, [sp, #784]                  ; 16-byte Folded Reload
	add.4s	v0, v26, v0
	add.4s	v11, v0, v10
	eor.16b	v0, v11, v27
	rev32.8h	v22, v0
	add.4s	v26, v4, v22
	eor.16b	v0, v26, v10
	shl.4s	v5, v0, #20
	sri.4s	v5, v0, #12
	ldr	q0, [sp, #432]                  ; 16-byte Folded Reload
	add.4s	v0, v24, v0
	add.4s	v0, v0, v30
	eor.16b	v4, v0, v28
	rev32.8h	v4, v4
	ldr	q1, [sp, #288]                  ; 16-byte Folded Reload
	add.4s	v24, v1, v4
	eor.16b	v27, v24, v30
	shl.4s	v28, v27, #20
	sri.4s	v28, v27, #12
	ldr	q1, [sp, #720]                  ; 16-byte Folded Reload
	add.4s	v21, v21, v1
	add.4s	v30, v21, v6
	eor.16b	v27, v30, v14
	ldr	q1, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v1, { v27 }, v1
	str	q1, [sp, #352]                  ; 16-byte Folded Spill
	add.4s	v1, v17, v1
	str	q1, [sp, #288]                  ; 16-byte Folded Spill
	eor.16b	v17, v1, v6
	shl.4s	v21, v17, #25
	sri.4s	v21, v17, #7
	ldr	q1, [sp, #832]                  ; 16-byte Folded Reload
	add.4s	v17, v23, v1
	add.4s	v23, v17, v2
	eor.16b	v17, v23, v9
	rev32.8h	v27, v17
	ldr	q1, [sp, #256]                  ; 16-byte Folded Reload
	add.4s	v9, v1, v27
	eor.16b	v2, v9, v2
	shl.4s	v15, v2, #20
	sri.4s	v15, v2, #12
	ldr	q1, [sp, #896]                  ; 16-byte Folded Reload
	add.4s	v0, v0, v1
	add.4s	v10, v0, v28
	eor.16b	v0, v10, v4
	ldr	q1, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v20, { v0 }, v1
	add.4s	v14, v24, v20
	eor.16b	v0, v14, v28
	shl.4s	v28, v0, #25
	sri.4s	v28, v0, #7
	ldr	q0, [sp, #880]                  ; 16-byte Folded Reload
	add.4s	v0, v23, v0
	add.4s	v24, v0, v15
	eor.16b	v0, v24, v27
	ldr	q1, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v23, { v0 }, v1
	add.4s	v9, v9, v23
	eor.16b	v0, v9, v15
	shl.4s	v8, v0, #25
	sri.4s	v8, v0, #7
	ldr	q0, [sp, #848]                  ; 16-byte Folded Reload
	add.4s	v0, v0, v19
	ldr	q1, [sp, #400]                  ; 16-byte Folded Reload
	add.4s	v19, v1, v0
	ldr	q0, [sp, #368]                  ; 16-byte Folded Reload
	eor.16b	v0, v19, v0
	rev32.8h	v29, v0
	ldr	q0, [sp, #304]                  ; 16-byte Folded Reload
	add.4s	v15, v0, v29
	eor.16b	v0, v15, v1
	shl.4s	v1, v0, #20
	sri.4s	v1, v0, #12
	ldr	q0, [sp, #768]                  ; 16-byte Folded Reload
	add.4s	v0, v0, v12
	add.4s	v27, v13, v0
	ldr	q0, [sp, #272]                  ; 16-byte Folded Reload
	eor.16b	v0, v27, v0
	rev32.8h	v2, v0
	ldr	q0, [sp, #336]                  ; 16-byte Folded Reload
	add.4s	v3, v0, v2
	eor.16b	v17, v3, v13
	shl.4s	v0, v17, #20
	sri.4s	v0, v17, #12
	ldr	q4, [sp, #688]                  ; 16-byte Folded Reload
	add.4s	v17, v31, v4
	add.4s	v12, v17, v18
	eor.16b	v16, v12, v16
	ldr	q4, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v4, { v16 }, v4
	add.4s	v6, v25, v4
	str	q6, [sp, #272]                  ; 16-byte Folded Spill
	eor.16b	v17, v6, v18
	shl.4s	v16, v17, #25
	sri.4s	v16, v17, #7
	ldr	q6, [sp, #704]                  ; 16-byte Folded Reload
	add.4s	v17, v19, v6
	add.4s	v17, v17, v1
	eor.16b	v18, v17, v29
	ldr	q6, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v31, { v18 }, v6
	add.4s	v13, v15, v31
	eor.16b	v1, v13, v1
	shl.4s	v18, v1, #25
	sri.4s	v18, v1, #7
	ldr	q1, [sp, #672]                  ; 16-byte Folded Reload
	add.4s	v1, v27, v1
	add.4s	v1, v1, v0
	str	q1, [sp, #256]                  ; 16-byte Folded Spill
	eor.16b	v1, v1, v2
	ldr	q2, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v25, { v1 }, v2
	add.4s	v29, v3, v25
	eor.16b	v0, v29, v0
	shl.4s	v15, v0, #25
	sri.4s	v15, v0, #7
	ldr	q0, [sp, #640]                  ; 16-byte Folded Reload
	add.4s	v0, v11, v0
	add.4s	v11, v0, v5
	eor.16b	v0, v11, v22
	ldr	q1, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v3, { v0 }, v1
	add.4s	v0, v26, v3
	str	q0, [sp, #240]                  ; 16-byte Folded Spill
	eor.16b	v0, v0, v5
	shl.4s	v5, v0, #25
	sri.4s	v5, v0, #7
	ldr	q0, [sp, #560]                  ; 16-byte Folded Reload
	ldr	q1, [sp, #224]                  ; 16-byte Folded Reload
	add.4s	v0, v1, v0
	add.4s	v6, v0, v18
	eor.16b	v0, v6, v4
	rev32.8h	v2, v0
	add.4s	v14, v14, v2
	eor.16b	v4, v14, v18
	shl.4s	v22, v4, #20
	sri.4s	v22, v4, #12
	ldp	q1, q0, [sp, #592]              ; 32-byte Folded Reload
	add.4s	v4, v0, v12
	add.4s	v4, v7, v4
	eor.16b	v18, v4, v20
	rev32.8h	v18, v18
	add.4s	v20, v13, v18
	eor.16b	v7, v20, v7
	shl.4s	v26, v7, #20
	sri.4s	v26, v7, #12
	ldr	q0, [sp, #544]                  ; 16-byte Folded Reload
	add.4s	v7, v30, v0
	add.4s	v7, v7, v15
	eor.16b	v3, v7, v3
	rev32.8h	v3, v3
	add.4s	v30, v9, v3
	eor.16b	v9, v30, v15
	shl.4s	v0, v9, #20
	sri.4s	v0, v9, #12
	add.4s	v9, v1, v11
	add.4s	v11, v21, v9
	eor.16b	v23, v11, v23
	rev32.8h	v1, v23
	add.4s	v29, v29, v1
	eor.16b	v21, v29, v21
	shl.4s	v19, v21, #20
	sri.4s	v19, v21, #12
	ldr	q21, [sp, #864]                 ; 16-byte Folded Reload
	add.4s	v4, v4, v21
	add.4s	v15, v4, v26
	eor.16b	v4, v15, v18
	ldr	q18, [sp, #928]                 ; 16-byte Folded Reload
	tbl.16b	v4, { v4 }, v18
	str	q4, [sp, #336]                  ; 16-byte Folded Spill
	add.4s	v4, v20, v4
	str	q4, [sp, #400]                  ; 16-byte Folded Spill
	eor.16b	v4, v4, v26
	shl.4s	v23, v4, #25
	sri.4s	v23, v4, #7
	ldr	q4, [sp, #656]                  ; 16-byte Folded Reload
	add.4s	v4, v4, v6
	add.4s	v18, v22, v4
	eor.16b	v2, v18, v2
	ldr	q4, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v27, { v2 }, v4
	add.4s	v13, v14, v27
	eor.16b	v2, v13, v22
	shl.4s	v9, v2, #25
	sri.4s	v9, v2, #7
	ldr	q2, [sp, #784]                  ; 16-byte Folded Reload
	add.4s	v2, v11, v2
	add.4s	v14, v2, v19
	eor.16b	v1, v14, v1
	ldr	q2, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v1, { v1 }, v2
	str	q1, [sp, #304]                  ; 16-byte Folded Spill
	add.4s	v1, v29, v1
	str	q1, [sp, #368]                  ; 16-byte Folded Spill
	eor.16b	v1, v1, v19
	shl.4s	v26, v1, #25
	sri.4s	v26, v1, #7
	ldr	q1, [sp, #912]                  ; 16-byte Folded Reload
	add.4s	v1, v1, v10
	add.4s	v1, v16, v1
	eor.16b	v2, v1, v31
	rev32.8h	v2, v2
	ldr	q4, [sp, #320]                  ; 16-byte Folded Reload
	add.4s	v10, v4, v2
	eor.16b	v6, v10, v16
	shl.4s	v16, v6, #20
	sri.4s	v16, v6, #12
	ldr	q4, [sp, #496]                  ; 16-byte Folded Reload
	add.4s	v6, v4, v7
	add.4s	v31, v0, v6
	eor.16b	v3, v31, v3
	ldr	q4, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v21, { v3 }, v4
	add.4s	v12, v30, v21
	eor.16b	v0, v12, v0
	shl.4s	v29, v0, #25
	sri.4s	v29, v0, #7
	ldr	q0, [sp, #752]                  ; 16-byte Folded Reload
	add.4s	v0, v0, v24
	add.4s	v22, v5, v0
	eor.16b	v0, v22, v25
	rev32.8h	v24, v0
	ldr	q0, [sp, #288]                  ; 16-byte Folded Reload
	add.4s	v3, v0, v24
	eor.16b	v0, v3, v5
	shl.4s	v25, v0, #20
	sri.4s	v25, v0, #12
	ldr	q0, [sp, #624]                  ; 16-byte Folded Reload
	add.4s	v0, v0, v17
	add.4s	v5, v28, v0
	ldr	q0, [sp, #384]                  ; 16-byte Folded Reload
	eor.16b	v0, v5, v0
	rev32.8h	v7, v0
	ldr	q0, [sp, #272]                  ; 16-byte Folded Reload
	add.4s	v17, v0, v7
	eor.16b	v0, v17, v28
	shl.4s	v28, v0, #20
	sri.4s	v28, v0, #12
	ldr	q0, [sp, #448]                  ; 16-byte Folded Reload
	add.4s	v0, v1, v0
	add.4s	v20, v0, v16
	eor.16b	v0, v20, v2
	ldr	q1, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v0, { v0 }, v1
	str	q0, [sp, #288]                  ; 16-byte Folded Spill
	add.4s	v1, v10, v0
	eor.16b	v2, v1, v16
	shl.4s	v4, v2, #25
	sri.4s	v4, v2, #7
	ldr	q0, [sp, #576]                  ; 16-byte Folded Reload
	ldr	q2, [sp, #256]                  ; 16-byte Folded Reload
	add.4s	v2, v0, v2
	add.4s	v2, v8, v2
	ldr	q0, [sp, #352]                  ; 16-byte Folded Reload
	eor.16b	v16, v2, v0
	rev32.8h	v30, v16
	ldr	q0, [sp, #240]                  ; 16-byte Folded Reload
	add.4s	v10, v0, v30
	eor.16b	v16, v10, v8
	shl.4s	v8, v16, #20
	sri.4s	v8, v16, #12
	ldr	q0, [sp, #896]                  ; 16-byte Folded Reload
	add.4s	v5, v5, v0
	add.4s	v0, v5, v28
	str	q0, [sp, #352]                  ; 16-byte Folded Spill
	eor.16b	v5, v0, v7
	ldr	q0, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v16, { v5 }, v0
	add.4s	v7, v17, v16
	eor.16b	v5, v7, v28
	shl.4s	v28, v5, #25
	sri.4s	v28, v5, #7
	ldr	q0, [sp, #416]                  ; 16-byte Folded Reload
	add.4s	v5, v22, v0
	add.4s	v19, v5, v25
	eor.16b	v5, v19, v24
	ldr	q0, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v11, { v5 }, v0
	add.4s	v3, v3, v11
	eor.16b	v22, v3, v25
	shl.4s	v25, v22, #25
	sri.4s	v25, v22, #7
	ldr	q0, [sp, #880]                  ; 16-byte Folded Reload
	add.4s	v2, v2, v0
	add.4s	v24, v2, v8
	eor.16b	v2, v24, v30
	ldr	q0, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v2, { v2 }, v0
	add.4s	v6, v10, v2
	eor.16b	v22, v6, v8
	shl.4s	v30, v22, #25
	sri.4s	v30, v22, #7
	ldr	q0, [sp, #528]                  ; 16-byte Folded Reload
	add.4s	v18, v18, v0
	add.4s	v18, v18, v23
	eor.16b	v16, v18, v16
	rev32.8h	v16, v16
	add.4s	v8, v1, v16
	eor.16b	v1, v8, v23
	shl.4s	v0, v1, #20
	sri.4s	v0, v1, #12
	ldr	q1, [sp, #512]                  ; 16-byte Folded Reload
	add.4s	v1, v31, v1
	add.4s	v23, v1, v26
	eor.16b	v1, v23, v2
	rev32.8h	v10, v1
	add.4s	v5, v3, v10
	eor.16b	v1, v5, v26
	shl.4s	v3, v1, #20
	sri.4s	v3, v1, #12
	ldr	q26, [sp, #432]                 ; 16-byte Folded Reload
	add.4s	v1, v15, v26
	add.4s	v15, v1, v4
	eor.16b	v1, v15, v27
	rev32.8h	v17, v1
	add.4s	v22, v7, v17
	eor.16b	v4, v22, v4
	shl.4s	v2, v4, #20
	sri.4s	v2, v4, #12
	ldr	q1, [sp, #832]                  ; 16-byte Folded Reload
	add.4s	v4, v14, v1
	add.4s	v31, v4, v25
	eor.16b	v4, v31, v21
	rev32.8h	v27, v4
	add.4s	v21, v6, v27
	eor.16b	v4, v21, v25
	shl.4s	v14, v4, #20
	sri.4s	v14, v4, #12
	ldr	q1, [sp, #688]                  ; 16-byte Folded Reload
	add.4s	v4, v18, v1
	add.4s	v25, v4, v0
	eor.16b	v4, v25, v16
	ldr	q1, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v1, { v4 }, v1
	str	q1, [sp, #384]                  ; 16-byte Folded Spill
	add.4s	v1, v8, v1
	str	q1, [sp, #320]                  ; 16-byte Folded Spill
	eor.16b	v0, v1, v0
	shl.4s	v7, v0, #25
	sri.4s	v7, v0, #7
	ldr	q0, [sp, #800]                  ; 16-byte Folded Reload
	add.4s	v0, v20, v0
	add.4s	v0, v0, v28
	ldr	q1, [sp, #336]                  ; 16-byte Folded Reload
	eor.16b	v4, v0, v1
	rev32.8h	v4, v4
	add.4s	v6, v13, v4
	eor.16b	v16, v6, v28
	shl.4s	v18, v16, #20
	sri.4s	v18, v16, #12
	ldr	q1, [sp, #720]                  ; 16-byte Folded Reload
	add.4s	v16, v19, v1
	add.4s	v8, v16, v30
	ldr	q1, [sp, #304]                  ; 16-byte Folded Reload
	eor.16b	v16, v8, v1
	rev32.8h	v13, v16
	add.4s	v1, v12, v13
	eor.16b	v16, v1, v30
	shl.4s	v20, v16, #20
	sri.4s	v20, v16, #12
	ldr	q16, [sp, #640]                 ; 16-byte Folded Reload
	add.4s	v16, v23, v16
	add.4s	v12, v16, v3
	eor.16b	v16, v12, v10
	ldr	q19, [sp, #928]                 ; 16-byte Folded Reload
	tbl.16b	v16, { v16 }, v19
	str	q16, [sp, #336]                 ; 16-byte Folded Spill
	add.4s	v5, v5, v16
	str	q5, [sp, #304]                  ; 16-byte Folded Spill
	eor.16b	v3, v5, v3
	shl.4s	v23, v3, #25
	sri.4s	v23, v3, #7
	ldr	q3, [sp, #848]                  ; 16-byte Folded Reload
	add.4s	v0, v0, v3
	add.4s	v0, v0, v18
	str	q0, [sp, #224]                  ; 16-byte Folded Spill
	eor.16b	v0, v0, v4
	ldr	q3, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v16, { v0 }, v3
	add.4s	v19, v6, v16
	eor.16b	v0, v19, v18
	shl.4s	v28, v0, #25
	sri.4s	v28, v0, #7
	ldr	q0, [sp, #768]                  ; 16-byte Folded Reload
	add.4s	v0, v8, v0
	add.4s	v0, v0, v20
	str	q0, [sp, #240]                  ; 16-byte Folded Spill
	eor.16b	v0, v0, v13
	ldr	q3, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v30, { v0 }, v3
	add.4s	v18, v1, v30
	eor.16b	v0, v18, v20
	shl.4s	v10, v0, #25
	sri.4s	v10, v0, #7
	ldr	q0, [sp, #480]                  ; 16-byte Folded Reload
	add.4s	v0, v15, v0
	add.4s	v13, v0, v2
	eor.16b	v0, v13, v17
	ldr	q1, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v1, { v0 }, v1
	add.4s	v15, v22, v1
	eor.16b	v0, v15, v2
	shl.4s	v22, v0, #25
	sri.4s	v22, v0, #7
	ldr	q0, [sp, #704]                  ; 16-byte Folded Reload
	ldr	q2, [sp, #352]                  ; 16-byte Folded Reload
	add.4s	v0, v0, v2
	add.4s	v2, v9, v0
	ldr	q0, [sp, #288]                  ; 16-byte Folded Reload
	eor.16b	v0, v2, v0
	rev32.8h	v4, v0
	ldr	q0, [sp, #400]                  ; 16-byte Folded Reload
	add.4s	v17, v0, v4
	eor.16b	v0, v17, v9
	shl.4s	v8, v0, #20
	sri.4s	v8, v0, #12
	ldr	q0, [sp, #672]                  ; 16-byte Folded Reload
	add.4s	v0, v0, v24
	add.4s	v9, v29, v0
	eor.16b	v0, v9, v11
	rev32.8h	v11, v0
	ldr	q0, [sp, #368]                  ; 16-byte Folded Reload
	add.4s	v0, v0, v11
	eor.16b	v3, v0, v29
	shl.4s	v29, v3, #20
	sri.4s	v29, v3, #12
	ldr	q3, [sp, #464]                  ; 16-byte Folded Reload
	add.4s	v3, v31, v3
	add.4s	v6, v3, v14
	eor.16b	v3, v6, v27
	ldr	q5, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v3, { v3 }, v5
	add.4s	v5, v21, v3
	str	q5, [sp, #400]                  ; 16-byte Folded Spill
	eor.16b	v20, v5, v14
	shl.4s	v24, v20, #25
	sri.4s	v24, v20, #7
	ldr	q5, [sp, #816]                  ; 16-byte Folded Reload
	add.4s	v2, v2, v5
	add.4s	v27, v2, v8
	eor.16b	v2, v27, v4
	ldr	q4, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v31, { v2 }, v4
	add.4s	v17, v17, v31
	eor.16b	v2, v17, v8
	shl.4s	v14, v2, #25
	sri.4s	v14, v2, #7
	ldr	q2, [sp, #736]                  ; 16-byte Folded Reload
	add.4s	v2, v9, v2
	add.4s	v21, v2, v29
	eor.16b	v2, v21, v11
	ldr	q4, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v8, { v2 }, v4
	add.4s	v0, v0, v8
	eor.16b	v2, v0, v29
	shl.4s	v9, v2, #25
	sri.4s	v9, v2, #7
	ldr	q2, [sp, #608]                  ; 16-byte Folded Reload
	add.4s	v2, v25, v2
	add.4s	v20, v2, v14
	eor.16b	v1, v20, v1
	rev32.8h	v5, v1
	add.4s	v29, v19, v5
	eor.16b	v1, v29, v14
	shl.4s	v19, v1, #20
	sri.4s	v19, v1, #12
	ldr	q1, [sp, #864]                  ; 16-byte Folded Reload
	add.4s	v1, v1, v13
	add.4s	v1, v7, v1
	eor.16b	v16, v1, v16
	rev32.8h	v16, v16
	add.4s	v17, v17, v16
	eor.16b	v7, v17, v7
	shl.4s	v25, v7, #20
	sri.4s	v25, v7, #12
	ldr	q2, [sp, #784]                  ; 16-byte Folded Reload
	add.4s	v6, v2, v6
	add.4s	v7, v23, v6
	eor.16b	v6, v7, v30
	rev32.8h	v30, v6
	add.4s	v14, v0, v30
	eor.16b	v6, v14, v23
	shl.4s	v23, v6, #20
	sri.4s	v23, v6, #12
	ldr	q0, [sp, #592]                  ; 16-byte Folded Reload
	add.4s	v6, v12, v0
	add.4s	v11, v6, v9
	eor.16b	v3, v11, v3
	rev32.8h	v2, v3
	add.4s	v18, v18, v2
	eor.16b	v3, v18, v9
	shl.4s	v0, v3, #20
	sri.4s	v0, v3, #12
	add.4s	v1, v1, v26
	add.4s	v13, v1, v25
	eor.16b	v1, v13, v16
	ldr	q3, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v1, { v1 }, v3
	str	q1, [sp, #272]                  ; 16-byte Folded Spill
	add.4s	v1, v17, v1
	str	q1, [sp, #352]                  ; 16-byte Folded Spill
	eor.16b	v1, v1, v25
	shl.4s	v25, v1, #25
	sri.4s	v25, v1, #7
	ldr	q1, [sp, #832]                  ; 16-byte Folded Reload
	add.4s	v1, v7, v1
	add.4s	v12, v1, v23
	eor.16b	v1, v12, v30
	ldr	q3, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v1, { v1 }, v3
	str	q1, [sp, #288]                  ; 16-byte Folded Spill
	add.4s	v1, v14, v1
	str	q1, [sp, #368]                  ; 16-byte Folded Spill
	eor.16b	v3, v1, v23
	shl.4s	v4, v3, #25
	sri.4s	v4, v3, #7
	ldr	q1, [sp, #624]                  ; 16-byte Folded Reload
	add.4s	v3, v1, v20
	add.4s	v14, v19, v3
	eor.16b	v3, v14, v5
	ldr	q1, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v9, { v3 }, v1
	add.4s	v1, v29, v9
	str	q1, [sp, #256]                  ; 16-byte Folded Spill
	eor.16b	v3, v1, v19
	shl.4s	v23, v3, #25
	sri.4s	v23, v3, #7
	ldr	q1, [sp, #896]                  ; 16-byte Folded Reload
	ldr	q3, [sp, #224]                  ; 16-byte Folded Reload
	add.4s	v3, v1, v3
	add.4s	v16, v22, v3
	eor.16b	v3, v16, v31
	rev32.8h	v17, v3
	ldr	q1, [sp, #320]                  ; 16-byte Folded Reload
	add.4s	v19, v1, v17
	eor.16b	v3, v19, v22
	shl.4s	v30, v3, #20
	sri.4s	v30, v3, #12
	ldr	q1, [sp, #880]                  ; 16-byte Folded Reload
	ldr	q3, [sp, #240]                  ; 16-byte Folded Reload
	add.4s	v3, v1, v3
	add.4s	v26, v24, v3
	eor.16b	v3, v26, v8
	rev32.8h	v31, v3
	ldr	q1, [sp, #304]                  ; 16-byte Folded Reload
	add.4s	v8, v1, v31
	eor.16b	v3, v8, v24
	shl.4s	v24, v3, #20
	sri.4s	v24, v3, #12
	ldr	q1, [sp, #576]                  ; 16-byte Folded Reload
	add.4s	v3, v1, v11
	add.4s	v5, v0, v3
	eor.16b	v2, v5, v2
	ldr	q1, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v7, { v2 }, v1
	add.4s	v29, v18, v7
	eor.16b	v0, v29, v0
	shl.4s	v11, v0, #25
	sri.4s	v11, v0, #7
	ldr	q0, [sp, #912]                  ; 16-byte Folded Reload
	add.4s	v0, v0, v27
	add.4s	v0, v28, v0
	ldr	q1, [sp, #384]                  ; 16-byte Folded Reload
	eor.16b	v2, v0, v1
	rev32.8h	v2, v2
	add.4s	v18, v15, v2
	eor.16b	v6, v18, v28
	shl.4s	v20, v6, #20
	sri.4s	v20, v6, #12
	ldr	q1, [sp, #752]                  ; 16-byte Folded Reload
	add.4s	v6, v1, v21
	add.4s	v28, v10, v6
	ldr	q1, [sp, #336]                  ; 16-byte Folded Reload
	eor.16b	v6, v28, v1
	rev32.8h	v15, v6
	ldr	q1, [sp, #400]                  ; 16-byte Folded Reload
	add.4s	v1, v1, v15
	eor.16b	v6, v1, v10
	shl.4s	v10, v6, #20
	sri.4s	v10, v6, #12
	ldr	q3, [sp, #560]                  ; 16-byte Folded Reload
	add.4s	v6, v16, v3
	add.4s	v22, v6, v30
	eor.16b	v6, v22, v17
	ldr	q3, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v6, { v6 }, v3
	add.4s	v3, v19, v6
	eor.16b	v16, v3, v30
	shl.4s	v21, v16, #25
	sri.4s	v21, v16, #7
	ldr	q16, [sp, #848]                 ; 16-byte Folded Reload
	add.4s	v0, v0, v16
	add.4s	v17, v0, v20
	eor.16b	v0, v17, v2
	ldr	q2, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v0, { v0 }, v2
	add.4s	v27, v18, v0
	eor.16b	v2, v27, v20
	shl.4s	v16, v2, #25
	sri.4s	v16, v2, #7
	ldr	q2, [sp, #768]                  ; 16-byte Folded Reload
	add.4s	v2, v28, v2
	add.4s	v2, v2, v10
	str	q2, [sp, #320]                  ; 16-byte Folded Spill
	eor.16b	v2, v2, v15
	ldr	q18, [sp, #928]                 ; 16-byte Folded Reload
	tbl.16b	v2, { v2 }, v18
	add.4s	v28, v1, v2
	eor.16b	v1, v28, v10
	shl.4s	v30, v1, #25
	sri.4s	v30, v1, #7
	ldr	q1, [sp, #544]                  ; 16-byte Folded Reload
	add.4s	v1, v26, v1
	add.4s	v20, v1, v24
	eor.16b	v1, v20, v31
	ldr	q18, [sp, #928]                 ; 16-byte Folded Reload
	tbl.16b	v18, { v1 }, v18
	add.4s	v1, v8, v18
	eor.16b	v24, v1, v24
	shl.4s	v31, v24, #25
	sri.4s	v31, v24, #7
	ldr	q19, [sp, #656]                 ; 16-byte Folded Reload
	add.4s	v24, v14, v19
	add.4s	v24, v24, v25
	eor.16b	v0, v24, v0
	rev32.8h	v0, v0
	add.4s	v3, v3, v0
	eor.16b	v25, v3, v25
	shl.4s	v26, v25, #20
	sri.4s	v26, v25, #12
	ldr	q19, [sp, #496]                 ; 16-byte Folded Reload
	add.4s	v5, v5, v19
	add.4s	v5, v5, v4
	eor.16b	v2, v5, v2
	rev32.8h	v25, v2
	add.4s	v14, v1, v25
	eor.16b	v1, v14, v4
	shl.4s	v4, v1, #20
	sri.4s	v4, v1, #12
	ldr	q1, [sp, #480]                  ; 16-byte Folded Reload
	add.4s	v1, v24, v1
	add.4s	v10, v1, v26
	eor.16b	v0, v10, v0
	ldr	q1, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v0, { v0 }, v1
	str	q0, [sp, #400]                  ; 16-byte Folded Spill
	add.4s	v0, v3, v0
	str	q0, [sp, #336]                  ; 16-byte Folded Spill
	eor.16b	v0, v0, v26
	shl.4s	v24, v0, #25
	sri.4s	v24, v0, #7
	ldr	q0, [sp, #800]                  ; 16-byte Folded Reload
	add.4s	v0, v13, v0
	add.4s	v2, v0, v21
	eor.16b	v0, v2, v9
	rev32.8h	v15, v0
	add.4s	v1, v27, v15
	eor.16b	v3, v1, v21
	shl.4s	v0, v3, #20
	sri.4s	v0, v3, #12
	ldr	q3, [sp, #720]                  ; 16-byte Folded Reload
	add.4s	v3, v12, v3
	add.4s	v26, v3, v31
	eor.16b	v3, v26, v7
	rev32.8h	v27, v3
	add.4s	v7, v28, v27
	eor.16b	v3, v7, v31
	shl.4s	v8, v3, #20
	sri.4s	v8, v3, #12
	ldr	q3, [sp, #464]                  ; 16-byte Folded Reload
	add.4s	v3, v5, v3
	add.4s	v5, v3, v4
	eor.16b	v3, v5, v25
	ldr	q19, [sp, #928]                 ; 16-byte Folded Reload
	tbl.16b	v3, { v3 }, v19
	str	q3, [sp, #384]                  ; 16-byte Folded Spill
	add.4s	v3, v14, v3
	str	q3, [sp, #304]                  ; 16-byte Folded Spill
	eor.16b	v3, v3, v4
	shl.4s	v19, v3, #25
	sri.4s	v19, v3, #7
	ldr	q3, [sp, #688]                  ; 16-byte Folded Reload
	add.4s	v3, v22, v3
	add.4s	v3, v3, v16
	ldr	q4, [sp, #272]                  ; 16-byte Folded Reload
	eor.16b	v21, v3, v4
	rev32.8h	v21, v21
	ldr	q4, [sp, #256]                  ; 16-byte Folded Reload
	add.4s	v22, v4, v21
	eor.16b	v16, v22, v16
	shl.4s	v25, v16, #20
	sri.4s	v25, v16, #12
	ldr	q4, [sp, #640]                  ; 16-byte Folded Reload
	add.4s	v16, v20, v4
	add.4s	v28, v16, v30
	ldr	q4, [sp, #288]                  ; 16-byte Folded Reload
	eor.16b	v16, v28, v4
	rev32.8h	v9, v16
	add.4s	v29, v29, v9
	eor.16b	v16, v29, v30
	shl.4s	v30, v16, #20
	sri.4s	v30, v16, #12
	ldr	q4, [sp, #704]                  ; 16-byte Folded Reload
	add.4s	v3, v3, v4
	add.4s	v14, v3, v25
	eor.16b	v3, v14, v21
	ldr	q4, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v12, { v3 }, v4
	add.4s	v16, v22, v12
	eor.16b	v3, v16, v25
	shl.4s	v20, v3, #25
	sri.4s	v20, v3, #7
	ldr	q3, [sp, #672]                  ; 16-byte Folded Reload
	add.4s	v3, v28, v3
	add.4s	v28, v3, v30
	eor.16b	v3, v28, v9
	ldr	q4, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v13, { v3 }, v4
	add.4s	v29, v29, v13
	eor.16b	v3, v29, v30
	shl.4s	v22, v3, #25
	sri.4s	v22, v3, #7
	ldr	q3, [sp, #816]                  ; 16-byte Folded Reload
	add.4s	v3, v3, v17
	add.4s	v17, v23, v3
	eor.16b	v3, v17, v6
	rev32.8h	v6, v3
	ldr	q3, [sp, #352]                  ; 16-byte Folded Reload
	add.4s	v25, v3, v6
	eor.16b	v3, v25, v23
	shl.4s	v23, v3, #20
	sri.4s	v23, v3, #12
	ldr	q3, [sp, #448]                  ; 16-byte Folded Reload
	add.4s	v2, v2, v3
	add.4s	v4, v2, v0
	eor.16b	v2, v4, v15
	ldr	q3, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v15, { v2 }, v3
	add.4s	v31, v1, v15
	eor.16b	v0, v31, v0
	shl.4s	v3, v0, #25
	sri.4s	v3, v0, #7
	ldr	q0, [sp, #736]                  ; 16-byte Folded Reload
	ldr	q1, [sp, #320]                  ; 16-byte Folded Reload
	add.4s	v0, v0, v1
	add.4s	v2, v11, v0
	eor.16b	v1, v2, v18
	rev32.8h	v1, v1
	ldr	q0, [sp, #368]                  ; 16-byte Folded Reload
	add.4s	v30, v0, v1
	eor.16b	v18, v30, v11
	shl.4s	v0, v18, #20
	sri.4s	v0, v18, #12
	ldr	q18, [sp, #528]                 ; 16-byte Folded Reload
	add.4s	v17, v17, v18
	add.4s	v9, v17, v23
	eor.16b	v6, v9, v6
	ldr	q17, [sp, #928]                 ; 16-byte Folded Reload
	tbl.16b	v11, { v6 }, v17
	add.4s	v18, v25, v11
	eor.16b	v6, v18, v23
	shl.4s	v23, v6, #25
	sri.4s	v23, v6, #7
	ldr	q6, [sp, #416]                  ; 16-byte Folded Reload
	add.4s	v6, v26, v6
	add.4s	v6, v6, v8
	eor.16b	v17, v6, v27
	ldr	q21, [sp, #928]                 ; 16-byte Folded Reload
	tbl.16b	v25, { v17 }, v21
	add.4s	v7, v7, v25
	str	q7, [sp, #288]                  ; 16-byte Folded Spill
	eor.16b	v7, v7, v8
	shl.4s	v26, v7, #25
	sri.4s	v26, v7, #7
	ldr	q7, [sp, #512]                  ; 16-byte Folded Reload
	add.4s	v2, v2, v7
	add.4s	v17, v2, v0
	eor.16b	v1, v17, v1
	ldr	q2, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v8, { v1 }, v2
	add.4s	v2, v30, v8
	eor.16b	v0, v2, v0
	shl.4s	v27, v0, #25
	sri.4s	v27, v0, #7
	ldr	q0, [sp, #864]                  ; 16-byte Folded Reload
	add.4s	v0, v10, v0
	add.4s	v30, v0, v23
	eor.16b	v0, v30, v15
	rev32.8h	v10, v0
	add.4s	v16, v16, v10
	eor.16b	v0, v16, v23
	shl.4s	v23, v0, #20
	sri.4s	v23, v0, #12
	ldr	q0, [sp, #784]                  ; 16-byte Folded Reload
	add.4s	v0, v5, v0
	add.4s	v5, v0, v27
	eor.16b	v0, v5, v25
	rev32.8h	v7, v0
	add.4s	v1, v29, v7
	eor.16b	v25, v1, v27
	shl.4s	v0, v25, #20
	sri.4s	v0, v25, #12
	ldr	q21, [sp, #432]                 ; 16-byte Folded Reload
	add.4s	v4, v21, v4
	add.4s	v4, v24, v4
	eor.16b	v25, v4, v12
	rev32.8h	v27, v25
	add.4s	v18, v18, v27
	eor.16b	v24, v18, v24
	shl.4s	v15, v24, #20
	sri.4s	v15, v24, #12
	ldr	q21, [sp, #832]                 ; 16-byte Folded Reload
	add.4s	v6, v21, v6
	add.4s	v25, v19, v6
	eor.16b	v6, v25, v13
	rev32.8h	v13, v6
	add.4s	v2, v2, v13
	eor.16b	v6, v2, v19
	shl.4s	v19, v6, #20
	sri.4s	v19, v6, #12
	ldr	q6, [sp, #912]                  ; 16-byte Folded Reload
	add.4s	v6, v6, v30
	add.4s	v21, v23, v6
	eor.16b	v24, v21, v10
	ldr	q6, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v30, { v24 }, v6
	add.4s	v6, v16, v30
	str	q6, [sp, #352]                  ; 16-byte Folded Spill
	eor.16b	v16, v6, v23
	shl.4s	v29, v16, #25
	sri.4s	v29, v16, #7
	ldr	q6, [sp, #800]                  ; 16-byte Folded Reload
	add.4s	v4, v4, v6
	add.4s	v24, v4, v15
	eor.16b	v4, v24, v27
	ldr	q6, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v10, { v4 }, v6
	add.4s	v4, v18, v10
	str	q4, [sp, #320]                  ; 16-byte Folded Spill
	eor.16b	v4, v4, v15
	shl.4s	v16, v4, #25
	sri.4s	v16, v4, #7
	ldr	q4, [sp, #720]                  ; 16-byte Folded Reload
	add.4s	v4, v25, v4
	add.4s	v27, v4, v19
	eor.16b	v4, v27, v13
	ldr	q6, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v13, { v4 }, v6
	add.4s	v2, v2, v13
	str	q2, [sp, #368]                  ; 16-byte Folded Spill
	eor.16b	v2, v2, v19
	shl.4s	v15, v2, #25
	sri.4s	v15, v2, #7
	ldr	q2, [sp, #752]                  ; 16-byte Folded Reload
	add.4s	v2, v2, v5
	add.4s	v6, v0, v2
	eor.16b	v2, v6, v7
	ldr	q4, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v23, { v2 }, v4
	add.4s	v12, v1, v23
	eor.16b	v0, v12, v0
	shl.4s	v18, v0, #25
	sri.4s	v18, v0, #7
	ldr	q0, [sp, #848]                  ; 16-byte Folded Reload
	add.4s	v0, v0, v14
	add.4s	v0, v3, v0
	eor.16b	v1, v0, v11
	rev32.8h	v1, v1
	ldr	q2, [sp, #336]                  ; 16-byte Folded Reload
	add.4s	v2, v2, v1
	eor.16b	v3, v2, v3
	shl.4s	v19, v3, #20
	sri.4s	v19, v3, #12
	ldr	q3, [sp, #768]                  ; 16-byte Folded Reload
	add.4s	v3, v3, v28
	add.4s	v4, v26, v3
	eor.16b	v7, v4, v8
	rev32.8h	v25, v7
	ldr	q3, [sp, #304]                  ; 16-byte Folded Reload
	add.4s	v28, v3, v25
	eor.16b	v7, v28, v26
	shl.4s	v8, v7, #20
	sri.4s	v8, v7, #12
	ldr	q3, [sp, #608]                  ; 16-byte Folded Reload
	add.4s	v0, v0, v3
	add.4s	v7, v0, v19
	eor.16b	v0, v7, v1
	ldr	q1, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v11, { v0 }, v1
	add.4s	v5, v2, v11
	eor.16b	v1, v5, v19
	shl.4s	v26, v1, #25
	sri.4s	v26, v1, #7
	ldr	q0, [sp, #896]                  ; 16-byte Folded Reload
	add.4s	v1, v0, v9
	add.4s	v1, v20, v1
	ldr	q0, [sp, #400]                  ; 16-byte Folded Reload
	eor.16b	v2, v1, v0
	rev32.8h	v2, v2
	add.4s	v31, v31, v2
	eor.16b	v19, v31, v20
	shl.4s	v14, v19, #20
	sri.4s	v14, v19, #12
	ldr	q0, [sp, #880]                  ; 16-byte Folded Reload
	add.4s	v17, v0, v17
	add.4s	v20, v22, v17
	ldr	q0, [sp, #384]                  ; 16-byte Folded Reload
	eor.16b	v17, v20, v0
	rev32.8h	v0, v17
	ldr	q3, [sp, #288]                  ; 16-byte Folded Reload
	add.4s	v3, v3, v0
	eor.16b	v17, v3, v22
	shl.4s	v22, v17, #20
	sri.4s	v22, v17, #12
	ldr	q17, [sp, #592]                 ; 16-byte Folded Reload
	add.4s	v4, v4, v17
	add.4s	v17, v4, v8
	eor.16b	v4, v17, v25
	ldr	q19, [sp, #928]                 ; 16-byte Folded Reload
	tbl.16b	v25, { v4 }, v19
	add.4s	v4, v28, v25
	eor.16b	v19, v4, v8
	shl.4s	v9, v19, #25
	sri.4s	v9, v19, #7
	ldr	q19, [sp, #704]                 ; 16-byte Folded Reload
	add.4s	v1, v1, v19
	add.4s	v19, v1, v14
	eor.16b	v1, v19, v2
	ldr	q2, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v28, { v1 }, v2
	add.4s	v8, v31, v28
	eor.16b	v1, v8, v14
	shl.4s	v2, v1, #25
	sri.4s	v2, v1, #7
	ldr	q1, [sp, #672]                  ; 16-byte Folded Reload
	add.4s	v1, v20, v1
	add.4s	v20, v1, v22
	eor.16b	v0, v20, v0
	ldr	q1, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v0, { v0 }, v1
	add.4s	v3, v3, v0
	eor.16b	v22, v3, v22
	shl.4s	v1, v22, #25
	sri.4s	v1, v22, #7
	ldr	q22, [sp, #624]                 ; 16-byte Folded Reload
	add.4s	v21, v21, v22
	add.4s	v22, v21, v16
	eor.16b	v21, v22, v28
	rev32.8h	v28, v21
	add.4s	v5, v5, v28
	eor.16b	v16, v5, v16
	shl.4s	v14, v16, #20
	sri.4s	v14, v16, #12
	ldr	q16, [sp, #576]                 ; 16-byte Folded Reload
	add.4s	v6, v6, v16
	add.4s	v31, v6, v15
	eor.16b	v0, v31, v0
	rev32.8h	v6, v0
	add.4s	v4, v4, v6
	eor.16b	v16, v4, v15
	shl.4s	v0, v16, #20
	sri.4s	v0, v16, #12
	ldr	q16, [sp, #688]                 ; 16-byte Folded Reload
	add.4s	v16, v24, v16
	add.4s	v16, v16, v26
	eor.16b	v21, v16, v30
	rev32.8h	v21, v21
	add.4s	v15, v8, v21
	eor.16b	v24, v15, v26
	shl.4s	v8, v24, #20
	sri.4s	v8, v24, #12
	ldr	q24, [sp, #448]                 ; 16-byte Folded Reload
	add.4s	v22, v22, v24
	add.4s	v22, v22, v14
	eor.16b	v24, v22, v28
	ldr	q26, [sp, #928]                 ; 16-byte Folded Reload
	tbl.16b	v24, { v24 }, v26
	str	q24, [sp, #400]                 ; 16-byte Folded Spill
	add.4s	v5, v5, v24
	str	q5, [sp, #336]                  ; 16-byte Folded Spill
	eor.16b	v5, v5, v14
	shl.4s	v24, v5, #25
	sri.4s	v24, v5, #7
	ldr	q5, [sp, #640]                  ; 16-byte Folded Reload
	add.4s	v5, v27, v5
	add.4s	v28, v5, v9
	eor.16b	v5, v28, v23
	rev32.8h	v30, v5
	add.4s	v26, v3, v30
	eor.16b	v3, v26, v9
	shl.4s	v9, v3, #20
	sri.4s	v9, v3, #12
	ldr	q3, [sp, #480]                  ; 16-byte Folded Reload
	add.4s	v3, v7, v3
	add.4s	v7, v3, v2
	eor.16b	v3, v7, v10
	rev32.8h	v23, v3
	ldr	q3, [sp, #352]                  ; 16-byte Folded Reload
	add.4s	v27, v3, v23
	eor.16b	v2, v27, v2
	shl.4s	v14, v2, #20
	sri.4s	v14, v2, #12
	ldr	q2, [sp, #416]                  ; 16-byte Folded Reload
	add.4s	v2, v31, v2
	add.4s	v10, v2, v0
	eor.16b	v2, v10, v6
	ldr	q3, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v2, { v2 }, v3
	str	q2, [sp, #352]                  ; 16-byte Folded Spill
	add.4s	v2, v4, v2
	str	q2, [sp, #272]                  ; 16-byte Folded Spill
	eor.16b	v0, v2, v0
	shl.4s	v5, v0, #25
	sri.4s	v5, v0, #7
	ldr	q0, [sp, #464]                  ; 16-byte Folded Reload
	add.4s	v0, v17, v0
	add.4s	v0, v0, v1
	eor.16b	v2, v0, v13
	rev32.8h	v4, v2
	add.4s	v13, v12, v4
	eor.16b	v1, v13, v1
	shl.4s	v31, v1, #20
	sri.4s	v31, v1, #12
	ldr	q1, [sp, #816]                  ; 16-byte Folded Reload
	add.4s	v1, v7, v1
	add.4s	v1, v1, v14
	str	q1, [sp, #224]                  ; 16-byte Folded Spill
	eor.16b	v1, v1, v23
	ldr	q2, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v17, { v1 }, v2
	add.4s	v3, v27, v17
	eor.16b	v6, v3, v14
	shl.4s	v12, v6, #25
	sri.4s	v12, v6, #7
	ldr	q1, [sp, #736]                  ; 16-byte Folded Reload
	add.4s	v0, v0, v1
	add.4s	v0, v0, v31
	str	q0, [sp, #240]                  ; 16-byte Folded Spill
	eor.16b	v0, v0, v4
	ldr	q1, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v23, { v0 }, v1
	add.4s	v13, v13, v23
	eor.16b	v0, v13, v31
	shl.4s	v6, v0, #25
	sri.4s	v6, v0, #7
	ldr	q0, [sp, #528]                  ; 16-byte Folded Reload
	add.4s	v0, v0, v19
	add.4s	v7, v29, v0
	eor.16b	v0, v7, v11
	rev32.8h	v19, v0
	ldr	q0, [sp, #320]                  ; 16-byte Folded Reload
	add.4s	v14, v0, v19
	eor.16b	v0, v14, v29
	shl.4s	v29, v0, #20
	sri.4s	v29, v0, #12
	ldr	q0, [sp, #512]                  ; 16-byte Folded Reload
	add.4s	v0, v0, v20
	add.4s	v0, v18, v0
	eor.16b	v20, v0, v25
	rev32.8h	v1, v20
	ldr	q2, [sp, #368]                  ; 16-byte Folded Reload
	add.4s	v2, v2, v1
	eor.16b	v18, v2, v18
	shl.4s	v11, v18, #20
	sri.4s	v11, v18, #12
	ldr	q4, [sp, #560]                  ; 16-byte Folded Reload
	add.4s	v16, v16, v4
	add.4s	v18, v16, v8
	eor.16b	v16, v18, v21
	ldr	q4, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v21, { v16 }, v4
	add.4s	v4, v15, v21
	str	q4, [sp, #320]                  ; 16-byte Folded Spill
	eor.16b	v16, v4, v8
	shl.4s	v25, v16, #25
	sri.4s	v25, v16, #7
	ldr	q4, [sp, #656]                  ; 16-byte Folded Reload
	add.4s	v7, v7, v4
	add.4s	v20, v7, v29
	eor.16b	v7, v20, v19
	ldr	q4, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v27, { v7 }, v4
	add.4s	v8, v14, v27
	eor.16b	v7, v8, v29
	shl.4s	v15, v7, #25
	sri.4s	v15, v7, #7
	ldr	q4, [sp, #496]                  ; 16-byte Folded Reload
	add.4s	v0, v0, v4
	add.4s	v31, v0, v11
	eor.16b	v0, v31, v1
	ldr	q1, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v7, { v0 }, v1
	add.4s	v29, v2, v7
	eor.16b	v1, v29, v11
	shl.4s	v14, v1, #25
	sri.4s	v14, v1, #7
	ldr	q0, [sp, #544]                  ; 16-byte Folded Reload
	add.4s	v1, v28, v0
	add.4s	v28, v1, v9
	eor.16b	v1, v28, v30
	ldr	q0, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v2, { v1 }, v0
	add.4s	v19, v26, v2
	eor.16b	v1, v19, v9
	shl.4s	v30, v1, #25
	sri.4s	v30, v1, #7
	ldr	q0, [sp, #432]                  ; 16-byte Folded Reload
	add.4s	v1, v22, v0
	add.4s	v9, v1, v15
	eor.16b	v1, v9, v21
	rev32.8h	v21, v1
	add.4s	v4, v3, v21
	eor.16b	v3, v4, v15
	shl.4s	v22, v3, #20
	sri.4s	v22, v3, #12
	ldr	q0, [sp, #800]                  ; 16-byte Folded Reload
	add.4s	v3, v0, v18
	add.4s	v3, v24, v3
	eor.16b	v17, v3, v17
	rev32.8h	v17, v17
	add.4s	v26, v8, v17
	eor.16b	v18, v26, v24
	shl.4s	v24, v18, #20
	sri.4s	v24, v18, #12
	ldr	q0, [sp, #832]                  ; 16-byte Folded Reload
	add.4s	v18, v10, v0
	add.4s	v10, v18, v14
	eor.16b	v2, v10, v2
	rev32.8h	v2, v2
	add.4s	v1, v13, v2
	eor.16b	v18, v1, v14
	shl.4s	v16, v18, #20
	sri.4s	v16, v18, #12
	ldr	q0, [sp, #720]                  ; 16-byte Folded Reload
	add.4s	v18, v0, v28
	add.4s	v28, v5, v18
	eor.16b	v18, v28, v23
	rev32.8h	v15, v18
	add.4s	v29, v29, v15
	eor.16b	v5, v29, v5
	shl.4s	v0, v5, #20
	sri.4s	v0, v5, #12
	ldr	q5, [sp, #688]                  ; 16-byte Folded Reload
	add.4s	v3, v3, v5
	add.4s	v13, v3, v24
	eor.16b	v3, v13, v17
	ldr	q5, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v3, { v3 }, v5
	str	q3, [sp, #304]                  ; 16-byte Folded Spill
	add.4s	v3, v26, v3
	str	q3, [sp, #384]                  ; 16-byte Folded Spill
	eor.16b	v3, v3, v24
	shl.4s	v23, v3, #25
	sri.4s	v23, v3, #7
	ldr	q3, [sp, #896]                  ; 16-byte Folded Reload
	add.4s	v3, v3, v9
	add.4s	v8, v22, v3
	eor.16b	v3, v8, v21
	ldr	q5, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v21, { v3 }, v5
	add.4s	v3, v4, v21
	str	q3, [sp, #256]                  ; 16-byte Folded Spill
	eor.16b	v3, v3, v22
	shl.4s	v9, v3, #25
	sri.4s	v9, v3, #7
	ldr	q3, [sp, #640]                  ; 16-byte Folded Reload
	add.4s	v3, v28, v3
	add.4s	v14, v3, v0
	eor.16b	v3, v14, v15
	ldr	q4, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v3, { v3 }, v4
	str	q3, [sp, #288]                  ; 16-byte Folded Spill
	add.4s	v3, v29, v3
	str	q3, [sp, #368]                  ; 16-byte Folded Spill
	eor.16b	v0, v3, v0
	shl.4s	v26, v0, #25
	sri.4s	v26, v0, #7
	ldr	q0, [sp, #704]                  ; 16-byte Folded Reload
	ldr	q3, [sp, #224]                  ; 16-byte Folded Reload
	add.4s	v0, v0, v3
	add.4s	v0, v25, v0
	eor.16b	v3, v0, v27
	rev32.8h	v4, v3
	ldr	q3, [sp, #336]                  ; 16-byte Folded Reload
	add.4s	v5, v3, v4
	eor.16b	v3, v5, v25
	shl.4s	v25, v3, #20
	sri.4s	v25, v3, #12
	ldr	q3, [sp, #880]                  ; 16-byte Folded Reload
	add.4s	v3, v3, v10
	add.4s	v27, v16, v3
	eor.16b	v2, v27, v2
	ldr	q3, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v18, { v2 }, v3
	add.4s	v15, v1, v18
	eor.16b	v1, v15, v16
	shl.4s	v17, v1, #25
	sri.4s	v17, v1, #7
	ldr	q1, [sp, #672]                  ; 16-byte Folded Reload
	ldr	q2, [sp, #240]                  ; 16-byte Folded Reload
	add.4s	v1, v1, v2
	add.4s	v16, v30, v1
	eor.16b	v1, v16, v7
	rev32.8h	v24, v1
	ldr	q1, [sp, #272]                  ; 16-byte Folded Reload
	add.4s	v3, v1, v24
	eor.16b	v7, v3, v30
	shl.4s	v29, v7, #20
	sri.4s	v29, v7, #12
	ldr	q1, [sp, #848]                  ; 16-byte Folded Reload
	add.4s	v7, v1, v20
	add.4s	v7, v12, v7
	ldr	q1, [sp, #400]                  ; 16-byte Folded Reload
	eor.16b	v20, v7, v1
	rev32.8h	v30, v20
	ldr	q1, [sp, #320]                  ; 16-byte Folded Reload
	add.4s	v10, v1, v30
	eor.16b	v20, v10, v12
	shl.4s	v12, v20, #20
	sri.4s	v12, v20, #12
	ldr	q1, [sp, #864]                  ; 16-byte Folded Reload
	add.4s	v0, v0, v1
	add.4s	v20, v0, v25
	eor.16b	v0, v20, v4
	ldr	q1, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v0, { v0 }, v1
	str	q0, [sp, #336]                  ; 16-byte Folded Spill
	add.4s	v2, v5, v0
	eor.16b	v4, v2, v25
	shl.4s	v1, v4, #25
	sri.4s	v1, v4, #7
	ldr	q0, [sp, #768]                  ; 16-byte Folded Reload
	add.4s	v4, v0, v31
	add.4s	v31, v6, v4
	ldr	q0, [sp, #352]                  ; 16-byte Folded Reload
	eor.16b	v4, v31, v0
	rev32.8h	v4, v4
	add.4s	v19, v19, v4
	eor.16b	v5, v19, v6
	shl.4s	v0, v5, #20
	sri.4s	v0, v5, #12
	ldr	q5, [sp, #816]                  ; 16-byte Folded Reload
	add.4s	v5, v7, v5
	add.4s	v11, v5, v12
	eor.16b	v5, v11, v30
	ldr	q6, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v30, { v5 }, v6
	add.4s	v10, v10, v30
	eor.16b	v5, v10, v12
	shl.4s	v25, v5, #25
	sri.4s	v25, v5, #7
	ldr	q5, [sp, #784]                  ; 16-byte Folded Reload
	add.4s	v5, v16, v5
	add.4s	v16, v5, v29
	eor.16b	v5, v16, v24
	ldr	q6, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v5, { v5 }, v6
	str	q5, [sp, #224]                  ; 16-byte Folded Spill
	add.4s	v3, v3, v5
	eor.16b	v5, v3, v29
	shl.4s	v7, v5, #25
	sri.4s	v7, v5, #7
	ldr	q5, [sp, #736]                  ; 16-byte Folded Reload
	add.4s	v5, v31, v5
	add.4s	v22, v5, v0
	eor.16b	v4, v22, v4
	ldr	q5, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v4, { v4 }, v5
	add.4s	v24, v19, v4
	eor.16b	v0, v24, v0
	shl.4s	v31, v0, #25
	sri.4s	v31, v0, #7
	ldr	q0, [sp, #912]                  ; 16-byte Folded Reload
	add.4s	v0, v8, v0
	add.4s	v5, v0, v23
	eor.16b	v0, v5, v30
	rev32.8h	v30, v0
	add.4s	v2, v2, v30
	eor.16b	v0, v2, v23
	shl.4s	v23, v0, #20
	sri.4s	v23, v0, #12
	ldr	q0, [sp, #752]                  ; 16-byte Folded Reload
	add.4s	v0, v27, v0
	add.4s	v29, v0, v26
	eor.16b	v0, v29, v4
	rev32.8h	v12, v0
	add.4s	v6, v3, v12
	eor.16b	v0, v6, v26
	shl.4s	v26, v0, #20
	sri.4s	v26, v0, #12
	ldr	q0, [sp, #480]                  ; 16-byte Folded Reload
	add.4s	v0, v13, v0
	add.4s	v27, v0, v1
	eor.16b	v0, v27, v21
	rev32.8h	v21, v0
	add.4s	v19, v10, v21
	eor.16b	v1, v19, v1
	shl.4s	v3, v1, #20
	sri.4s	v3, v1, #12
	ldr	q0, [sp, #464]                  ; 16-byte Folded Reload
	add.4s	v1, v14, v0
	add.4s	v8, v1, v7
	eor.16b	v1, v8, v18
	rev32.8h	v10, v1
	add.4s	v24, v24, v10
	eor.16b	v4, v24, v7
	shl.4s	v14, v4, #20
	sri.4s	v14, v4, #12
	ldr	q0, [sp, #560]                  ; 16-byte Folded Reload
	add.4s	v4, v5, v0
	add.4s	v28, v4, v23
	eor.16b	v4, v28, v30
	ldr	q0, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v0, { v4 }, v0
	str	q0, [sp, #400]                  ; 16-byte Folded Spill
	add.4s	v0, v2, v0
	str	q0, [sp, #320]                  ; 16-byte Folded Spill
	eor.16b	v2, v0, v23
	shl.4s	v7, v2, #25
	sri.4s	v7, v2, #7
	ldr	q0, [sp, #448]                  ; 16-byte Folded Reload
	add.4s	v2, v20, v0
	add.4s	v2, v2, v25
	ldr	q0, [sp, #304]                  ; 16-byte Folded Reload
	eor.16b	v4, v2, v0
	rev32.8h	v5, v4
	ldr	q0, [sp, #256]                  ; 16-byte Folded Reload
	add.4s	v18, v0, v5
	eor.16b	v4, v18, v25
	shl.4s	v25, v4, #20
	sri.4s	v25, v4, #12
	ldr	q0, [sp, #416]                  ; 16-byte Folded Reload
	add.4s	v4, v16, v0
	add.4s	v30, v4, v31
	ldr	q0, [sp, #288]                  ; 16-byte Folded Reload
	eor.16b	v4, v30, v0
	rev32.8h	v13, v4
	add.4s	v0, v15, v13
	eor.16b	v4, v0, v31
	shl.4s	v15, v4, #20
	sri.4s	v15, v4, #12
	ldr	q1, [sp, #544]                  ; 16-byte Folded Reload
	add.4s	v4, v29, v1
	add.4s	v29, v4, v26
	eor.16b	v4, v29, v12
	ldr	q1, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v1, { v4 }, v1
	str	q1, [sp, #352]                  ; 16-byte Folded Spill
	add.4s	v1, v6, v1
	str	q1, [sp, #240]                  ; 16-byte Folded Spill
	eor.16b	v4, v1, v26
	shl.4s	v23, v4, #25
	sri.4s	v23, v4, #7
	ldr	q1, [sp, #528]                  ; 16-byte Folded Reload
	add.4s	v2, v2, v1
	add.4s	v4, v2, v25
	eor.16b	v2, v4, v5
	ldr	q1, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v16, { v2 }, v1
	add.4s	v20, v18, v16
	eor.16b	v2, v20, v25
	shl.4s	v12, v2, #25
	sri.4s	v12, v2, #7
	ldr	q1, [sp, #512]                  ; 16-byte Folded Reload
	add.4s	v2, v30, v1
	add.4s	v18, v2, v15
	eor.16b	v2, v18, v13
	ldr	q1, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v31, { v2 }, v1
	add.4s	v26, v0, v31
	eor.16b	v0, v26, v15
	shl.4s	v13, v0, #25
	sri.4s	v13, v0, #7
	ldr	q0, [sp, #608]                  ; 16-byte Folded Reload
	add.4s	v0, v27, v0
	add.4s	v27, v0, v3
	eor.16b	v0, v27, v21
	ldr	q1, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v5, { v0 }, v1
	add.4s	v0, v19, v5
	str	q0, [sp, #272]                  ; 16-byte Folded Spill
	eor.16b	v0, v0, v3
	shl.4s	v21, v0, #25
	sri.4s	v21, v0, #7
	ldr	q0, [sp, #656]                  ; 16-byte Folded Reload
	add.4s	v0, v0, v11
	add.4s	v3, v9, v0
	ldr	q0, [sp, #336]                  ; 16-byte Folded Reload
	eor.16b	v0, v3, v0
	rev32.8h	v30, v0
	ldr	q0, [sp, #384]                  ; 16-byte Folded Reload
	add.4s	v11, v0, v30
	eor.16b	v0, v11, v9
	shl.4s	v9, v0, #20
	sri.4s	v9, v0, #12
	ldr	q0, [sp, #496]                  ; 16-byte Folded Reload
	add.4s	v0, v0, v22
	add.4s	v22, v17, v0
	ldr	q0, [sp, #224]                  ; 16-byte Folded Reload
	eor.16b	v0, v22, v0
	rev32.8h	v19, v0
	ldr	q0, [sp, #368]                  ; 16-byte Folded Reload
	add.4s	v1, v0, v19
	eor.16b	v2, v1, v17
	shl.4s	v0, v2, #20
	sri.4s	v0, v2, #12
	ldr	q2, [sp, #592]                  ; 16-byte Folded Reload
	add.4s	v2, v8, v2
	add.4s	v2, v2, v14
	eor.16b	v6, v2, v10
	ldr	q17, [sp, #928]                 ; 16-byte Folded Reload
	tbl.16b	v17, { v6 }, v17
	add.4s	v15, v24, v17
	eor.16b	v24, v15, v14
	shl.4s	v25, v24, #25
	sri.4s	v25, v24, #7
	ldr	q6, [sp, #624]                  ; 16-byte Folded Reload
	add.4s	v3, v3, v6
	add.4s	v6, v3, v9
	eor.16b	v24, v6, v30
	ldr	q3, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v30, { v24 }, v3
	add.4s	v24, v11, v30
	eor.16b	v8, v24, v9
	shl.4s	v11, v8, #25
	sri.4s	v11, v8, #7
	ldr	q3, [sp, #576]                  ; 16-byte Folded Reload
	add.4s	v22, v22, v3
	add.4s	v9, v22, v0
	eor.16b	v19, v9, v19
	ldr	q3, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v8, { v19 }, v3
	add.4s	v19, v1, v8
	eor.16b	v0, v19, v0
	shl.4s	v10, v0, #25
	sri.4s	v10, v0, #7
	ldr	q0, [sp, #800]                  ; 16-byte Folded Reload
	add.4s	v0, v28, v0
	add.4s	v14, v0, v11
	eor.16b	v0, v14, v5
	rev32.8h	v5, v0
	add.4s	v22, v20, v5
	eor.16b	v0, v22, v11
	shl.4s	v20, v0, #20
	sri.4s	v20, v0, #12
	ldr	q0, [sp, #688]                  ; 16-byte Folded Reload
	add.4s	v0, v0, v27
	add.4s	v0, v7, v0
	eor.16b	v16, v0, v16
	rev32.8h	v16, v16
	add.4s	v24, v24, v16
	eor.16b	v7, v24, v7
	shl.4s	v28, v7, #20
	sri.4s	v28, v7, #12
	ldr	q1, [sp, #640]                  ; 16-byte Folded Reload
	add.4s	v2, v1, v2
	add.4s	v2, v23, v2
	eor.16b	v7, v2, v31
	rev32.8h	v11, v7
	add.4s	v19, v19, v11
	eor.16b	v7, v19, v23
	shl.4s	v23, v7, #20
	sri.4s	v23, v7, #12
	ldr	q1, [sp, #720]                  ; 16-byte Folded Reload
	add.4s	v7, v29, v1
	add.4s	v29, v7, v10
	eor.16b	v7, v29, v17
	rev32.8h	v1, v7
	add.4s	v3, v26, v1
	eor.16b	v7, v3, v10
	shl.4s	v17, v7, #20
	sri.4s	v17, v7, #12
	ldr	q7, [sp, #480]                  ; 16-byte Folded Reload
	add.4s	v0, v0, v7
	add.4s	v0, v0, v28
	str	q0, [sp, #384]                  ; 16-byte Folded Spill
	eor.16b	v0, v0, v16
	ldr	q7, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v0, { v0 }, v7
	str	q0, [sp, #288]                  ; 16-byte Folded Spill
	add.4s	v0, v24, v0
	str	q0, [sp, #336]                  ; 16-byte Folded Spill
	eor.16b	v0, v0, v28
	shl.4s	v26, v0, #25
	sri.4s	v26, v0, #7
	ldr	q0, [sp, #464]                  ; 16-byte Folded Reload
	add.4s	v0, v2, v0
	add.4s	v31, v0, v23
	eor.16b	v0, v31, v11
	ldr	q2, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v0, { v0 }, v2
	str	q0, [sp, #304]                  ; 16-byte Folded Spill
	add.4s	v0, v19, v0
	str	q0, [sp, #368]                  ; 16-byte Folded Spill
	eor.16b	v0, v0, v23
	shl.4s	v28, v0, #25
	sri.4s	v28, v0, #7
	ldr	q0, [sp, #848]                  ; 16-byte Folded Reload
	add.4s	v0, v0, v14
	add.4s	v16, v20, v0
	eor.16b	v0, v16, v5
	ldr	q2, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v24, { v0 }, v2
	add.4s	v0, v22, v24
	str	q0, [sp, #256]                  ; 16-byte Folded Spill
	eor.16b	v0, v0, v20
	shl.4s	v27, v0, #25
	sri.4s	v27, v0, #7
	ldr	q0, [sp, #816]                  ; 16-byte Folded Reload
	add.4s	v0, v0, v4
	add.4s	v19, v21, v0
	eor.16b	v0, v19, v30
	rev32.8h	v20, v0
	ldr	q0, [sp, #320]                  ; 16-byte Folded Reload
	add.4s	v22, v0, v20
	eor.16b	v0, v22, v21
	shl.4s	v14, v0, #20
	sri.4s	v14, v0, #12
	ldr	q0, [sp, #736]                  ; 16-byte Folded Reload
	add.4s	v0, v0, v18
	add.4s	v21, v25, v0
	eor.16b	v0, v21, v8
	rev32.8h	v23, v0
	ldr	q0, [sp, #240]                  ; 16-byte Folded Reload
	add.4s	v18, v0, v23
	eor.16b	v0, v18, v25
	shl.4s	v30, v0, #20
	sri.4s	v30, v0, #12
	ldr	q0, [sp, #768]                  ; 16-byte Folded Reload
	add.4s	v0, v0, v29
	add.4s	v2, v17, v0
	eor.16b	v1, v2, v1
	ldr	q0, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v5, { v1 }, v0
	add.4s	v25, v3, v5
	eor.16b	v1, v25, v17
	shl.4s	v11, v1, #25
	sri.4s	v11, v1, #7
	ldr	q0, [sp, #704]                  ; 16-byte Folded Reload
	add.4s	v1, v0, v6
	add.4s	v1, v12, v1
	ldr	q0, [sp, #400]                  ; 16-byte Folded Reload
	eor.16b	v3, v1, v0
	rev32.8h	v3, v3
	ldr	q0, [sp, #272]                  ; 16-byte Folded Reload
	add.4s	v29, v0, v3
	eor.16b	v6, v29, v12
	shl.4s	v8, v6, #20
	sri.4s	v8, v6, #12
	ldr	q0, [sp, #672]                  ; 16-byte Folded Reload
	add.4s	v6, v0, v9
	add.4s	v9, v13, v6
	ldr	q0, [sp, #352]                  ; 16-byte Folded Reload
	eor.16b	v6, v9, v0
	rev32.8h	v12, v6
	add.4s	v15, v15, v12
	eor.16b	v6, v15, v13
	shl.4s	v0, v6, #20
	sri.4s	v0, v6, #12
	ldr	q4, [sp, #432]                  ; 16-byte Folded Reload
	add.4s	v6, v19, v4
	add.4s	v19, v6, v14
	eor.16b	v6, v19, v20
	ldr	q4, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v10, { v6 }, v4
	add.4s	v22, v22, v10
	eor.16b	v20, v22, v14
	shl.4s	v6, v20, #25
	sri.4s	v6, v20, #7
	ldr	q4, [sp, #528]                  ; 16-byte Folded Reload
	add.4s	v1, v1, v4
	add.4s	v17, v1, v8
	eor.16b	v3, v17, v3
	ldr	q1, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v3, { v3 }, v1
	add.4s	v29, v29, v3
	eor.16b	v20, v29, v8
	shl.4s	v8, v20, #25
	sri.4s	v8, v20, #7
	ldr	q1, [sp, #512]                  ; 16-byte Folded Reload
	add.4s	v20, v9, v1
	add.4s	v20, v20, v0
	eor.16b	v9, v20, v12
	ldr	q1, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v9, { v9 }, v1
	add.4s	v13, v15, v9
	eor.16b	v0, v13, v0
	shl.4s	v12, v0, #25
	sri.4s	v12, v0, #7
	ldr	q0, [sp, #832]                  ; 16-byte Folded Reload
	add.4s	v0, v21, v0
	add.4s	v14, v0, v30
	eor.16b	v0, v14, v23
	ldr	q1, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v23, { v0 }, v1
	add.4s	v0, v18, v23
	eor.16b	v18, v0, v30
	shl.4s	v1, v18, #25
	sri.4s	v1, v18, #7
	ldp	q4, q7, [sp, #880]              ; 32-byte Folded Reload
	add.4s	v16, v16, v7
	add.4s	v16, v16, v26
	eor.16b	v3, v16, v3
	rev32.8h	v3, v3
	add.4s	v18, v22, v3
	eor.16b	v21, v18, v26
	shl.4s	v22, v21, #20
	sri.4s	v22, v21, #12
	add.4s	v2, v2, v4
	add.4s	v2, v2, v28
	eor.16b	v21, v2, v9
	rev32.8h	v4, v21
	add.4s	v30, v0, v4
	eor.16b	v0, v30, v28
	shl.4s	v9, v0, #20
	sri.4s	v9, v0, #12
	ldr	q0, [sp, #608]                  ; 16-byte Folded Reload
	add.4s	v0, v16, v0
	add.4s	v21, v0, v22
	eor.16b	v0, v21, v3
	ldr	q3, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v0, { v0 }, v3
	str	q0, [sp, #400]                  ; 16-byte Folded Spill
	add.4s	v0, v18, v0
	str	q0, [sp, #352]                  ; 16-byte Folded Spill
	eor.16b	v0, v0, v22
	shl.4s	v7, v0, #25
	sri.4s	v7, v0, #7
	ldr	q0, [sp, #448]                  ; 16-byte Folded Reload
	ldr	q3, [sp, #384]                  ; 16-byte Folded Reload
	add.4s	v0, v3, v0
	add.4s	v28, v0, v6
	eor.16b	v0, v28, v24
	rev32.8h	v15, v0
	add.4s	v29, v29, v15
	eor.16b	v6, v29, v6
	shl.4s	v0, v6, #20
	sri.4s	v0, v6, #12
	ldr	q18, [sp, #416]                 ; 16-byte Folded Reload
	add.4s	v6, v31, v18
	add.4s	v16, v6, v1
	eor.16b	v5, v16, v5
	rev32.8h	v22, v5
	add.4s	v6, v13, v22
	eor.16b	v1, v6, v1
	shl.4s	v31, v1, #20
	sri.4s	v31, v1, #12
	ldr	q1, [sp, #592]                  ; 16-byte Folded Reload
	add.4s	v1, v2, v1
	add.4s	v26, v1, v9
	eor.16b	v1, v26, v4
	ldr	q2, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v1, { v1 }, v2
	str	q1, [sp, #384]                  ; 16-byte Folded Spill
	add.4s	v1, v30, v1
	str	q1, [sp, #320]                  ; 16-byte Folded Spill
	eor.16b	v1, v1, v9
	shl.4s	v13, v1, #25
	sri.4s	v13, v1, #7
	ldr	q1, [sp, #560]                  ; 16-byte Folded Reload
	add.4s	v1, v19, v1
	add.4s	v1, v1, v8
	ldr	q2, [sp, #288]                  ; 16-byte Folded Reload
	eor.16b	v2, v1, v2
	rev32.8h	v2, v2
	ldr	q3, [sp, #256]                  ; 16-byte Folded Reload
	add.4s	v5, v3, v2
	eor.16b	v19, v5, v8
	shl.4s	v24, v19, #20
	sri.4s	v24, v19, #12
	ldr	q3, [sp, #544]                  ; 16-byte Folded Reload
	add.4s	v19, v14, v3
	add.4s	v19, v19, v12
	ldr	q3, [sp, #304]                  ; 16-byte Folded Reload
	eor.16b	v30, v19, v3
	rev32.8h	v30, v30
	add.4s	v9, v25, v30
	eor.16b	v25, v9, v12
	shl.4s	v12, v25, #20
	sri.4s	v12, v25, #12
	ldr	q3, [sp, #656]                  ; 16-byte Folded Reload
	add.4s	v1, v1, v3
	add.4s	v14, v1, v24
	eor.16b	v1, v14, v2
	ldr	q2, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v8, { v1 }, v2
	add.4s	v5, v5, v8
	eor.16b	v1, v5, v24
	shl.4s	v24, v1, #25
	sri.4s	v24, v1, #7
	ldr	q1, [sp, #496]                  ; 16-byte Folded Reload
	add.4s	v1, v19, v1
	add.4s	v19, v1, v12
	eor.16b	v1, v19, v30
	ldr	q2, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v25, { v1 }, v2
	add.4s	v4, v9, v25
	eor.16b	v1, v4, v12
	shl.4s	v12, v1, #25
	sri.4s	v12, v1, #7
	ldr	q1, [sp, #624]                  ; 16-byte Folded Reload
	add.4s	v1, v1, v17
	add.4s	v17, v27, v1
	eor.16b	v1, v17, v10
	rev32.8h	v30, v1
	ldr	q1, [sp, #336]                  ; 16-byte Folded Reload
	add.4s	v9, v1, v30
	eor.16b	v1, v9, v27
	shl.4s	v27, v1, #20
	sri.4s	v27, v1, #12
	ldr	q1, [sp, #864]                  ; 16-byte Folded Reload
	add.4s	v1, v28, v1
	add.4s	v2, v1, v0
	eor.16b	v28, v2, v15
	ldr	q1, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v15, { v28 }, v1
	add.4s	v10, v29, v15
	eor.16b	v28, v10, v0
	shl.4s	v3, v28, #25
	sri.4s	v3, v28, #7
	ldr	q0, [sp, #576]                  ; 16-byte Folded Reload
	add.4s	v20, v0, v20
	add.4s	v20, v11, v20
	eor.16b	v23, v20, v23
	rev32.8h	v29, v23
	ldr	q0, [sp, #368]                  ; 16-byte Folded Reload
	add.4s	v1, v0, v29
	eor.16b	v23, v1, v11
	shl.4s	v0, v23, #20
	sri.4s	v0, v23, #12
	ldr	q23, [sp, #912]                 ; 16-byte Folded Reload
	add.4s	v17, v17, v23
	add.4s	v28, v17, v27
	eor.16b	v17, v28, v30
	ldr	q23, [sp, #928]                 ; 16-byte Folded Reload
	tbl.16b	v11, { v17 }, v23
	add.4s	v23, v9, v11
	eor.16b	v27, v23, v27
	shl.4s	v17, v27, #25
	sri.4s	v17, v27, #7
	ldr	q27, [sp, #784]                 ; 16-byte Folded Reload
	add.4s	v16, v16, v27
	add.4s	v30, v16, v31
	eor.16b	v16, v30, v22
	ldr	q22, [sp, #928]                 ; 16-byte Folded Reload
	tbl.16b	v27, { v16 }, v22
	add.4s	v6, v6, v27
	str	q6, [sp, #368]                  ; 16-byte Folded Spill
	eor.16b	v16, v6, v31
	shl.4s	v31, v16, #25
	sri.4s	v31, v16, #7
	ldr	q6, [sp, #752]                  ; 16-byte Folded Reload
	add.4s	v16, v20, v6
	add.4s	v9, v16, v0
	eor.16b	v16, v9, v29
	ldr	q6, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v16, { v16 }, v6
	add.4s	v29, v1, v16
	eor.16b	v0, v29, v0
	shl.4s	v22, v0, #25
	sri.4s	v22, v0, #7
	ldp	q0, q6, [sp, #688]              ; 32-byte Folded Reload
	add.4s	v0, v21, v0
	ldr	q1, [sp, #640]                  ; 16-byte Folded Reload
	add.4s	v1, v26, v1
	add.4s	v0, v0, v17
	eor.16b	v21, v0, v15
	add.4s	v20, v6, v0
	ldr	q0, [sp, #480]                  ; 16-byte Folded Reload
	add.4s	v0, v0, v2
	ldr	q2, [sp, #464]                  ; 16-byte Folded Reload
	add.4s	v2, v2, v30
	add.4s	v1, v1, v22
	eor.16b	v27, v1, v27
	ldr	q6, [sp, #672]                  ; 16-byte Folded Reload
	add.4s	v26, v6, v1
	add.4s	v0, v7, v0
	eor.16b	v1, v0, v8
	rev32.8h	v1, v1
	add.4s	v23, v23, v1
	eor.16b	v7, v23, v7
	shl.4s	v30, v7, #20
	sri.4s	v30, v7, #12
	rev32.8h	v7, v21
	add.4s	v5, v5, v7
	eor.16b	v17, v5, v17
	shl.4s	v15, v17, #20
	sri.4s	v15, v17, #12
	add.4s	v2, v13, v2
	eor.16b	v17, v2, v25
	rev32.8h	v17, v17
	add.4s	v29, v29, v17
	eor.16b	v21, v29, v13
	shl.4s	v8, v21, #20
	sri.4s	v8, v21, #12
	rev32.8h	v27, v27
	add.4s	v4, v4, v27
	eor.16b	v21, v4, v22
	shl.4s	v13, v21, #20
	sri.4s	v13, v21, #12
	ldr	q6, [sp, #448]                  ; 16-byte Folded Reload
	add.4s	v0, v0, v6
	add.4s	v2, v2, v18
	add.4s	v21, v0, v30
	eor.16b	v0, v21, v1
	ldr	q1, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v0, { v0 }, v1
	str	q0, [sp, #672]                  ; 16-byte Folded Spill
	add.4s	v0, v23, v0
	str	q0, [sp, #688]                  ; 16-byte Folded Spill
	eor.16b	v0, v0, v30
	shl.4s	v23, v0, #25
	sri.4s	v23, v0, #7
	add.4s	v22, v2, v8
	eor.16b	v0, v22, v17
	ldr	q1, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v17, { v0 }, v1
	add.4s	v0, v29, v17
	str	q0, [sp, #704]                  ; 16-byte Folded Spill
	eor.16b	v0, v0, v8
	shl.4s	v29, v0, #25
	sri.4s	v29, v0, #7
	ldr	q0, [sp, #528]                  ; 16-byte Folded Reload
	add.4s	v0, v0, v14
	add.4s	v8, v15, v20
	eor.16b	v1, v8, v7
	ldr	q2, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v30, { v1 }, v2
	add.4s	v20, v5, v30
	eor.16b	v1, v20, v15
	shl.4s	v25, v1, #25
	sri.4s	v25, v1, #7
	ldr	q1, [sp, #512]                  ; 16-byte Folded Reload
	add.4s	v1, v1, v19
	add.4s	v7, v3, v0
	eor.16b	v0, v7, v11
	rev32.8h	v2, v0
	ldr	q0, [sp, #352]                  ; 16-byte Folded Reload
	add.4s	v18, v0, v2
	eor.16b	v0, v18, v3
	shl.4s	v15, v0, #20
	sri.4s	v15, v0, #12
	add.4s	v1, v31, v1
	eor.16b	v0, v1, v16
	rev32.8h	v5, v0
	ldr	q0, [sp, #320]                  ; 16-byte Folded Reload
	add.4s	v16, v0, v5
	eor.16b	v3, v16, v31
	shl.4s	v31, v3, #20
	sri.4s	v31, v3, #12
	ldr	q0, [sp, #800]                  ; 16-byte Folded Reload
	add.4s	v7, v7, v0
	ldr	q0, [sp, #720]                  ; 16-byte Folded Reload
	add.4s	v11, v1, v0
	add.4s	v3, v13, v26
	eor.16b	v1, v3, v27
	ldr	q0, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v19, { v1 }, v0
	add.4s	v4, v4, v19
	eor.16b	v26, v4, v13
	shl.4s	v6, v26, #25
	sri.4s	v6, v26, #7
	ldr	q0, [sp, #816]                  ; 16-byte Folded Reload
	add.4s	v26, v0, v28
	ldr	q0, [sp, #736]                  ; 16-byte Folded Reload
	add.4s	v27, v0, v9
	add.4s	v26, v24, v26
	ldp	q0, q1, [sp, #384]              ; 32-byte Folded Reload
	eor.16b	v28, v26, v1
	rev32.8h	v9, v28
	add.4s	v10, v10, v9
	eor.16b	v24, v10, v24
	shl.4s	v13, v24, #20
	sri.4s	v13, v24, #12
	add.4s	v27, v12, v27
	eor.16b	v24, v27, v0
	rev32.8h	v0, v24
	ldr	q1, [sp, #368]                  ; 16-byte Folded Reload
	add.4s	v1, v1, v0
	eor.16b	v24, v1, v12
	shl.4s	v12, v24, #20
	sri.4s	v12, v24, #12
	ldr	q24, [sp, #656]                 ; 16-byte Folded Reload
	add.4s	v26, v26, v24
	add.4s	v24, v7, v15
	eor.16b	v2, v24, v2
	ldr	q7, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v2, { v2 }, v7
	str	q2, [sp, #816]                  ; 16-byte Folded Spill
	add.4s	v14, v18, v2
	eor.16b	v2, v14, v15
	shl.4s	v28, v2, #25
	sri.4s	v28, v2, #7
	ldr	q2, [sp, #496]                  ; 16-byte Folded Reload
	add.4s	v2, v27, v2
	add.4s	v7, v26, v13
	eor.16b	v18, v7, v9
	ldr	q26, [sp, #928]                 ; 16-byte Folded Reload
	tbl.16b	v9, { v18 }, v26
	add.4s	v10, v10, v9
	eor.16b	v18, v10, v13
	shl.4s	v26, v18, #25
	sri.4s	v26, v18, #7
	add.4s	v18, v2, v12
	eor.16b	v0, v18, v0
	ldr	q2, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v0, { v0 }, v2
	add.4s	v1, v1, v0
	eor.16b	v2, v1, v12
	shl.4s	v27, v2, #25
	sri.4s	v27, v2, #7
	ldr	q2, [sp, #848]                  ; 16-byte Folded Reload
	add.4s	v2, v8, v2
	ldr	q8, [sp, #768]                  ; 16-byte Folded Reload
	add.4s	v3, v3, v8
	add.4s	v2, v2, v23
	eor.16b	v8, v2, v9
	ldr	q9, [sp, #864]                  ; 16-byte Folded Reload
	add.4s	v13, v2, v9
	add.4s	v2, v3, v29
	eor.16b	v15, v2, v0
	ldr	q0, [sp, #784]                  ; 16-byte Folded Reload
	add.4s	v9, v2, v0
	add.4s	v11, v11, v31
	eor.16b	v2, v11, v5
	ldr	q0, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v2, { v2 }, v0
	add.4s	v3, v16, v2
	eor.16b	v5, v3, v31
	shl.4s	v16, v5, #25
	sri.4s	v16, v5, #7
	ldr	q0, [sp, #560]                  ; 16-byte Folded Reload
	add.4s	v5, v21, v0
	rev32.8h	v12, v8
	add.4s	v21, v14, v12
	eor.16b	v23, v21, v23
	shl.4s	v0, v23, #20
	sri.4s	v0, v23, #12
	ldr	q23, [sp, #544]                 ; 16-byte Folded Reload
	add.4s	v22, v22, v23
	rev32.8h	v15, v15
	add.4s	v14, v3, v15
	eor.16b	v3, v14, v29
	shl.4s	v23, v3, #20
	sri.4s	v23, v3, #12
	add.4s	v3, v5, v28
	eor.16b	v5, v3, v30
	rev32.8h	v30, v5
	add.4s	v31, v10, v30
	eor.16b	v5, v31, v28
	shl.4s	v8, v5, #20
	sri.4s	v8, v5, #12
	add.4s	v28, v22, v16
	eor.16b	v5, v28, v19
	rev32.8h	v5, v5
	add.4s	v19, v1, v5
	eor.16b	v1, v19, v16
	shl.4s	v22, v1, #20
	sri.4s	v22, v1, #12
	ldr	q1, [sp, #432]                  ; 16-byte Folded Reload
	add.4s	v10, v3, v1
	ldr	q1, [sp, #832]                  ; 16-byte Folded Reload
	add.4s	v1, v28, v1
	str	q1, [sp, #864]                  ; 16-byte Folded Spill
	ldr	q1, [sp, #608]                  ; 16-byte Folded Reload
	add.4s	v3, v24, v1
	add.4s	v24, v13, v0
	eor.16b	v16, v24, v12
	ldr	q1, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v1, { v16 }, v1
	str	q1, [sp, #848]                  ; 16-byte Folded Spill
	add.4s	v29, v21, v1
	eor.16b	v0, v29, v0
	shl.4s	v28, v0, #25
	sri.4s	v28, v0, #7
	ldr	q0, [sp, #592]                  ; 16-byte Folded Reload
	add.4s	v0, v11, v0
	add.4s	v3, v3, v26
	ldr	q1, [sp, #672]                  ; 16-byte Folded Reload
	eor.16b	v21, v3, v1
	rev32.8h	v21, v21
	add.4s	v11, v20, v21
	eor.16b	v20, v11, v26
	shl.4s	v12, v20, #20
	sri.4s	v12, v20, #12
	add.4s	v0, v0, v27
	eor.16b	v17, v0, v17
	rev32.8h	v13, v17
	add.4s	v1, v4, v13
	eor.16b	v4, v1, v27
	shl.4s	v20, v4, #20
	sri.4s	v20, v4, #12
	ldr	q4, [sp, #624]                  ; 16-byte Folded Reload
	add.4s	v26, v3, v4
	ldr	q3, [sp, #576]                  ; 16-byte Folded Reload
	add.4s	v27, v0, v3
	add.4s	v4, v9, v23
	eor.16b	v0, v4, v15
	ldr	q3, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v16, { v0 }, v3
	add.4s	v15, v14, v16
	eor.16b	v0, v15, v23
	shl.4s	v17, v0, #25
	sri.4s	v17, v0, #7
	add.4s	v26, v26, v12
	eor.16b	v0, v26, v21
	ldr	q3, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v21, { v0 }, v3
	add.4s	v3, v11, v21
	eor.16b	v23, v3, v12
	shl.4s	v11, v23, #25
	sri.4s	v11, v23, #7
	add.4s	v12, v27, v20
	eor.16b	v23, v12, v13
	ldr	q0, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v9, { v23 }, v0
	add.4s	v13, v1, v9
	eor.16b	v1, v13, v20
	shl.4s	v14, v1, #25
	sri.4s	v14, v1, #7
	ldr	q0, [sp, #912]                  ; 16-byte Folded Reload
	add.4s	v1, v0, v7
	ldr	q0, [sp, #752]                  ; 16-byte Folded Reload
	add.4s	v7, v0, v18
	add.4s	v1, v25, v1
	ldr	q0, [sp, #816]                  ; 16-byte Folded Reload
	eor.16b	v18, v1, v0
	rev32.8h	v18, v18
	ldr	q0, [sp, #688]                  ; 16-byte Folded Reload
	add.4s	v20, v0, v18
	eor.16b	v23, v20, v25
	shl.4s	v25, v23, #20
	sri.4s	v25, v23, #12
	add.4s	v23, v10, v8
	eor.16b	v27, v23, v30
	ldr	q0, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v27, { v27 }, v0
	add.4s	v30, v31, v27
	eor.16b	v31, v30, v8
	shl.4s	v8, v31, #25
	sri.4s	v8, v31, #7
	add.4s	v7, v6, v7
	eor.16b	v2, v7, v2
	rev32.8h	v2, v2
	ldr	q0, [sp, #704]                  ; 16-byte Folded Reload
	add.4s	v31, v0, v2
	eor.16b	v6, v31, v6
	shl.4s	v10, v6, #20
	sri.4s	v10, v6, #12
	ldp	q0, q6, [sp, #880]              ; 32-byte Folded Reload
	add.4s	v1, v1, v6
	add.4s	v6, v7, v0
	add.4s	v1, v1, v25
	eor.16b	v7, v1, v18
	ldr	q0, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v18, { v7 }, v0
	add.4s	v7, v20, v18
	eor.16b	v20, v7, v25
	shl.4s	v25, v20, #25
	sri.4s	v25, v20, #7
	add.4s	v6, v6, v10
	eor.16b	v2, v6, v2
	ldr	q0, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v2, { v2 }, v0
	add.4s	v20, v31, v2
	eor.16b	v31, v20, v10
	shl.4s	v10, v31, #25
	sri.4s	v10, v31, #7
	ldr	q0, [sp, #864]                  ; 16-byte Folded Reload
	add.4s	v31, v0, v22
	eor.16b	v5, v31, v5
	ldr	q0, [sp, #928]                  ; 16-byte Folded Reload
	tbl.16b	v5, { v5 }, v0
	add.4s	v19, v19, v5
	eor.16b	v22, v19, v22
	shl.4s	v0, v22, #25
	sri.4s	v0, v22, #7
	eor.16b	v3, v3, v24
	eor.16b	v23, v7, v23
	eor.16b	v22, v29, v26
	eor.16b	v24, v1, v30
	eor.16b	v26, v28, v21
	ldr	q21, [sp, #928]                 ; 16-byte Folded Reload
	eor.16b	v27, v25, v27
	ldr	q1, [sp, #848]                  ; 16-byte Folded Reload
	eor.16b	v7, v11, v1
	eor.16b	v13, v13, v4
	eor.16b	v20, v20, v31
	eor.16b	v12, v15, v12
	eor.16b	v29, v6, v19
	eor.16b	v4, v8, v18
	eor.16b	v25, v10, v5
	eor.16b	v31, v17, v9
	eor.16b	v28, v0, v2
	eor.16b	v30, v14, v16
	add	x25, x25, #64
	sub	x24, x24, #1
	cbnz	x26, LBZBB0_5
LBZBB0_6:                                 ;   in Loop: Header=BB0_3 Depth=1
	mov.16b	v19, v21
	cbz	x1, LBZBB0_2
; %bb.7:                                ;   in Loop: Header=BB0_3 Depth=1
	add	x24, x1, x8, lsl #7
	add	x15, x24, #64
	stp	q4, q3, [sp, #384]              ; 32-byte Folded Spill
	ld4.4s	{ v0, v1, v2, v3 }, [x15]
	add.4s	v5, v13, v25
	add.4s	v5, v5, v0
	dup.4s	v14, w14
	rev32.8h	v6, v5
	add.4s	v17, v6, v14
	eor.16b	v16, v17, v25
	mov.16b	v21, v20
	shl.4s	v20, v16, #20
	sri.4s	v20, v16, #12
	add.4s	v5, v5, v1
	add.4s	v16, v5, v20
	eor.16b	v5, v16, v6
	mov.16b	v11, v19
	tbl.16b	v18, { v5 }, v19
	add.4s	v19, v17, v18
	eor.16b	v5, v19, v20
	shl.4s	v17, v5, #25
	sri.4s	v17, v5, #7
	add.4s	v5, v21, v31
	add.4s	v6, v5, v2
	rev32.8h	v20, v6
	dup.4s	v13, w23
	add.4s	v21, v20, v13
	stp	q24, q22, [sp, #352]            ; 32-byte Folded Spill
	eor.16b	v22, v21, v31
	str	q23, [sp, #336]                 ; 16-byte Folded Spill
	shl.4s	v23, v22, #20
	sri.4s	v23, v22, #12
	add.4s	v6, v6, v3
	add.4s	v25, v6, v23
	eor.16b	v6, v25, v20
	tbl.16b	v22, { v6 }, v11
	add.4s	v21, v21, v22
	eor.16b	v6, v21, v23
	shl.4s	v24, v6, #25
	sri.4s	v24, v6, #7
	add.4s	v4, v28, v12
	movi.4s	v5, #16
	eor.16b	v6, v4, v5
	rev32.8h	v20, v6
	dup.4s	v6, w21
	stp	q7, q6, [sp, #896]              ; 32-byte Folded Spill
	mov.16b	v5, v27
	add.4s	v27, v20, v6
	eor.16b	v23, v27, v28
	shl.4s	v28, v23, #20
	sri.4s	v28, v23, #12
	mov.16b	v6, v26
	add.4s	v26, v28, v4
	eor.16b	v4, v26, v20
	tbl.16b	v23, { v4 }, v11
	add.4s	v4, v27, v23
	eor.16b	v20, v4, v28
	shl.4s	v27, v20, #25
	sri.4s	v27, v20, #7
	add.4s	v20, v30, v29
	ldr	q10, [sp, #16]                  ; 16-byte Folded Reload
	eor.16b	v7, v20, v10
	rev32.8h	v28, v7
	dup.4s	v7, w19
	str	q7, [sp, #880]                  ; 16-byte Folded Spill
	add.4s	v29, v28, v7
	eor.16b	v30, v29, v30
	shl.4s	v31, v30, #20
	sri.4s	v31, v30, #12
	add.4s	v30, v31, v20
	eor.16b	v20, v30, v28
	tbl.16b	v20, { v20 }, v11
	add.4s	v28, v29, v20
	eor.16b	v29, v28, v31
	shl.4s	v31, v29, #25
	sri.4s	v31, v29, #7
	add.4s	v16, v24, v16
	eor.16b	v20, v16, v20
	rev32.8h	v20, v20
	add.4s	v8, v4, v20
	eor.16b	v4, v8, v24
	shl.4s	v24, v4, #20
	sri.4s	v24, v4, #12
	add.4s	v29, v24, v16
	eor.16b	v4, v29, v20
	tbl.16b	v4, { v4 }, v11
	add.4s	v20, v8, v4
	eor.16b	v16, v20, v24
	shl.4s	v24, v16, #25
	sri.4s	v24, v16, #7
	add.4s	v16, v27, v25
	eor.16b	v18, v16, v18
	rev32.8h	v18, v18
	add.4s	v25, v28, v18
	eor.16b	v27, v25, v27
	shl.4s	v9, v27, #20
	sri.4s	v9, v27, #12
	add.4s	v28, v9, v16
	eor.16b	v16, v28, v18
	tbl.16b	v8, { v16 }, v11
	add.4s	v18, v25, v8
	eor.16b	v16, v18, v9
	shl.4s	v25, v16, #25
	sri.4s	v25, v16, #7
	add.4s	v16, v31, v26
	eor.16b	v22, v16, v22
	rev32.8h	v22, v22
	add.4s	v19, v19, v22
	eor.16b	v26, v19, v31
	shl.4s	v9, v26, #20
	sri.4s	v9, v26, #12
	add.4s	v27, v9, v16
	eor.16b	v16, v27, v22
	tbl.16b	v31, { v16 }, v11
	add.4s	v19, v19, v31
	eor.16b	v16, v19, v9
	shl.4s	v22, v16, #25
	sri.4s	v22, v16, #7
	add.4s	v16, v30, v17
	eor.16b	v23, v16, v23
	rev32.8h	v23, v23
	add.4s	v21, v21, v23
	eor.16b	v17, v21, v17
	shl.4s	v26, v17, #20
	sri.4s	v26, v17, #12
	add.4s	v16, v26, v16
	eor.16b	v17, v16, v23
	tbl.16b	v30, { v17 }, v11
	add.4s	v21, v21, v30
	eor.16b	v17, v21, v26
	shl.4s	v23, v17, #25
	sri.4s	v23, v17, #7
	add.4s	v17, v29, v2
	add.4s	v17, v17, v23
	eor.16b	v26, v17, v8
	rev32.8h	v29, v26
	add.4s	v19, v19, v29
	eor.16b	v23, v19, v23
	shl.4s	v8, v23, #20
	sri.4s	v8, v23, #12
	add.4s	v26, v8, v17
	eor.16b	v17, v26, v29
	tbl.16b	v23, { v17 }, v11
	add.4s	v19, v19, v23
	eor.16b	v29, v19, v8
	shl.4s	v17, v29, #25
	sri.4s	v17, v29, #7
	add.4s	v28, v3, v28
	add.4s	v28, v24, v28
	eor.16b	v29, v28, v31
	rev32.8h	v29, v29
	add.4s	v21, v21, v29
	eor.16b	v24, v21, v24
	shl.4s	v31, v24, #20
	sri.4s	v31, v24, #12
	add.4s	v28, v28, v31
	eor.16b	v24, v28, v29
	tbl.16b	v24, { v24 }, v11
	add.4s	v21, v21, v24
	eor.16b	v29, v21, v31
	shl.4s	v31, v29, #25
	sri.4s	v31, v29, #7
	add.4s	v27, v25, v27
	eor.16b	v29, v27, v30
	rev32.8h	v30, v29
	add.4s	v20, v20, v30
	eor.16b	v25, v20, v25
	shl.4s	v8, v25, #20
	sri.4s	v8, v25, #12
	add.4s	v25, v27, v0
	add.4s	v29, v25, v8
	eor.16b	v25, v29, v30
	tbl.16b	v25, { v25 }, v11
	add.4s	v27, v20, v25
	eor.16b	v30, v27, v8
	shl.4s	v20, v30, #25
	sri.4s	v20, v30, #7
	add.4s	v16, v22, v16
	eor.16b	v4, v16, v4
	rev32.8h	v4, v4
	add.4s	v18, v18, v4
	eor.16b	v22, v18, v22
	shl.4s	v30, v22, #20
	sri.4s	v30, v22, #12
	add.4s	v16, v16, v30
	eor.16b	v4, v16, v4
	tbl.16b	v4, { v4 }, v11
	add.4s	v8, v18, v4
	eor.16b	v18, v8, v30
	shl.4s	v30, v18, #25
	sri.4s	v30, v18, #7
	add.4s	v18, v26, v1
	add.4s	v18, v18, v31
	eor.16b	v4, v18, v4
	rev32.8h	v4, v4
	add.4s	v22, v27, v4
	eor.16b	v26, v22, v31
	shl.4s	v27, v26, #20
	sri.4s	v27, v26, #12
	add.4s	v18, v18, v27
	eor.16b	v4, v18, v4
	tbl.16b	v4, { v4 }, v11
	add.4s	v22, v22, v4
	eor.16b	v27, v22, v27
	shl.4s	v26, v27, #25
	sri.4s	v26, v27, #7
	add.4s	v27, v28, v20
	eor.16b	v23, v27, v23
	rev32.8h	v23, v23
	add.4s	v8, v8, v23
	eor.16b	v20, v8, v20
	shl.4s	v9, v20, #20
	sri.4s	v9, v20, #12
	add.4s	v28, v27, v9
	eor.16b	v20, v28, v23
	tbl.16b	v31, { v20 }, v11
	add.4s	v20, v8, v31
	eor.16b	v23, v20, v9
	shl.4s	v27, v23, #25
	sri.4s	v27, v23, #7
	add.4s	v23, v29, v30
	eor.16b	v24, v23, v24
	rev32.8h	v24, v24
	add.4s	v19, v19, v24
	eor.16b	v29, v19, v30
	shl.4s	v30, v29, #20
	sri.4s	v30, v29, #12
	add.4s	v29, v23, v30
	eor.16b	v23, v29, v24
	tbl.16b	v24, { v23 }, v11
	add.4s	v19, v19, v24
	eor.16b	v30, v19, v30
	shl.4s	v23, v30, #25
	sri.4s	v23, v30, #7
	add.4s	v16, v17, v16
	eor.16b	v25, v16, v25
	rev32.8h	v25, v25
	add.4s	v21, v21, v25
	eor.16b	v17, v21, v17
	shl.4s	v8, v17, #20
	sri.4s	v8, v17, #12
	add.4s	v16, v16, v8
	eor.16b	v17, v16, v25
	tbl.16b	v30, { v17 }, v11
	add.4s	v21, v21, v30
	eor.16b	v17, v21, v8
	shl.4s	v25, v17, #25
	sri.4s	v25, v17, #7
	add.4s	v17, v18, v3
	add.4s	v17, v17, v25
	eor.16b	v18, v17, v31
	rev32.8h	v18, v18
	add.4s	v19, v19, v18
	eor.16b	v25, v19, v25
	shl.4s	v31, v25, #20
	sri.4s	v31, v25, #12
	add.4s	v17, v31, v17
	eor.16b	v18, v17, v18
	tbl.16b	v25, { v18 }, v11
	add.4s	v19, v19, v25
	eor.16b	v31, v19, v31
	shl.4s	v18, v31, #25
	sri.4s	v18, v31, #7
	add.4s	v28, v26, v28
	eor.16b	v24, v28, v24
	rev32.8h	v24, v24
	add.4s	v21, v21, v24
	eor.16b	v26, v21, v26
	shl.4s	v31, v26, #20
	sri.4s	v31, v26, #12
	add.4s	v28, v28, v31
	eor.16b	v24, v28, v24
	tbl.16b	v24, { v24 }, v11
	add.4s	v21, v21, v24
	eor.16b	v26, v21, v31
	shl.4s	v31, v26, #25
	sri.4s	v31, v26, #7
	add.4s	v26, v27, v29
	eor.16b	v29, v26, v30
	rev32.8h	v30, v29
	add.4s	v22, v22, v30
	eor.16b	v27, v22, v27
	shl.4s	v8, v27, #20
	sri.4s	v8, v27, #12
	add.4s	v26, v26, v2
	add.4s	v29, v26, v8
	eor.16b	v26, v29, v30
	tbl.16b	v26, { v26 }, v11
	add.4s	v27, v22, v26
	eor.16b	v30, v27, v8
	shl.4s	v22, v30, #25
	sri.4s	v22, v30, #7
	add.4s	v16, v23, v16
	eor.16b	v4, v16, v4
	rev32.8h	v4, v4
	add.4s	v20, v20, v4
	eor.16b	v23, v20, v23
	shl.4s	v30, v23, #20
	sri.4s	v30, v23, #12
	add.4s	v16, v16, v30
	eor.16b	v4, v16, v4
	tbl.16b	v4, { v4 }, v11
	add.4s	v8, v20, v4
	eor.16b	v20, v8, v30
	shl.4s	v30, v20, #25
	sri.4s	v30, v20, #7
	add.4s	v17, v17, v31
	eor.16b	v4, v17, v4
	rev32.8h	v20, v4
	add.4s	v23, v27, v20
	eor.16b	v4, v23, v31
	shl.4s	v27, v4, #20
	sri.4s	v27, v4, #12
	add.4s	v4, v17, v27
	eor.16b	v17, v4, v20
	tbl.16b	v17, { v17 }, v11
	add.4s	v20, v23, v17
	eor.16b	v27, v20, v27
	shl.4s	v23, v27, #25
	sri.4s	v23, v27, #7
	add.4s	v27, v28, v22
	eor.16b	v25, v27, v25
	rev32.8h	v25, v25
	add.4s	v8, v8, v25
	eor.16b	v22, v8, v22
	shl.4s	v9, v22, #20
	sri.4s	v9, v22, #12
	add.4s	v22, v27, v0
	add.4s	v28, v22, v9
	eor.16b	v22, v28, v25
	tbl.16b	v31, { v22 }, v11
	add.4s	v22, v8, v31
	eor.16b	v25, v22, v9
	shl.4s	v27, v25, #25
	sri.4s	v27, v25, #7
	add.4s	v25, v29, v30
	eor.16b	v24, v25, v24
	rev32.8h	v29, v24
	add.4s	v19, v19, v29
	eor.16b	v24, v19, v30
	shl.4s	v8, v24, #20
	sri.4s	v8, v24, #12
	add.4s	v24, v25, v8
	eor.16b	v25, v24, v29
	tbl.16b	v30, { v25 }, v11
	add.4s	v19, v19, v30
	eor.16b	v29, v19, v8
	shl.4s	v25, v29, #25
	sri.4s	v25, v29, #7
	add.4s	v16, v18, v16
	eor.16b	v26, v16, v26
	rev32.8h	v26, v26
	add.4s	v21, v21, v26
	eor.16b	v18, v21, v18
	shl.4s	v29, v18, #20
	sri.4s	v29, v18, #12
	add.4s	v16, v16, v1
	add.4s	v16, v16, v29
	eor.16b	v18, v16, v26
	tbl.16b	v8, { v18 }, v11
	add.4s	v18, v21, v8
	eor.16b	v21, v18, v29
	shl.4s	v26, v21, #25
	sri.4s	v26, v21, #7
	add.4s	v4, v4, v26
	eor.16b	v21, v4, v31
	rev32.8h	v21, v21
	add.4s	v19, v19, v21
	eor.16b	v26, v19, v26
	shl.4s	v31, v26, #20
	sri.4s	v31, v26, #12
	add.4s	v29, v31, v4
	eor.16b	v4, v29, v21
	tbl.16b	v21, { v4 }, v11
	add.4s	v19, v19, v21
	eor.16b	v26, v19, v31
	shl.4s	v4, v26, #25
	sri.4s	v4, v26, #7
	add.4s	v26, v23, v28
	eor.16b	v28, v26, v30
	rev32.8h	v28, v28
	add.4s	v18, v18, v28
	eor.16b	v23, v18, v23
	shl.4s	v30, v23, #20
	sri.4s	v30, v23, #12
	add.4s	v26, v26, v30
	eor.16b	v23, v26, v28
	tbl.16b	v23, { v23 }, v11
	add.4s	v18, v18, v23
	eor.16b	v30, v18, v30
	shl.4s	v28, v30, #25
	sri.4s	v28, v30, #7
	add.4s	v24, v27, v24
	eor.16b	v30, v24, v8
	rev32.8h	v30, v30
	add.4s	v20, v20, v30
	eor.16b	v27, v20, v27
	shl.4s	v31, v27, #20
	sri.4s	v31, v27, #12
	add.4s	v24, v24, v3
	add.4s	v27, v24, v31
	eor.16b	v24, v27, v30
	tbl.16b	v24, { v24 }, v11
	add.4s	v20, v20, v24
	eor.16b	v30, v20, v31
	shl.4s	v31, v30, #25
	sri.4s	v31, v30, #7
	add.4s	v16, v25, v16
	eor.16b	v17, v16, v17
	rev32.8h	v17, v17
	add.4s	v22, v22, v17
	eor.16b	v25, v22, v25
	shl.4s	v30, v25, #20
	sri.4s	v30, v25, #12
	add.4s	v16, v16, v30
	eor.16b	v17, v16, v17
	tbl.16b	v17, { v17 }, v11
	add.4s	v25, v22, v17
	eor.16b	v22, v25, v30
	shl.4s	v30, v22, #25
	sri.4s	v30, v22, #7
	add.4s	v22, v29, v28
	eor.16b	v17, v22, v17
	rev32.8h	v17, v17
	add.4s	v20, v20, v17
	eor.16b	v28, v20, v28
	shl.4s	v29, v28, #20
	sri.4s	v29, v28, #12
	add.4s	v22, v22, v0
	add.4s	v28, v22, v29
	eor.16b	v17, v28, v17
	tbl.16b	v17, { v17 }, v11
	add.4s	v20, v20, v17
	eor.16b	v29, v20, v29
	shl.4s	v22, v29, #25
	sri.4s	v22, v29, #7
	add.4s	v26, v26, v31
	eor.16b	v21, v26, v21
	rev32.8h	v21, v21
	add.4s	v25, v25, v21
	eor.16b	v29, v25, v31
	shl.4s	v8, v29, #20
	sri.4s	v8, v29, #12
	add.4s	v26, v26, v2
	add.4s	v29, v26, v8
	eor.16b	v21, v29, v21
	tbl.16b	v31, { v21 }, v11
	add.4s	v21, v25, v31
	eor.16b	v26, v21, v8
	shl.4s	v25, v26, #25
	sri.4s	v25, v26, #7
	add.4s	v26, v27, v30
	eor.16b	v23, v26, v23
	rev32.8h	v23, v23
	add.4s	v19, v19, v23
	eor.16b	v27, v19, v30
	shl.4s	v8, v27, #20
	sri.4s	v8, v27, #12
	add.4s	v30, v26, v8
	eor.16b	v23, v30, v23
	tbl.16b	v23, { v23 }, v11
	add.4s	v19, v19, v23
	eor.16b	v27, v19, v8
	shl.4s	v26, v27, #25
	sri.4s	v26, v27, #7
	add.4s	v16, v1, v16
	add.4s	v16, v4, v16
	eor.16b	v24, v16, v24
	rev32.8h	v24, v24
	add.4s	v18, v18, v24
	eor.16b	v4, v18, v4
	shl.4s	v27, v4, #20
	sri.4s	v27, v4, #12
	add.4s	v16, v16, v27
	eor.16b	v4, v16, v24
	tbl.16b	v8, { v4 }, v11
	add.4s	v18, v18, v8
	eor.16b	v4, v18, v27
	shl.4s	v24, v4, #25
	sri.4s	v24, v4, #7
	add.4s	v4, v28, v24
	eor.16b	v27, v4, v31
	rev32.8h	v27, v27
	add.4s	v19, v19, v27
	eor.16b	v24, v19, v24
	shl.4s	v28, v24, #20
	sri.4s	v28, v24, #12
	add.4s	v24, v28, v4
	eor.16b	v4, v24, v27
	tbl.16b	v27, { v4 }, v11
	add.4s	v19, v19, v27
	eor.16b	v28, v19, v28
	shl.4s	v4, v28, #25
	sri.4s	v4, v28, #7
	add.4s	v28, v22, v29
	eor.16b	v23, v28, v23
	rev32.8h	v23, v23
	add.4s	v18, v18, v23
	eor.16b	v22, v18, v22
	shl.4s	v29, v22, #20
	sri.4s	v29, v22, #12
	add.4s	v22, v28, v29
	eor.16b	v23, v22, v23
	tbl.16b	v23, { v23 }, v11
	add.4s	v18, v18, v23
	eor.16b	v28, v18, v29
	shl.4s	v31, v28, #25
	sri.4s	v31, v28, #7
	add.4s	v28, v25, v30
	eor.16b	v29, v28, v8
	rev32.8h	v29, v29
	add.4s	v30, v20, v29
	eor.16b	v20, v30, v25
	shl.4s	v25, v20, #20
	sri.4s	v25, v20, #12
	add.4s	v28, v28, v25
	eor.16b	v20, v28, v29
	tbl.16b	v20, { v20 }, v11
	add.4s	v30, v30, v20
	eor.16b	v29, v30, v25
	shl.4s	v25, v29, #25
	sri.4s	v25, v29, #7
	add.4s	v16, v26, v16
	eor.16b	v17, v16, v17
	rev32.8h	v17, v17
	add.4s	v21, v21, v17
	eor.16b	v26, v21, v26
	shl.4s	v29, v26, #20
	sri.4s	v29, v26, #12
	add.4s	v16, v16, v29
	eor.16b	v17, v16, v17
	tbl.16b	v17, { v17 }, v11
	add.4s	v8, v21, v17
	eor.16b	v21, v8, v29
	shl.4s	v29, v21, #25
	sri.4s	v29, v21, #7
	add.4s	v21, v24, v31
	eor.16b	v17, v21, v17
	rev32.8h	v17, v17
	add.4s	v24, v30, v17
	eor.16b	v26, v24, v31
	shl.4s	v30, v26, #20
	sri.4s	v30, v26, #12
	add.4s	v21, v21, v2
	add.4s	v26, v21, v30
	eor.16b	v17, v26, v17
	tbl.16b	v17, { v17 }, v11
	add.4s	v21, v24, v17
	eor.16b	v30, v21, v30
	shl.4s	v24, v30, #25
	sri.4s	v24, v30, #7
	add.4s	v22, v22, v25
	eor.16b	v27, v22, v27
	rev32.8h	v30, v27
	add.4s	v31, v8, v30
	eor.16b	v25, v31, v25
	shl.4s	v9, v25, #20
	sri.4s	v9, v25, #12
	add.4s	v22, v22, v3
	add.4s	v27, v22, v9
	eor.16b	v22, v27, v30
	tbl.16b	v8, { v22 }, v11
	add.4s	v22, v31, v8
	eor.16b	v30, v22, v9
	shl.4s	v25, v30, #25
	sri.4s	v25, v30, #7
	add.4s	v28, v28, v0
	add.4s	v28, v28, v29
	eor.16b	v23, v28, v23
	rev32.8h	v23, v23
	add.4s	v19, v19, v23
	eor.16b	v29, v19, v29
	shl.4s	v31, v29, #20
	sri.4s	v31, v29, #12
	add.4s	v28, v28, v1
	add.4s	v30, v28, v31
	eor.16b	v23, v30, v23
	tbl.16b	v23, { v23 }, v11
	add.4s	v28, v19, v23
	eor.16b	v29, v28, v31
	shl.4s	v19, v29, #25
	sri.4s	v19, v29, #7
	add.4s	v16, v4, v16
	eor.16b	v20, v16, v20
	rev32.8h	v20, v20
	add.4s	v18, v18, v20
	eor.16b	v4, v18, v4
	shl.4s	v29, v4, #20
	sri.4s	v29, v4, #12
	add.4s	v31, v16, v29
	eor.16b	v4, v31, v20
	tbl.16b	v16, { v4 }, v11
	add.4s	v9, v18, v16
	eor.16b	v4, v9, v29
	shl.4s	v18, v4, #25
	sri.4s	v18, v4, #7
	add.4s	v4, v26, v18
	eor.16b	v20, v4, v8
	rev32.8h	v20, v20
	add.4s	v26, v28, v20
	eor.16b	v18, v26, v18
	shl.4s	v28, v18, #20
	sri.4s	v28, v18, #12
	add.4s	v29, v28, v4
	eor.16b	v4, v29, v20
	tbl.16b	v18, { v4 }, v11
	add.4s	v20, v26, v18
	eor.16b	v26, v20, v28
	shl.4s	v4, v26, #25
	sri.4s	v4, v26, #7
	add.4s	v26, v24, v27
	eor.16b	v23, v26, v23
	rev32.8h	v23, v23
	add.4s	v27, v9, v23
	eor.16b	v24, v27, v24
	shl.4s	v8, v24, #20
	sri.4s	v8, v24, #12
	add.4s	v28, v26, v8
	eor.16b	v23, v28, v23
	tbl.16b	v23, { v23 }, v11
	add.4s	v24, v27, v23
	eor.16b	v26, v24, v8
	shl.4s	v27, v26, #25
	sri.4s	v27, v26, #7
	add.4s	v26, v25, v30
	eor.16b	v16, v26, v16
	rev32.8h	v30, v16
	add.4s	v21, v21, v30
	eor.16b	v16, v21, v25
	shl.4s	v8, v16, #20
	sri.4s	v8, v16, #12
	add.4s	v16, v26, v8
	eor.16b	v25, v16, v30
	tbl.16b	v25, { v25 }, v11
	add.4s	v30, v21, v25
	eor.16b	v26, v30, v8
	shl.4s	v21, v26, #25
	sri.4s	v21, v26, #7
	add.4s	v26, v19, v31
	eor.16b	v17, v26, v17
	rev32.8h	v17, v17
	add.4s	v22, v22, v17
	eor.16b	v19, v22, v19
	shl.4s	v31, v19, #20
	sri.4s	v31, v19, #12
	add.4s	v19, v26, v1
	add.4s	v26, v19, v31
	eor.16b	v17, v26, v17
	tbl.16b	v17, { v17 }, v11
	add.4s	v8, v22, v17
	eor.16b	v19, v8, v31
	shl.4s	v22, v19, #25
	sri.4s	v22, v19, #7
	add.4s	v19, v29, v27
	eor.16b	v17, v19, v17
	rev32.8h	v17, v17
	add.4s	v29, v30, v17
	eor.16b	v27, v29, v27
	shl.4s	v30, v27, #20
	sri.4s	v30, v27, #12
	add.4s	v19, v19, v3
	add.4s	v7, v19, v30
	str	q7, [sp, #832]                  ; 16-byte Folded Spill
	eor.16b	v17, v7, v17
	tbl.16b	v7, { v17 }, v11
	str	q7, [sp, #864]                  ; 16-byte Folded Spill
	add.4s	v29, v29, v7
	eor.16b	v17, v29, v30
	shl.4s	v27, v17, #25
	sri.4s	v27, v17, #7
	add.4s	v17, v28, v0
	add.4s	v17, v17, v21
	eor.16b	v18, v17, v18
	rev32.8h	v18, v18
	add.4s	v30, v8, v18
	eor.16b	v21, v30, v21
	shl.4s	v31, v21, #20
	sri.4s	v31, v21, #12
	add.4s	v28, v17, v31
	eor.16b	v17, v28, v18
	tbl.16b	v7, { v17 }, v11
	str	q7, [sp, #800]                  ; 16-byte Folded Spill
	add.4s	v7, v30, v7
	str	q7, [sp, #848]                  ; 16-byte Folded Spill
	eor.16b	v17, v7, v31
	shl.4s	v31, v17, #25
	sri.4s	v31, v17, #7
	add.4s	v16, v16, v2
	add.4s	v16, v16, v22
	eor.16b	v17, v16, v23
	rev32.8h	v17, v17
	add.4s	v7, v20, v17
	str	q7, [sp, #784]                  ; 16-byte Folded Spill
	eor.16b	v18, v7, v22
	shl.4s	v15, v18, #20
	sri.4s	v15, v18, #12
	add.4s	v18, v4, v26
	eor.16b	v20, v18, v25
	rev32.8h	v22, v20
	add.4s	v26, v24, v22
	eor.16b	v4, v26, v4
	shl.4s	v24, v4, #20
	sri.4s	v24, v4, #12
	add.4s	v4, v16, v15
	eor.16b	v16, v4, v17
	mov.16b	v23, v11
	tbl.16b	v25, { v16 }, v11
	add.4s	v7, v18, v24
	str	q7, [sp, #816]                  ; 16-byte Folded Spill
	eor.16b	v16, v7, v22
	tbl.16b	v22, { v16 }, v11
	add.4s	v7, v26, v22
	str	q7, [sp, #672]                  ; 16-byte Folded Spill
	add.4s	v17, v27, v28
	eor.16b	v18, v17, v25
	rev32.8h	v16, v18
	str	q16, [sp, #752]                 ; 16-byte Folded Spill
	add.4s	v16, v7, v16
	str	q16, [sp, #768]                 ; 16-byte Folded Spill
	eor.16b	v18, v16, v27
	shl.4s	v8, v18, #20
	sri.4s	v8, v18, #12
	add.4s	v4, v1, v4
	add.4s	v4, v31, v4
	eor.16b	v18, v4, v22
	rev32.8h	v7, v18
	str	q7, [sp, #720]                  ; 16-byte Folded Spill
	add.4s	v7, v29, v7
	str	q7, [sp, #736]                  ; 16-byte Folded Spill
	eor.16b	v18, v7, v31
	shl.4s	v31, v18, #20
	sri.4s	v31, v18, #12
	add.4s	v17, v17, v0
	add.4s	v11, v17, v8
	add.4s	v4, v4, v31
	str	q4, [sp, #656]                  ; 16-byte Folded Spill
	add.4s	v7, v11, v2
	add.4s	v0, v4, v3
	stp	q0, q7, [sp, #688]              ; 32-byte Folded Spill
	ldp	q0, q1, [x24]
	trn1.4s	v12, v0, v1
	trn2.4s	v0, v0, v1
	ldp	q1, q2, [x24, #32]
	trn1.4s	v3, v1, v2
	trn2.4s	v1, v1, v2
	zip2.2d	v9, v12, v3
	mov.d	v12[1], v3[0]
	mov.16b	v29, v0
	mov.d	v29[1], v1[0]
	zip2.2d	v26, v0, v1
	ldr	q0, [sp, #400]                  ; 16-byte Folded Reload
	add.4s	v0, v0, v5
	add.4s	v0, v0, v12
	rev32.8h	v1, v0
	add.4s	v2, v1, v14
	eor.16b	v3, v2, v5
	shl.4s	v4, v3, #20
	sri.4s	v4, v3, #12
	add.4s	v0, v0, v29
	add.4s	v16, v0, v4
	eor.16b	v1, v16, v1
	tbl.16b	v18, { v1 }, v23
	add.4s	v22, v2, v18
	eor.16b	v2, v22, v4
	shl.4s	v7, v2, #25
	sri.4s	v7, v2, #7
	ldr	q0, [sp, #336]                  ; 16-byte Folded Reload
	add.4s	v2, v0, v6
	add.4s	v2, v2, v9
	rev32.8h	v3, v2
	add.4s	v5, v3, v13
	eor.16b	v30, v5, v6
	shl.4s	v13, v30, #20
	sri.4s	v13, v30, #12
	add.4s	v2, v2, v26
	add.4s	v30, v2, v13
	eor.16b	v2, v30, v3
	tbl.16b	v17, { v2 }, v23
	add.4s	v19, v5, v17
	eor.16b	v2, v19, v13
	shl.4s	v13, v2, #25
	sri.4s	v13, v2, #7
	ldp	q1, q0, [sp, #368]              ; 32-byte Folded Reload
	add.4s	v2, v0, v1
	movi.4s	v1, #16
	eor.16b	v14, v2, v1
	rev32.8h	v14, v14
	ldr	q1, [sp, #912]                  ; 16-byte Folded Reload
	add.4s	v6, v14, v1
	eor.16b	v1, v6, v0
	shl.4s	v0, v1, #20
	sri.4s	v0, v1, #12
	add.4s	v5, v0, v2
	eor.16b	v2, v5, v14
	tbl.16b	v14, { v2 }, v23
	add.4s	v4, v6, v14
	eor.16b	v0, v4, v0
	shl.4s	v6, v0, #25
	sri.4s	v6, v0, #7
	ldr	q0, [sp, #352]                  ; 16-byte Folded Reload
	ldr	q1, [sp, #896]                  ; 16-byte Folded Reload
	add.4s	v2, v1, v0
	eor.16b	v10, v2, v10
	rev32.8h	v10, v10
	ldr	q0, [sp, #880]                  ; 16-byte Folded Reload
	add.4s	v3, v10, v0
	eor.16b	v1, v3, v1
	shl.4s	v0, v1, #20
	sri.4s	v0, v1, #12
	add.4s	v1, v0, v2
	eor.16b	v2, v1, v10
	tbl.16b	v2, { v2 }, v23
	add.4s	v3, v3, v2
	eor.16b	v0, v3, v0
	shl.4s	v10, v0, #25
	sri.4s	v10, v0, #7
	add.4s	v0, v13, v16
	eor.16b	v2, v0, v2
	rev32.8h	v2, v2
	add.4s	v4, v4, v2
	eor.16b	v16, v4, v13
	shl.4s	v13, v16, #20
	sri.4s	v13, v16, #12
	add.4s	v0, v13, v0
	eor.16b	v2, v0, v2
	tbl.16b	v20, { v2 }, v23
	add.4s	v2, v4, v20
	eor.16b	v4, v2, v13
	shl.4s	v13, v4, #25
	sri.4s	v13, v4, #7
	add.4s	v4, v6, v30
	eor.16b	v16, v4, v18
	rev32.8h	v16, v16
	add.4s	v3, v3, v16
	eor.16b	v6, v3, v6
	shl.4s	v18, v6, #20
	sri.4s	v18, v6, #12
	add.4s	v6, v18, v4
	eor.16b	v4, v6, v16
	tbl.16b	v4, { v4 }, v23
	add.4s	v16, v3, v4
	eor.16b	v3, v16, v18
	shl.4s	v18, v3, #25
	sri.4s	v18, v3, #7
	add.4s	v3, v10, v5
	eor.16b	v5, v3, v17
	rev32.8h	v5, v5
	add.4s	v17, v22, v5
	eor.16b	v22, v17, v10
	shl.4s	v30, v22, #20
	sri.4s	v30, v22, #12
	add.4s	v10, v30, v3
	eor.16b	v3, v10, v5
	tbl.16b	v5, { v3 }, v23
	add.4s	v17, v17, v5
	eor.16b	v22, v17, v30
	shl.4s	v3, v22, #25
	sri.4s	v3, v22, #7
	add.4s	v1, v1, v7
	eor.16b	v22, v1, v14
	rev32.8h	v22, v22
	add.4s	v19, v19, v22
	eor.16b	v7, v19, v7
	shl.4s	v30, v7, #20
	sri.4s	v30, v7, #12
	add.4s	v1, v30, v1
	eor.16b	v7, v1, v22
	tbl.16b	v7, { v7 }, v23
	add.4s	v19, v19, v7
	eor.16b	v22, v19, v30
	shl.4s	v30, v22, #25
	sri.4s	v30, v22, #7
	add.4s	v0, v0, v9
	add.4s	v0, v0, v30
	eor.16b	v4, v0, v4
	rev32.8h	v4, v4
	add.4s	v17, v17, v4
	eor.16b	v22, v17, v30
	shl.4s	v30, v22, #20
	sri.4s	v30, v22, #12
	add.4s	v0, v30, v0
	eor.16b	v4, v0, v4
	tbl.16b	v22, { v4 }, v23
	add.4s	v17, v17, v22
	eor.16b	v30, v17, v30
	shl.4s	v4, v30, #25
	sri.4s	v4, v30, #7
	add.4s	v6, v26, v6
	add.4s	v6, v13, v6
	eor.16b	v5, v6, v5
	rev32.8h	v5, v5
	add.4s	v19, v19, v5
	eor.16b	v30, v19, v13
	shl.4s	v13, v30, #20
	sri.4s	v13, v30, #12
	add.4s	v30, v6, v13
	eor.16b	v5, v30, v5
	tbl.16b	v5, { v5 }, v23
	add.4s	v6, v19, v5
	eor.16b	v19, v6, v13
	shl.4s	v13, v19, #25
	sri.4s	v13, v19, #7
	add.4s	v19, v18, v10
	eor.16b	v7, v19, v7
	rev32.8h	v7, v7
	add.4s	v2, v2, v7
	eor.16b	v18, v2, v18
	shl.4s	v10, v18, #20
	sri.4s	v10, v18, #12
	add.4s	v18, v19, v12
	add.4s	v18, v18, v10
	eor.16b	v7, v18, v7
	tbl.16b	v19, { v7 }, v23
	add.4s	v2, v2, v19
	eor.16b	v7, v2, v10
	shl.4s	v10, v7, #25
	sri.4s	v10, v7, #7
	add.4s	v1, v3, v1
	eor.16b	v7, v1, v20
	rev32.8h	v7, v7
	add.4s	v16, v16, v7
	eor.16b	v3, v16, v3
	shl.4s	v20, v3, #20
	sri.4s	v20, v3, #12
	add.4s	v3, v1, v20
	eor.16b	v1, v3, v7
	tbl.16b	v1, { v1 }, v23
	add.4s	v16, v16, v1
	eor.16b	v7, v16, v20
	shl.4s	v20, v7, #25
	sri.4s	v20, v7, #7
	add.4s	v0, v0, v29
	add.4s	v0, v0, v13
	eor.16b	v1, v0, v1
	rev32.8h	v1, v1
	add.4s	v2, v2, v1
	eor.16b	v7, v2, v13
	shl.4s	v13, v7, #20
	sri.4s	v13, v7, #12
	add.4s	v14, v0, v13
	eor.16b	v0, v14, v1
	tbl.16b	v0, { v0 }, v23
	add.4s	v7, v2, v0
	eor.16b	v1, v7, v13
	shl.4s	v13, v1, #25
	sri.4s	v13, v1, #7
	add.4s	v1, v30, v10
	eor.16b	v2, v1, v22
	rev32.8h	v2, v2
	add.4s	v16, v16, v2
	eor.16b	v22, v16, v10
	shl.4s	v30, v22, #20
	sri.4s	v30, v22, #12
	add.4s	v22, v1, v30
	eor.16b	v1, v22, v2
	tbl.16b	v2, { v1 }, v23
	add.4s	v1, v16, v2
	eor.16b	v16, v1, v30
	shl.4s	v30, v16, #25
	sri.4s	v30, v16, #7
	add.4s	v16, v18, v20
	eor.16b	v5, v16, v5
	rev32.8h	v5, v5
	add.4s	v17, v17, v5
	eor.16b	v18, v17, v20
	shl.4s	v20, v18, #20
	sri.4s	v20, v18, #12
	add.4s	v16, v16, v20
	eor.16b	v5, v16, v5
	tbl.16b	v18, { v5 }, v23
	add.4s	v5, v17, v18
	eor.16b	v17, v5, v20
	shl.4s	v20, v17, #25
	sri.4s	v20, v17, #7
	add.4s	v3, v4, v3
	eor.16b	v17, v3, v19
	rev32.8h	v17, v17
	add.4s	v6, v6, v17
	eor.16b	v4, v6, v4
	shl.4s	v19, v4, #20
	sri.4s	v19, v4, #12
	add.4s	v3, v3, v19
	eor.16b	v4, v3, v17
	tbl.16b	v4, { v4 }, v23
	add.4s	v6, v6, v4
	eor.16b	v17, v6, v19
	shl.4s	v19, v17, #25
	sri.4s	v19, v17, #7
	add.4s	v17, v14, v26
	add.4s	v17, v17, v19
	eor.16b	v2, v17, v2
	rev32.8h	v2, v2
	add.4s	v5, v5, v2
	eor.16b	v19, v5, v19
	shl.4s	v10, v19, #20
	sri.4s	v10, v19, #12
	add.4s	v17, v10, v17
	eor.16b	v2, v17, v2
	tbl.16b	v19, { v2 }, v23
	add.4s	v2, v5, v19
	eor.16b	v10, v2, v10
	shl.4s	v5, v10, #25
	sri.4s	v5, v10, #7
	add.4s	v22, v13, v22
	eor.16b	v18, v22, v18
	rev32.8h	v18, v18
	add.4s	v6, v6, v18
	eor.16b	v10, v6, v13
	shl.4s	v13, v10, #20
	sri.4s	v13, v10, #12
	add.4s	v22, v22, v13
	eor.16b	v18, v22, v18
	tbl.16b	v18, { v18 }, v23
	add.4s	v6, v6, v18
	eor.16b	v10, v6, v13
	shl.4s	v13, v10, #25
	sri.4s	v13, v10, #7
	add.4s	v16, v30, v16
	eor.16b	v4, v16, v4
	rev32.8h	v4, v4
	add.4s	v7, v7, v4
	eor.16b	v30, v7, v30
	shl.4s	v10, v30, #20
	sri.4s	v10, v30, #12
	add.4s	v16, v16, v9
	add.4s	v16, v16, v10
	eor.16b	v4, v16, v4
	tbl.16b	v30, { v4 }, v23
	add.4s	v4, v7, v30
	eor.16b	v7, v4, v10
	shl.4s	v10, v7, #25
	sri.4s	v10, v7, #7
	add.4s	v3, v20, v3
	eor.16b	v0, v3, v0
	rev32.8h	v0, v0
	add.4s	v1, v1, v0
	eor.16b	v7, v1, v20
	shl.4s	v20, v7, #20
	sri.4s	v20, v7, #12
	add.4s	v3, v3, v20
	eor.16b	v0, v3, v0
	tbl.16b	v0, { v0 }, v23
	add.4s	v1, v1, v0
	eor.16b	v7, v1, v20
	shl.4s	v20, v7, #25
	sri.4s	v20, v7, #7
	add.4s	v7, v17, v13
	eor.16b	v0, v7, v0
	rev32.8h	v0, v0
	add.4s	v17, v4, v0
	eor.16b	v4, v17, v13
	shl.4s	v13, v4, #20
	sri.4s	v13, v4, #12
	add.4s	v14, v7, v13
	eor.16b	v0, v14, v0
	tbl.16b	v21, { v0 }, v23
	add.4s	v7, v17, v21
	eor.16b	v0, v7, v13
	shl.4s	v17, v0, #25
	sri.4s	v17, v0, #7
	add.4s	v0, v22, v10
	eor.16b	v19, v0, v19
	rev32.8h	v19, v19
	add.4s	v1, v1, v19
	eor.16b	v22, v1, v10
	shl.4s	v10, v22, #20
	sri.4s	v10, v22, #12
	add.4s	v0, v0, v12
	add.4s	v13, v0, v10
	eor.16b	v0, v13, v19
	tbl.16b	v0, { v0 }, v23
	add.4s	v22, v1, v0
	eor.16b	v1, v22, v10
	shl.4s	v19, v1, #25
	sri.4s	v19, v1, #7
	add.4s	v1, v16, v20
	eor.16b	v16, v1, v18
	rev32.8h	v16, v16
	add.4s	v2, v2, v16
	eor.16b	v18, v2, v20
	shl.4s	v20, v18, #20
	sri.4s	v20, v18, #12
	add.4s	v18, v1, v20
	eor.16b	v1, v18, v16
	tbl.16b	v1, { v1 }, v23
	add.4s	v2, v2, v1
	eor.16b	v16, v2, v20
	shl.4s	v20, v16, #25
	sri.4s	v20, v16, #7
	add.4s	v3, v5, v3
	eor.16b	v16, v3, v30
	rev32.8h	v16, v16
	add.4s	v6, v6, v16
	eor.16b	v5, v6, v5
	shl.4s	v30, v5, #20
	sri.4s	v30, v5, #12
	add.4s	v3, v3, v29
	add.4s	v10, v3, v30
	eor.16b	v3, v10, v16
	tbl.16b	v16, { v3 }, v23
	add.4s	v3, v6, v16
	eor.16b	v5, v3, v30
	shl.4s	v6, v5, #25
	sri.4s	v6, v5, #7
	add.4s	v5, v14, v6
	eor.16b	v0, v5, v0
	rev32.8h	v0, v0
	add.4s	v2, v2, v0
	eor.16b	v6, v2, v6
	shl.4s	v30, v6, #20
	sri.4s	v30, v6, #12
	add.4s	v14, v30, v5
	eor.16b	v0, v14, v0
	tbl.16b	v4, { v0 }, v23
	add.4s	v5, v2, v4
	eor.16b	v2, v5, v30
	shl.4s	v0, v2, #25
	sri.4s	v0, v2, #7
	add.4s	v2, v17, v13
	eor.16b	v1, v2, v1
	rev32.8h	v1, v1
	add.4s	v6, v3, v1
	eor.16b	v3, v6, v17
	shl.4s	v17, v3, #20
	sri.4s	v17, v3, #12
	add.4s	v30, v2, v17
	eor.16b	v1, v30, v1
	tbl.16b	v3, { v1 }, v23
	add.4s	v1, v6, v3
	eor.16b	v2, v1, v17
	shl.4s	v17, v2, #25
	sri.4s	v17, v2, #7
	add.4s	v2, v19, v18
	eor.16b	v6, v2, v16
	rev32.8h	v6, v6
	add.4s	v7, v7, v6
	eor.16b	v16, v7, v19
	shl.4s	v18, v16, #20
	sri.4s	v18, v16, #12
	add.4s	v2, v2, v26
	add.4s	v19, v2, v18
	eor.16b	v2, v19, v6
	tbl.16b	v6, { v2 }, v23
	add.4s	v2, v7, v6
	eor.16b	v7, v2, v18
	shl.4s	v18, v7, #25
	sri.4s	v18, v7, #7
	add.4s	v7, v20, v10
	eor.16b	v16, v7, v21
	rev32.8h	v16, v16
	add.4s	v21, v22, v16
	eor.16b	v20, v21, v20
	shl.4s	v22, v20, #20
	sri.4s	v22, v20, #12
	add.4s	v20, v7, v22
	eor.16b	v7, v20, v16
	tbl.16b	v7, { v7 }, v23
	add.4s	v21, v21, v7
	eor.16b	v16, v21, v22
	shl.4s	v22, v16, #25
	sri.4s	v22, v16, #7
	add.4s	v16, v14, v17
	eor.16b	v7, v16, v7
	rev32.8h	v7, v7
	add.4s	v2, v2, v7
	eor.16b	v17, v2, v17
	shl.4s	v10, v17, #20
	sri.4s	v10, v17, #12
	add.4s	v16, v16, v12
	add.4s	v17, v16, v10
	eor.16b	v7, v17, v7
	tbl.16b	v16, { v7 }, v23
	add.4s	v2, v2, v16
	eor.16b	v7, v2, v10
	shl.4s	v10, v7, #25
	sri.4s	v10, v7, #7
	add.4s	v7, v30, v18
	eor.16b	v4, v7, v4
	rev32.8h	v4, v4
	add.4s	v21, v21, v4
	eor.16b	v18, v21, v18
	shl.4s	v30, v18, #20
	sri.4s	v30, v18, #12
	add.4s	v7, v7, v9
	add.4s	v18, v7, v30
	eor.16b	v4, v18, v4
	tbl.16b	v4, { v4 }, v23
	add.4s	v7, v21, v4
	eor.16b	v21, v7, v30
	shl.4s	v30, v21, #25
	sri.4s	v30, v21, #7
	add.4s	v19, v19, v22
	eor.16b	v3, v19, v3
	rev32.8h	v3, v3
	add.4s	v5, v5, v3
	eor.16b	v21, v5, v22
	shl.4s	v22, v21, #20
	sri.4s	v22, v21, #12
	add.4s	v19, v19, v22
	eor.16b	v3, v19, v3
	tbl.16b	v3, { v3 }, v23
	add.4s	v5, v5, v3
	eor.16b	v21, v5, v22
	shl.4s	v22, v21, #25
	sri.4s	v22, v21, #7
	add.4s	v20, v29, v20
	add.4s	v20, v0, v20
	eor.16b	v6, v20, v6
	rev32.8h	v6, v6
	add.4s	v1, v1, v6
	eor.16b	v0, v1, v0
	shl.4s	v21, v0, #20
	sri.4s	v21, v0, #12
	add.4s	v20, v20, v21
	eor.16b	v0, v20, v6
	tbl.16b	v13, { v0 }, v23
	add.4s	v1, v1, v13
	eor.16b	v0, v1, v21
	shl.4s	v6, v0, #25
	sri.4s	v6, v0, #7
	add.4s	v0, v17, v6
	eor.16b	v4, v0, v4
	rev32.8h	v4, v4
	add.4s	v5, v5, v4
	eor.16b	v6, v5, v6
	shl.4s	v17, v6, #20
	sri.4s	v17, v6, #12
	add.4s	v21, v17, v0
	eor.16b	v0, v21, v4
	tbl.16b	v4, { v0 }, v23
	add.4s	v6, v5, v4
	eor.16b	v5, v6, v17
	shl.4s	v0, v5, #25
	sri.4s	v0, v5, #7
	add.4s	v5, v10, v18
	eor.16b	v3, v5, v3
	rev32.8h	v3, v3
	add.4s	v1, v1, v3
	eor.16b	v17, v1, v10
	shl.4s	v18, v17, #20
	sri.4s	v18, v17, #12
	add.4s	v17, v5, v18
	eor.16b	v3, v17, v3
	tbl.16b	v5, { v3 }, v23
	add.4s	v1, v1, v5
	eor.16b	v3, v1, v18
	shl.4s	v18, v3, #25
	sri.4s	v18, v3, #7
	add.4s	v3, v30, v19
	eor.16b	v19, v3, v13
	rev32.8h	v19, v19
	add.4s	v2, v2, v19
	eor.16b	v30, v2, v30
	shl.4s	v10, v30, #20
	sri.4s	v10, v30, #12
	add.4s	v13, v3, v10
	eor.16b	v3, v13, v19
	tbl.16b	v3, { v3 }, v23
	add.4s	v2, v2, v3
	eor.16b	v19, v2, v10
	shl.4s	v10, v19, #25
	sri.4s	v10, v19, #7
	add.4s	v19, v22, v20
	eor.16b	v16, v19, v16
	rev32.8h	v16, v16
	add.4s	v7, v7, v16
	eor.16b	v20, v7, v22
	shl.4s	v22, v20, #20
	sri.4s	v22, v20, #12
	add.4s	v19, v19, v22
	eor.16b	v16, v19, v16
	tbl.16b	v16, { v16 }, v23
	add.4s	v20, v7, v16
	eor.16b	v7, v20, v22
	shl.4s	v14, v7, #25
	sri.4s	v14, v7, #7
	add.4s	v7, v21, v18
	eor.16b	v16, v7, v16
	rev32.8h	v16, v16
	add.4s	v2, v2, v16
	eor.16b	v18, v2, v18
	shl.4s	v21, v18, #20
	sri.4s	v21, v18, #12
	add.4s	v7, v7, v9
	add.4s	v18, v7, v21
	eor.16b	v7, v18, v16
	tbl.16b	v22, { v7 }, v23
	add.4s	v7, v2, v22
	eor.16b	v2, v7, v21
	shl.4s	v30, v2, #25
	sri.4s	v30, v2, #7
	add.4s	v2, v17, v10
	eor.16b	v4, v2, v4
	rev32.8h	v4, v4
	add.4s	v16, v20, v4
	eor.16b	v17, v16, v10
	shl.4s	v20, v17, #20
	sri.4s	v20, v17, #12
	add.4s	v2, v2, v26
	str	q26, [sp, #640]                 ; 16-byte Folded Spill
	add.4s	v17, v2, v20
	eor.16b	v2, v17, v4
	tbl.16b	v4, { v2 }, v23
	add.4s	v2, v16, v4
	eor.16b	v16, v2, v20
	shl.4s	v20, v16, #25
	sri.4s	v20, v16, #7
	add.4s	v16, v13, v12
	add.4s	v16, v16, v14
	eor.16b	v5, v16, v5
	rev32.8h	v5, v5
	add.4s	v6, v6, v5
	eor.16b	v21, v6, v14
	shl.4s	v10, v21, #20
	sri.4s	v10, v21, #12
	add.4s	v16, v16, v29
	add.4s	v16, v16, v10
	eor.16b	v5, v16, v5
	tbl.16b	v5, { v5 }, v23
	add.4s	v6, v6, v5
	eor.16b	v21, v6, v10
	shl.4s	v10, v21, #25
	sri.4s	v10, v21, #7
	add.4s	v19, v0, v19
	eor.16b	v3, v19, v3
	rev32.8h	v3, v3
	add.4s	v1, v1, v3
	eor.16b	v0, v1, v0
	shl.4s	v21, v0, #20
	sri.4s	v21, v0, #12
	add.4s	v19, v19, v21
	eor.16b	v0, v19, v3
	tbl.16b	v3, { v0 }, v23
	add.4s	v1, v1, v3
	eor.16b	v0, v1, v21
	shl.4s	v21, v0, #25
	sri.4s	v21, v0, #7
	add.4s	v0, v18, v21
	eor.16b	v4, v0, v4
	rev32.8h	v4, v4
	add.4s	v18, v6, v4
	eor.16b	v6, v18, v21
	shl.4s	v21, v6, #20
	sri.4s	v21, v6, #12
	add.4s	v13, v21, v0
	eor.16b	v0, v13, v4
	tbl.16b	v6, { v0 }, v23
	add.4s	v0, v18, v6
	eor.16b	v18, v0, v21
	shl.4s	v4, v18, #25
	sri.4s	v4, v18, #7
	add.4s	v17, v30, v17
	eor.16b	v5, v17, v5
	rev32.8h	v5, v5
	add.4s	v1, v1, v5
	eor.16b	v18, v1, v30
	shl.4s	v21, v18, #20
	sri.4s	v21, v18, #12
	add.4s	v17, v17, v21
	eor.16b	v5, v17, v5
	tbl.16b	v5, { v5 }, v23
	add.4s	v1, v1, v5
	eor.16b	v18, v1, v21
	shl.4s	v21, v18, #25
	sri.4s	v21, v18, #7
	add.4s	v16, v20, v16
	eor.16b	v3, v16, v3
	rev32.8h	v3, v3
	add.4s	v7, v7, v3
	eor.16b	v18, v7, v20
	shl.4s	v20, v18, #20
	sri.4s	v20, v18, #12
	add.4s	v16, v16, v20
	eor.16b	v3, v16, v3
	tbl.16b	v30, { v3 }, v23
	add.4s	v3, v7, v30
	eor.16b	v7, v3, v20
	shl.4s	v18, v7, #25
	sri.4s	v18, v7, #7
	add.4s	v7, v10, v19
	eor.16b	v19, v7, v22
	rev32.8h	v19, v19
	add.4s	v2, v2, v19
	eor.16b	v20, v2, v10
	shl.4s	v22, v20, #20
	sri.4s	v22, v20, #12
	add.4s	v7, v7, v29
	add.4s	v20, v7, v22
	eor.16b	v7, v20, v19
	tbl.16b	v7, { v7 }, v23
	add.4s	v2, v2, v7
	eor.16b	v19, v2, v22
	shl.4s	v10, v19, #25
	sri.4s	v10, v19, #7
	add.4s	v19, v13, v21
	eor.16b	v7, v19, v7
	rev32.8h	v7, v7
	add.4s	v3, v3, v7
	eor.16b	v21, v3, v21
	shl.4s	v22, v21, #20
	sri.4s	v22, v21, #12
	add.4s	v19, v19, v26
	add.4s	v19, v19, v22
	eor.16b	v7, v19, v7
	tbl.16b	v13, { v7 }, v23
	add.4s	v27, v3, v13
	eor.16b	v21, v27, v22
	shl.4s	v7, v21, #25
	sri.4s	v7, v21, #7
	add.4s	v17, v17, v12
	add.4s	v17, v17, v18
	eor.16b	v6, v17, v6
	rev32.8h	v21, v6
	add.4s	v2, v2, v21
	eor.16b	v6, v2, v18
	shl.4s	v18, v6, #20
	sri.4s	v18, v6, #12
	add.4s	v6, v17, v18
	eor.16b	v17, v6, v21
	tbl.16b	v17, { v17 }, v23
	add.4s	v14, v2, v17
	eor.16b	v2, v14, v18
	shl.4s	v22, v2, #25
	sri.4s	v22, v2, #7
	add.4s	v2, v16, v9
	add.4s	v2, v2, v10
	eor.16b	v5, v2, v5
	rev32.8h	v5, v5
	add.4s	v16, v0, v5
	eor.16b	v0, v16, v10
	shl.4s	v18, v0, #20
	sri.4s	v18, v0, #12
	ldr	q0, [sp, #784]                  ; 16-byte Folded Reload
	add.4s	v21, v0, v25
	add.4s	v3, v2, v18
	eor.16b	v2, v3, v5
	tbl.16b	v10, { v2 }, v23
	add.4s	v2, v16, v10
	eor.16b	v5, v2, v18
	shl.4s	v25, v5, #25
	sri.4s	v25, v5, #7
	eor.16b	v5, v21, v15
	shl.4s	v28, v5, #25
	sri.4s	v28, v5, #7
	add.4s	v5, v4, v20
	eor.16b	v16, v5, v30
	rev32.8h	v16, v16
	add.4s	v18, v1, v16
	eor.16b	v1, v18, v4
	shl.4s	v4, v1, #20
	sri.4s	v4, v1, #12
	add.4s	v26, v5, v4
	eor.16b	v5, v26, v16
	tbl.16b	v20, { v5 }, v23
	add.4s	v16, v18, v20
	eor.16b	v4, v16, v4
	shl.4s	v5, v4, #25
	sri.4s	v5, v4, #7
	ldr	q0, [sp, #672]                  ; 16-byte Folded Reload
	eor.16b	v4, v0, v24
	shl.4s	v18, v4, #25
	sri.4s	v18, v4, #7
	add.4s	v4, v19, v5
	eor.16b	v17, v4, v17
	rev32.8h	v17, v17
	add.4s	v2, v2, v17
	eor.16b	v5, v2, v5
	shl.4s	v19, v5, #20
	sri.4s	v19, v5, #12
	ldr	q0, [sp, #832]                  ; 16-byte Folded Reload
	add.4s	v15, v0, v18
	ldr	q0, [sp, #800]                  ; 16-byte Folded Reload
	eor.16b	v5, v15, v0
	rev32.8h	v24, v5
	add.4s	v1, v21, v24
	eor.16b	v5, v1, v18
	shl.4s	v0, v5, #20
	sri.4s	v0, v5, #12
	add.4s	v18, v19, v4
	eor.16b	v4, v18, v17
	tbl.16b	v30, { v4 }, v23
	add.4s	v2, v2, v30
	str	q2, [sp, #832]                  ; 16-byte Folded Spill
	eor.16b	v2, v2, v19
	shl.4s	v19, v2, #25
	sri.4s	v19, v2, #7
	add.4s	v5, v0, v15
	eor.16b	v4, v5, v24
	tbl.16b	v15, { v4 }, v23
	add.4s	v1, v1, v15
	str	q1, [sp, #880]                  ; 16-byte Folded Spill
	eor.16b	v0, v1, v0
	shl.4s	v21, v0, #25
	sri.4s	v21, v0, #7
	add.4s	v0, v7, v6
	eor.16b	v1, v0, v10
	rev32.8h	v1, v1
	add.4s	v6, v16, v1
	eor.16b	v7, v6, v7
	shl.4s	v16, v7, #20
	sri.4s	v16, v7, #12
	add.4s	v0, v0, v12
	ldr	q2, [sp, #752]                  ; 16-byte Folded Reload
	eor.16b	v17, v11, v2
	add.4s	v11, v0, v16
	eor.16b	v0, v11, v1
	tbl.16b	v7, { v0 }, v23
	add.4s	v0, v6, v7
	str	q0, [sp, #896]                  ; 16-byte Folded Spill
	eor.16b	v0, v0, v16
	shl.4s	v24, v0, #25
	sri.4s	v24, v0, #7
	tbl.16b	v16, { v17 }, v23
	mov.16b	v17, v23
	ldr	q0, [sp, #768]                  ; 16-byte Folded Reload
	add.4s	v0, v0, v16
	str	q0, [sp, #912]                  ; 16-byte Folded Spill
	eor.16b	v0, v0, v8
	shl.4s	v4, v0, #25
	sri.4s	v4, v0, #7
	add.4s	v0, v29, v3
	add.4s	v0, v22, v0
	eor.16b	v1, v0, v20
	rev32.8h	v1, v1
	add.4s	v3, v27, v1
	eor.16b	v20, v3, v22
	shl.4s	v27, v20, #20
	sri.4s	v27, v20, #12
	ldr	q2, [sp, #720]                  ; 16-byte Folded Reload
	ldr	q6, [sp, #656]                  ; 16-byte Folded Reload
	eor.16b	v20, v6, v2
	add.4s	v8, v0, v27
	eor.16b	v0, v8, v1
	tbl.16b	v22, { v0 }, v23
	add.4s	v10, v3, v22
	eor.16b	v0, v10, v27
	shl.4s	v12, v0, #25
	sri.4s	v12, v0, #7
	tbl.16b	v1, { v20 }, v23
	str	q1, [sp, #800]                  ; 16-byte Folded Spill
	ldr	q0, [sp, #736]                  ; 16-byte Folded Reload
	add.4s	v20, v0, v1
	eor.16b	v1, v20, v31
	shl.4s	v3, v1, #25
	sri.4s	v3, v1, #7
	add.4s	v1, v25, v26
	eor.16b	v26, v1, v13
	rev32.8h	v26, v26
	add.4s	v27, v14, v26
	eor.16b	v25, v27, v25
	shl.4s	v29, v25, #20
	sri.4s	v29, v25, #12
	ldr	q0, [sp, #816]                  ; 16-byte Folded Reload
	add.4s	v25, v28, v0
	ldp	q0, q2, [sp, #848]              ; 32-byte Folded Reload
	eor.16b	v31, v25, v2
	rev32.8h	v13, v31
	add.4s	v2, v0, v13
	eor.16b	v23, v2, v28
	shl.4s	v0, v23, #20
	sri.4s	v0, v23, #12
	add.4s	v31, v1, v29
	eor.16b	v1, v31, v26
	tbl.16b	v23, { v1 }, v17
	add.4s	v27, v27, v23
	eor.16b	v1, v27, v29
	shl.4s	v14, v1, #25
	sri.4s	v14, v1, #7
	add.4s	v29, v25, v0
	eor.16b	v1, v29, v13
	tbl.16b	v25, { v1 }, v17
	add.4s	v6, v2, v25
	eor.16b	v0, v6, v0
	shl.4s	v2, v0, #25
	sri.4s	v2, v0, #7
	add.4s	v1, v18, v24
	eor.16b	v18, v1, v23
	rev32.8h	v18, v18
	add.4s	v23, v10, v18
	eor.16b	v24, v23, v24
	shl.4s	v26, v24, #20
	sri.4s	v26, v24, #12
	add.4s	v10, v5, v4
	eor.16b	v5, v10, v25
	rev32.8h	v25, v5
	add.4s	v13, v20, v25
	eor.16b	v5, v13, v4
	shl.4s	v0, v5, #20
	sri.4s	v0, v5, #12
	add.4s	v24, v1, v26
	eor.16b	v1, v24, v18
	tbl.16b	v1, { v1 }, v17
	str	q1, [sp, #848]                  ; 16-byte Folded Spill
	add.4s	v20, v23, v1
	eor.16b	v1, v20, v26
	shl.4s	v26, v1, #25
	sri.4s	v26, v1, #7
	add.4s	v1, v10, v0
	str	q1, [sp, #816]                  ; 16-byte Folded Spill
	eor.16b	v1, v1, v25
	tbl.16b	v1, { v1 }, v17
	str	q1, [sp, #864]                  ; 16-byte Folded Spill
	add.4s	v25, v13, v1
	eor.16b	v0, v25, v0
	shl.4s	v23, v0, #25
	sri.4s	v23, v0, #7
	add.4s	v0, v11, v9
	add.4s	v0, v0, v12
	eor.16b	v1, v0, v30
	rev32.8h	v1, v1
	add.4s	v27, v27, v1
	eor.16b	v30, v27, v12
	shl.4s	v9, v30, #20
	sri.4s	v9, v30, #12
	ldr	q4, [sp, #704]                  ; 16-byte Folded Reload
	add.4s	v12, v4, v3
	eor.16b	v30, v12, v15
	rev32.8h	v15, v30
	add.4s	v4, v6, v15
	eor.16b	v3, v4, v3
	shl.4s	v30, v3, #20
	sri.4s	v30, v3, #12
	add.4s	v10, v0, v9
	eor.16b	v0, v10, v1
	tbl.16b	v5, { v0 }, v17
	add.4s	v13, v27, v5
	eor.16b	v0, v13, v9
	shl.4s	v11, v0, #25
	sri.4s	v11, v0, #7
	add.4s	v12, v12, v30
	eor.16b	v0, v12, v15
	tbl.16b	v18, { v0 }, v17
	add.4s	v1, v4, v18
	eor.16b	v4, v1, v30
	shl.4s	v9, v4, #25
	sri.4s	v9, v4, #7
	ldr	q0, [sp, #640]                  ; 16-byte Folded Reload
	add.4s	v4, v8, v0
	add.4s	v4, v4, v14
	eor.16b	v27, v4, v7
	rev32.8h	v27, v27
	ldr	q0, [sp, #832]                  ; 16-byte Folded Reload
	add.4s	v28, v0, v27
	eor.16b	v30, v28, v14
	shl.4s	v8, v30, #20
	sri.4s	v8, v30, #12
	ldr	q0, [sp, #688]                  ; 16-byte Folded Reload
	add.4s	v30, v0, v2
	eor.16b	v16, v30, v16
	rev32.8h	v16, v16
	ldr	q0, [sp, #880]                  ; 16-byte Folded Reload
	add.4s	v14, v0, v16
	eor.16b	v2, v14, v2
	shl.4s	v15, v2, #20
	sri.4s	v15, v2, #12
	add.4s	v2, v4, v8
	eor.16b	v4, v2, v27
	tbl.16b	v4, { v4 }, v17
	add.4s	v27, v28, v4
	eor.16b	v28, v27, v8
	shl.4s	v8, v28, #25
	sri.4s	v8, v28, #7
	add.4s	v28, v30, v15
	eor.16b	v16, v28, v16
	tbl.16b	v16, { v16 }, v17
	add.4s	v30, v14, v16
	eor.16b	v14, v30, v15
	shl.4s	v15, v14, #25
	sri.4s	v15, v14, #7
	add.4s	v31, v19, v31
	eor.16b	v22, v31, v22
	rev32.8h	v22, v22
	ldr	q0, [sp, #896]                  ; 16-byte Folded Reload
	add.4s	v7, v0, v22
	eor.16b	v19, v7, v19
	shl.4s	v14, v19, #20
	sri.4s	v14, v19, #12
	add.4s	v19, v21, v29
	ldr	q0, [sp, #800]                  ; 16-byte Folded Reload
	eor.16b	v6, v19, v0
	rev32.8h	v6, v6
	ldr	q0, [sp, #912]                  ; 16-byte Folded Reload
	add.4s	v29, v0, v6
	eor.16b	v21, v29, v21
	shl.4s	v0, v21, #20
	sri.4s	v0, v21, #12
	add.4s	v21, v31, v14
	eor.16b	v22, v21, v22
	tbl.16b	v22, { v22 }, v17
	add.4s	v7, v7, v22
	eor.16b	v31, v7, v14
	shl.4s	v14, v31, #25
	sri.4s	v14, v31, #7
	add.4s	v19, v19, v0
	eor.16b	v6, v19, v6
	tbl.16b	v6, { v6 }, v17
	add.4s	v29, v29, v6
	eor.16b	v0, v29, v0
	shl.4s	v31, v0, #25
	sri.4s	v31, v0, #7
	eor.16b	v3, v27, v24
	eor.16b	v27, v7, v10
	eor.16b	v0, v20, v2
	eor.16b	v24, v21, v13
	eor.16b	v2, v14, v5
	eor.16b	v26, v26, v4
	eor.16b	v4, v11, v22
	mov.16b	v22, v0
	ldr	q0, [sp, #848]                  ; 16-byte Folded Reload
	eor.16b	v7, v8, v0
	ldr	q0, [sp, #816]                  ; 16-byte Folded Reload
	eor.16b	v13, v30, v0
	eor.16b	v20, v29, v12
	eor.16b	v12, v25, v28
	eor.16b	v29, v19, v1
	mov.16b	v19, v17
	eor.16b	v25, v31, v18
	eor.16b	v31, v23, v16
	mov.16b	v23, v27
	mov.16b	v27, v2
	eor.16b	v28, v9, v6
	ldr	q0, [sp, #864]                  ; 16-byte Folded Reload
	eor.16b	v30, v15, v0
	b	LBZBB0_2
LBZBB0_8:
	add	sp, sp, #944
	ldp	x29, x30, [sp, #144]            ; 16-byte Folded Reload
	ldp	x20, x19, [sp, #128]            ; 16-byte Folded Reload
	ldp	x22, x21, [sp, #112]            ; 16-byte Folded Reload
	ldp	x24, x23, [sp, #96]             ; 16-byte Folded Reload
	ldp	x26, x25, [sp, #80]             ; 16-byte Folded Reload
	ldp	x28, x27, [sp, #64]             ; 16-byte Folded Reload
	ldp	d9, d8, [sp, #48]               ; 16-byte Folded Reload
	ldp	d11, d10, [sp, #32]             ; 16-byte Folded Reload
	ldp	d13, d12, [sp, #16]             ; 16-byte Folded Reload
	ldp	d15, d14, [sp], #160            ; 16-byte Folded Reload
LBZBB0_9:
	ret
	.loh AdrpLdr	LBZloh0, LBZloh1
	.cfi_endproc
                                        ; -- End function
.subsections_via_symbols
