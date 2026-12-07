> **Superseded 2026-12-05.** Most entries below are deleted or kept by decision (commits 65bbe88, df6acb7).
> Do not act on this list; re-run liveness on the current tree instead.

# Dead-code candidates (for user review; NOT applied)

Generated 2026-12-04 from proto/liveness.tsv (oleans built 15:56–16:31; roots: corollary_profileAll,
corollary_profileAll_both, capstone_profileAll128, CommittedVerifier public theorems) joined with the
scratchpad declaration parser (code lines, ±15%). "stale" = the source file changed after 16:31, so
re-run proto/Liveness.lean before acting. Statement tests and negative controls are dead by design:
move them out of the trusted path rather than delete them (W25).
Total: 4300 code lines across the buckets below.

**Update 22:34:** entries marked "gone" (152 declarations, 960 code lines) are no longer declared in the
current working-tree file, by name lookup (W55). A concurrent session deleted, moved or renamed them.


## candidate dead code: 513 declarations, 2635 code lines

- Zook/Char2/Capstone/TargetsRev2.lean (stale): 240 lines. `asTerminal`:239 (4), `level`:576 (3, gone), `aux`:581 (3, gone), `level0`:586 (4, gone), `step`:592 (3, gone), `radDC`:597 (2, gone), `closeBridge`:610 (3), `injOfU`:626 (1), `queryLaw`:636 (3, gone), `zetaLaw`:640 (5, gone), `switchIff`:680 (8), `rawOfPAD`:800 (6, gone), `rawOfPADAux`:808 (7, gone), `pair0`:823 (4), `placeNextInv`:832 (4), `eqwFold`:841 (2), `blinderLin`:844 (3), `degree3`:932 (5), `frontHat`:973 (2), `foldHat`:975 (2), `frontBij`:987 (3), `foldBij`:990 (3), `eps`:1006 (6), `foldRoot`:1024 (6), `I5`:1055 (5), `stageEnd`:1076 (5), `sm3Bij`:1184 (2), `frontBij`:1194 (3), `qSpec`:1219 (10), `lread`:1380 (4, gone), `mono`:1392 (3, gone), `frontAlphaOf`:1417 (4), `IsFoldRound`:1439 (2), `agree`:1516 (8), `access`:1526 (5), `LeafCert`:1611 (52, gone), `decl`:1732 (2), `dom`:1735 (2), `just`:1738 (5, gone), `pow2`:1796 (1), `C00spec`:1799 (3), `C00enc`:1807 (3), `C01`:1815 (7), `C02`:1824 (3, gone), `C08`:1836 (3, gone), `V04general`:1863 (5), `smrExps`:1877 (1), `RSAdmissible`:1880 (2), `admissibleN`:1887 (2), `idx0`:2065 (1), `prover0`:2066 (1), `verifier0`:2067 (1), `κ0`:2068 (1), `C0`:2069 (1), `dec0`:2070 (1)
- Zook/Char2/Capstone/Work/P03.lean: 179 lines. `preP03`:55 (6), `preP02`:63 (6), `shE`:86 (1), `ell_zero`:88 (1), `rounds_shE`:90 (1), `kind2`:92 (1), `kind3`:93 (1), `kind4`:94 (1), `kind5`:95 (1), `blindIdx_shE`:97 (2), `idCode`:104 (1), `enc_idCode`:106 (10), `uhyps_idCode`:119 (21), `chalOf`:144 (11), `fieldVal`:157 (5), `asField_chalOf`:163 (3), `ρ0`:168 (1), `c0`:171 (1), `fch_ρ0`:179 (6), `cell_honest`:187 (8), `cellD_prover`:197 (10), `fin0_eq`:208 (1), `alpha_subsingleton`:210 (2), `frontRun_len_zero`:214 (3), `f2H_c0`:219 (6), `W2w_honest`:229 (12), `muBatch_honest`:244 (55), `sat_zero`:301 (2)
- Zook/Char2/Capstone/Work/F03.lean: 154 lines. `toArkMatrices_apply`:62 (4), `rowIndex`:84 (2), `rowIndex_inl_val`:96 (3), `rowIndex_inr_val`:100 (3), `padMatrices_rowIndex_colIndex`:151 (19), `pow2_relation_iff`:258 (5), `pow2Encoding`:265 (4), `cubeIndex_symm_val`:279 (3), `cubeIndex_symm_zero`:284 (3), `withOne`:333 (1), `withOne_zero`:335 (1), `withOne_succ`:337 (1), `eq_withOne_tail_iff`:340 (2), `constCol`:344 (1), `dropConst`:347 (2), `homogenize`:351 (2), `dropConst_homogenize`:354 (3), `constCol_homogenize`:358 (2), `homogenize_dropConst`:361 (6), `mulVec_cons`:370 (7), `AffineR1CS`:379 (7), `AffineR1CS.Sat`:387 (4), `AffineR1CS.toR1CS`:393 (3), `AffineR1CS.ofR1CS`:398 (3), `AffineR1CS.ofR1CS_toR1CS`:402 (3), `AffineR1CS.toR1CS_ofR1CS`:406 (3), `sat_cons_iff`:413 (7), `sat_withOne_iff`:422 (5), `toR1CS_sat_iff`:428 (4), `affineEncoding`:435 (8), `sat_of_pinned_iff`:445 (5), `pin_required`:454 (9), `colIndex_const_val`:465 (3), `z_pad_const`:470 (4), `pow2_const_cube`:476 (7), `affine_pow2_relation_iff`:486 (5)
- Zook/Char2/Capstone/Work/M02.lean: 151 lines. `qOfChal_switch`:96 (5), `qOfChal_terminal`:102 (5), `chalAt_val`:153 (3), `qSpec_holds`:201 (24), `hidden`:590 (1), `roundEntries`:645 (3, gone), `history`:653 (2), `length_roundEntries`:656 (3, gone), `history_length`:661 (6, gone), `mem_history_cell`:668 (11, gone), `mem_history_chal`:680 (8, gone), `entryAnswer`:692 (4, gone), `answersOfHistory`:698 (3), `histAnswers`:703 (3), `entryAnswer_some`:707 (10, gone), `answersOfHistory_history`:719 (21, gone), `fillOf`:756 (2), `agreeOn_fill`:759 (4, gone), `projectView`:770 (4), `run_history`:776 (5), `view_eq_projectView`:784 (9), `simOf_eq_projectView`:795 (8), `LedgerRow`:813 (7)
- Zook/Char2/Capstone/Work/F07.lean (stale): 147 lines. `zmod_two_no_non_bit`:44 (1), `generic_ark_relation_accepts_nonboolean_witness`:66 (8), `generic_pow2_relation_accepts_nonboolean_witness`:76 (10), `generic_ark_public_binding`:95 (5), `zmod_two_rejects_nonboolean`:113 (4), `condProb_mono`:121 (7, gone), `pullbackIOP`:135 (5, gone), `pullbackState`:142 (7, gone), `complete_pullback`:150 (6, gone), `knowledgeSound_pullback`:157 (13, gone), `zeroKnowledge_pullback`:171 (8, gone), `queryComplexity_pullback`:180 (4, gone), `pullbackModel`:195 (19, gone), `completeness_pullbackModel`:218 (8, gone), `knowledgeSoundness_pullbackModel`:227 (9, gone), `honestVerifierZK_pullbackModel`:237 (8, gone), `queryBound_pullbackModel`:246 (2, gone), `boundsValid_pullbackModel`:249 (2, gone), `capstone_pullbackModel`:252 (11, gone), `capstone_pullbackModel_of_encoding`:266 (4, gone), `affineModelOfCandidate`:290 (3), `capstone_affineModelOfCandidate`:294 (3)
- Zook/Char2/Capstone/Work/C00.lean (stale): 139 lines. `log_pow2`:85 (2), `c00spec`:89 (4), `c00enc`:95 (5), `encL`:109 (6), `encL_apply`:116 (2), `encInterL`:120 (7), `encInterL_apply`:128 (2), `assemble`:139 (7), `assemble_bodyPos`:147 (4), `assemble_padPos`:152 (4), `assemble_carriedPos`:157 (7), `colSplit`:167 (23), `colSplit_symm_apply`:191 (2, gone), `colSplit_apply`:194 (2, gone), `auxSrc`:198 (1), `K2_eq`:200 (2), `auxSrcPos`:203 (2), `auxAssemble`:207 (5), `auxAssemble_w2PadPos`:213 (4), `auxAssemble_auxSrcPos`:218 (6), `auxSplit`:226 (15), `auxSplit_symm_apply`:242 (2, gone), `levelEncSplit`:253 (3), `levelEncSplit_affine`:259 (4), `auxEncSplit`:265 (3), `enc_rsFam_eq_transform`:332 (7), `enc_rsFam_eq_transform_zeroExtend`:342 (8)
- Zook/Char2/Capstone/Work/R05.lean: 124 lines. `frontHat_endpoints`:74 (2), `foldHat_endpoints`:77 (2), `frontStep_eq_coeffs`:83 (10), `foldStep_eq_coeffs`:95 (10), `front_holds`:121 (2), `fold_holds`:125 (2), `frontHat_inj`:131 (30), `foldHat_inj`:163 (20), `frontBij_of`:185 (7), `foldBij_of`:194 (7), `bij_of`:203 (2), `frontBij_iff`:217 (14), `foldBij_iff`:233 (14), `bij_iff`:249 (2)
- Zook/Char2/Capstone/Work/C07.lean: 122 lines. `sum_triCoeffs`:131 (31, gone), `msgPoly_novelCoeffs`:187 (4), `dc_unique`:208 (5), `decAll_of_decSpec_some`:248 (5), `close_one_iff`:255 (10), `eq_decSpec_of_dc`:268 (34), `bwDecCol_sound`:390 (6), `bwDecCol_eq_some_iff`:398 (5), `bwDecCol_eq_none_iff`:405 (16), `bwDecCol_eq_decSpec`:423 (6)
- Zook/Char2/Capstone/Work/I06.lean (stale): 112 lines. `ceChal`:1053 (12), `ce_maskSum`:1066 (3), `ce_front`:1070 (2), `cePf`:1074 (2), `ceRho`:1078 (2), `cell_ce`:1081 (3), `cell_ce_two`:1085 (10), `frontRun_ones`:1096 (8), `decSpec_zero`:1106 (6), `msgCell_zero`:1113 (3), `frontMask_zero`:1117 (3), `PhiLam_zero`:1121 (4), `prob_pos_of`:1126 (5), `codeK0`:1233 (5), `bId`:1245 (1), `codeId`:1248 (21), `shBad`:1271 (3), `ell_zero`:1275 (1), `caAll`:1284 (1), `codeHyps_shBad`:1286 (12), `decColBad`:1300 (1), `dc_shBad`:1302 (4)
- Zook/Char2/Capstone/Work/M05.lean (stale): 111 lines. `constCode`:783 (1), `pad_le_one`:786 (18), `constCode_padHyps`:806 (9), `const_rows_eq`:817 (10), `extra_row_leaks`:834 (26), `asTerminal_cast`:861 (5), `exists_chal_last`:869 (21), `unif_needs_budget`:895 (21)
- Zook/Char2/Capstone/Work/P01.lean: 109 lines. `readList`:119 (1), `verifier_eq`:121 (2), `readSet_verifier`:439 (3), `run_verifier_snd`:444 (5), `blindIdx_pos`:493 (1), `blindIdx_lt_rounds`:495 (2), `termIdx_eq_blind`:498 (2), `jB`:502 (2), `posMu`:506 (4), `muOnly`:512 (1), `cell_muOnly_ne`:514 (8), `cell_muOnly_mu`:523 (9), `muOnly_agree`:534 (4), `foldsN_zero`:539 (4), `word_muOnly`:545 (9), `gamma0`:556 (1), `run0`:558 (3), `decisionCore_muOnly`:563 (34), `decisionCore_nonconst`:600 (9), `verifier_nonconst`:611 (5)
- Zook/Char2/Capstone/Work/F04.lean (stale): 75 lines. `levelAdm_get`:45 (2, gone), `levelAdm_level0`:60 (2, gone), `levelAdm_one_le_body`:92 (1, gone), `levelAdm_agreeA_add`:98 (2, gone), `aux_K2_le_n2`:103 (1, gone), `aux_one_le_t2`:105 (1, gone), `aux_t2_le_κ2`:106 (1, gone), `aux_capacity`:108 (2, gone), `q_le_N1`:110 (1, gone), `level0_q_le`:113 (3, gone), `level_holds`:119 (3, gone), `aux_holds`:123 (2, gone), `level0_holds`:126 (2, gone), `step_holds`:129 (3, gone), `radDC_holds`:133 (2, gone), `galoisBeta`:212 (3), `galoisBeta_indep`:216 (13), `adm_shapeS2`:231 (1), `paramsS2`:234 (6), `params_nonempty`:241 (1), `rsParamsS2`:244 (9), `rsParams_nonempty`:254 (1), `shapeS2_rs128`:257 (1), `shapeS2_rsAux128`:258 (2), `rsParamsS2_128`:262 (9), `rsParams128_nonempty`:272 (1)
- Zook/Char2/Capstone/Work/P04.lean: 72 lines. `preP04`:484 (9), `view_cell`:508 (4), `honest_mu`:514 (13), `kind6`:536 (1), `honest_u2`:539 (11), `gamma_ρ0`:551 (2), `psi_mu`:555 (32)
- Zook/Char2/Capstone/Work/H00.lean (stale): 70 lines. `named_extractor`:135 (19, gone), `named`:192 (11, gone), `capstone_zookModelCA`:205 (7, gone), `capstone_zookModel`:214 (7, gone), `named_mode`:223 (11, gone), `capstone_rs`:299 (5, gone), `capstone_zookModel128`:317 (5, gone), `capstone_zookModel128'`:324 (5, gone)
- Zook/Char2/Capstone/Work/M01.lean (stale): 68 lines. `sm3Bij_holds`:416 (2), `frontInvN`:427 (7, gone), `frontObsInv`:436 (2, gone), `coin_frontObsInv`:439 (3, gone), `frontInvN_zero`:443 (5, gone), `frontInvN_one`:449 (4, gone), `frontInvN_two`:454 (5, gone), `frontInvN_succ`:460 (9, gone), `frontObs_frontObsInv`:474 (29, gone), `frontBij_holds`:542 (2)
- Zook/Char2/Capstone/InterfacesRev2.lean: 59 lines. `NonzeroChal`:40 (1), `w2PadPos`:430 (2), `foldAll`:517 (5), `eqw`:523 (2), `firstWord`:576 (4), `extractVia`:581 (3), `extractVia_reads_only_first`:585 (6), `readBound`:615 (3), `oracleCells`:619 (3), `shapeB0`:685 (3), `shapeS2`:689 (4), `shapeN12`:696 (4), `ell_one_one`:701 (1), `N1_one_one`:702 (1), `shapeB0_adm`:704 (1), `shapeS2_adm`:705 (1), `shapeN12_adm`:706 (1), `shapeS2_rs`:707 (1), `shapeS2_rsAux`:708 (1), `rounds_shapeS2`:711 (2), `schedule_shapeS2`:714 (3), `GF8`:718 (1), `paramsGeneric`:727 (6)
- Zook/Char2/Capstone/Work/F05.lean: 53 lines. `exSys`:26 (7), `exSys_sat_iff`:35 (6), `bit_iff`:43 (8), `withOne_one_coords`:52 (3), `exSys_sat_withOne_iff`:57 (4), `bit_coordinate_boolean`:63 (3), `free_coordinate_arbitrary`:69 (3), `public_binding`:75 (7), `unpinned_loses_binding`:85 (3), `exists_non_bit`:92 (9)
- Zook/Char2/Capstone/TargetsProfiles.lean: 50 lines. `smr24`:42 (4), `v32_20`:62 (4), `smr16_adm`:68 (1), `smr20_adm`:69 (1), `smr24_adm`:70 (1), `smr24fb_adm`:71 (1), `v32_20_adm`:72 (1), `smr16_rs`:74 (1), `smr20_rs`:75 (1), `smr24_rs`:76 (1), `smr24fb_rs`:77 (1), `v32_20_rs`:78 (1), `smr20_termA`:102 (1), `smr24_termA`:104 (1), `smr16_rounds`:107 (1), `smr20_rounds`:108 (1), `smr24_rounds`:109 (1), `smr16_reads`:110 (1), `smr20_reads`:111 (1), `smr24_reads`:112 (1), `smr24fb_reads`:113 (1), `v32_20_reads`:114 (1), `ell_16`:121 (2), `ell_20`:123 (2), `ell_24`:125 (2), `N1_20`:127 (1), `log2Nat`:131 (3), `log2Q`:134 (1), `cf1`:135 (1), `cfb`:136 (1), `rsParams20`:174 (9)
- Zook/Char2/Capstone/Work/F02.lean: 48 lines. `RelEncoding`:51 (7), `of_rel`:64 (2, gone), `dec_rel`:69 (2, gone), `exists_iff`:73 (2, gone), `statementEquiv`:125 (6), `ofArkWitness_toArkWitness`:138 (2), `squareEncoding`:234 (9), `unpadStatement`:276 (3), `unpadStatement_padStatement`:298 (6), `paddedEncoding`:306 (9)
- Zook/Char2/Capstone/Work/C09.lean (stale): 47 lines. `pair0_holds`:39 (1), `placeNextInv_holds`:75 (6), `blinderLin_holds`:88 (3), `foldAll_add`:113 (10), `foldAll_smul`:124 (10), `foldAllLin`:136 (4), `eqwFold_holds`:142 (13)
- Zook/Char2/Schedule.lean: 46 lines. `Parameters`:14 (6), `packedWords`:25 (1), `sourceElements`:27 (2), `productElements`:30 (1), `squareElements`:31 (1), `sourceDegreeBound`:34 (1), `productDegreeBound`:35 (1), `squareDegreeBound`:36 (1), `challengeAfter`:63 (5), `schedule`:72 (5), `schedule_length`:78 (3), `codewordOracleCount`:85 (1), `codewordReads`:86 (1), `responseCoefficients`:90 (2), `scalarMessages`:96 (2), `explicitFieldElements`:99 (2), `totalFieldSymbolsRead`:105 (2), `codeword_reads_six`:108 (1), `scalar_message_count`:110 (4), `openingBytes`:117 (1), `proofBytes`:124 (3)
- Zook/Char2/Capstone/Work/R07.lean (stale): 39 lines. `pair0_holds`:265 (1), `I5_holds`:435 (3), `stageEnd_holds`:481 (35)
- Zook/Char2/Capstone/Work/S05.lean: 39 lines. `accept_EB`:73 (8), `accept_original`:86 (16), `acceptAll`:111 (1), `constFalse`:114 (2), `chainBad_constFalse`:117 (4), `unsatCS`:138 (4), `unsatCS_unsat`:143 (4)
- Zook/Char2/Capstone/Work/M04.lean: 34 lines. `avg_comp_of_uniform`:63 (24), `PrefixObs`:302 (2), `RestCoins`:306 (3), `DiagCoins`:311 (2), `SimRest`:315 (3)
- Zook/Char2/Capstone/Work/P05.lean (stale): 34 lines. `zookLedger`:66 (2), `queriesFor`:102 (3), `v01`:107 (3, gone), `p04`:113 (5, gone), `verifier_nonconst`:121 (6), `s01_iff`:140 (3, gone), `h00_iff`:147 (12, gone)
- Zook/Char2/Capstone/Work/C01.lean (stale): 33 lines. `range_enc_pow2`:89 (7), `c01`:173 (5, gone), `lvl8`:191 (1), `lvl8_rsLevel`:193 (1), `wpoly_one_ne_zero`:195 (8), `normalizers_one`:204 (2), `C01OldReading`:208 (7), `c01OldReading_iff`:217 (2)
- Zook/Char2/Capstone/Work/R09.lean: 32 lines. `sat_iff_original`:87 (5), `wpart_zero`:99 (5), `extractCore_wpart_range`:107 (11), `DB_eq_wpart`:123 (5), `EB_eq_wpart`:130 (6)
- Zook/Char2/Capstone/Work/I04.lean (stale): 29 lines. `agree`:143 (4), `access`:150 (4), `eb_contractType`:166 (10, gone), `level0_u_rs`:185 (3), `agree_rs`:191 (8, gone)
- Zook/Char2/Capstone/Work/P00.lean: 27 lines. `frontMaskCoins`:62 (1), `rho1`:64 (1), `rho2`:66 (1), `padCoins`:68 (2), `foldMaskCoins`:71 (2), `p2Coins`:74 (1), `gaCoins`:76 (1), `g2Coins`:78 (1), `coinDim`:82 (3), `coinsFinite`:89 (1), `coinsNonempty`:92 (1), `prover_of_kind`:474 (5), `alpha_chv`:486 (7)
- Zook/Char2/Capstone/Work/R06.lean (stale): 26 lines. `eps_holds`:107 (5), `prob_eps_eq`:115 (17), `foldRoot_holds`:198 (4)
- Zook/Char2/Capstone/Work/C02.lean (stale): 22 lines. `closeBridge`:106 (1), `injOfU`:134 (6), `c02`:142 (2, gone), `u_of_rs`:155 (11, gone), `rs_c02`:210 (2, gone)
- Zook/Char2/Capstone/Work/V02a.lean (stale): 21 lines. `caFactor1`:45 (1, gone), `caColumnUnion`:48 (1, gone), `agreeA`:51 (1), `kappaCaseSplit`:68 (15, gone), `declaredLedger_stmt_indep`:91 (3)
- Zook/Char2/Capstone/Work/S02.lean (stale): 18 lines. `condProb_chainBad_le`:460 (18)
- Zook/Char2/Capstone/Work/C05.lean (stale): 14 lines. `switchIff_holds`:188 (14)
- Zook/Char2/Capstone/Work/I03.lean: 14 lines. `len_blind`:67 (2), `cellIdx`:82 (2), `cellIdxEquiv`:86 (2), `wordEquiv`:90 (3), `cellsEquiv`:95 (3), `rowCells`:102 (2)
- Zook/Char2/Capstone/Work/R00.lean: 14 lines. `chain_one_of_D1_none`:388 (8), `thetaList_zero`:449 (1), `stageIn_congr_queried`:978 (5)
- Zook/Char2/Capstone/Work/C04.lean (stale): 11 lines. `prob_pass_two`:152 (8, gone), `queryLaw`:235 (1, gone), `zetaLaw`:237 (2, gone)
- Zook/Char2/Capstone/Work/R04.lean: 11 lines. `frontSumAfter_full`:429 (3), `front_terminal`:452 (8)
- Zook/Char2/Capstone/Work/S01.lean (stale): 7 lines. `completeness_zookModelCA`:112 (4, gone), `completeness_zookModel`:118 (3, gone)
- Zook/Char2/Capstone/Work/C08.lean (stale): 6 lines. `rawOfPAD`:65 (3, gone), `rawOfPADAux`:69 (3, gone)
- Zook/Char2/Capstone/Work/I05.lean (stale): 6 lines. `db_rs`:94 (6, gone)
- Zook/Char2/Capstone/Work/C06.lean (stale): 5 lines. `foldCols_eq_line`:76 (3), `codeAt_U_iff`:367 (2)
- Zook/Char2/Capstone/Work/I00.lean: 5 lines. `prEvent_uniformSample_eq_ofReal_prob`:57 (5)
- Zook/Char2/Capstone/Work/S04.lean: 4 lines. `lam_le_roundsOf`:95 (4, gone)
- Zook/Char2/Capstone/Work/V00.lean (stale): 4 lines. `lread`:65 (2, gone), `mono`:71 (2, gone)
- Zook/Char2/Capstone/Work/R03.lean (stale): 3 lines. `degree3`:247 (3)
- Zook/Char2/CommittedVerifier.lean: 1 lines. `verifyForest`:194 (1)

## card target / target wrapper: 43 declarations, 183 code lines

- Zook/Char2/Capstone/Work/F07.lean (stale): 22 lines. `exists_non_bit_iff_two_lt_card`:34 (8), `generic_target_accepts_nonboolean_witness`:61 (3), `generic_target_public_binding`:88 (5), `generic_target_unpinned_accepts_wrong`:102 (6)
- Zook/Char2/Capstone/Work/R06.lean (stale): 17 lines. `card_fold_le`:181 (14), `target`:208 (3, gone)
- Zook/Char2/Capstone/Work/S06.lean (stale): 16 lines. `target_rs`:141 (16, gone)
- Zook/Char2/Capstone/Work/I05.lean (stale): 14 lines. `target`:130 (9, gone), `target_chain`:142 (5, gone)
- Zook/Char2/Capstone/Work/P04.lean: 11 lines. `target_params`:447 (5), `target_iff_pre`:495 (6)
- Zook/Char2/Capstone/Work/R08.lean (stale): 10 lines. `card_batch_le`:92 (6, gone), `target`:296 (4, gone)
- Zook/Char2/Capstone/Work/C06.lean (stale): 9 lines. `target`:348 (6, gone), `target_field128`:356 (3, gone)
- Zook/Char2/Capstone/Work/I04.lean (stale): 8 lines. `target`:156 (4), `target_rs`:201 (4, gone)
- Zook/Char2/Capstone/Work/F04.lean (stale): 7 lines. `target`:139 (3, gone), `rsAux_two_n2_le_card`:200 (4)
- Zook/Char2/Capstone/Work/P03.lean: 7 lines. `target_iff_pre`:71 (3), `p02_target_iff_pre`:76 (4)
- Zook/Char2/Capstone/Work/H00.lean (stale): 6 lines. `target_named`:182 (6, gone)
- Zook/Char2/Capstone/TargetsRev2.lean (stale): 4 lines. `card`:1386 (4, gone)
- Zook/Char2/Capstone/Work/C05.lean (stale): 4 lines. `target`:294 (4, gone)
- Zook/Char2/Capstone/Work/I07.lean (stale): 4 lines. `target`:78 (4, gone)
- Zook/Char2/Capstone/Work/P00.lean: 4 lines. `card_coins`:95 (4)
- Zook/Char2/Capstone/Work/R07.lean (stale): 4 lines. `target`:528 (4, gone)
- Zook/Char2/Capstone/Work/S01.lean (stale): 4 lines. `target_named`:123 (4, gone)
- Zook/Char2/Capstone/Work/C00.lean (stale): 3 lines. `target`:356 (3, gone)
- Zook/Char2/Capstone/Work/C08.lean (stale): 3 lines. `target`:74 (1, gone), `rs_target`:164 (2, gone)
- Zook/Char2/Capstone/Work/C09.lean (stale): 3 lines. `target`:159 (3, gone)
- Zook/Char2/Capstone/Work/I00.lean: 3 lines. `prob_eq_card_div`:45 (3)
- Zook/Char2/Capstone/Work/I06.lean (stale): 3 lines. `CA_card`:1240 (3)
- Zook/Char2/Capstone/Work/M01.lean (stale): 3 lines. `target`:551 (3, gone)
- Zook/Char2/Capstone/Work/R05.lean: 3 lines. `target`:253 (2), `target_zmod2`:261 (1)
- Zook/Char2/Capstone/Work/V00.lean (stale): 3 lines. `card`:68 (2, gone), `target`:74 (1, gone)
- Zook/Char2/Capstone/InterfacesRev2.lean: 2 lines. `gf8_card`:722 (2)
- Zook/Char2/Capstone/Work/C04.lean (stale): 2 lines. `target`:246 (2, gone)
- Zook/Char2/Capstone/Work/R01.lean (stale): 2 lines. `target`:135 (2, gone)
- Zook/Char2/Capstone/Work/R03.lean (stale): 2 lines. `target`:269 (2, gone)

## profile / reading: 178 declarations, 1023 code lines

- Zook/Char2/Capstone/Work/V04All.lean (stale): 388 lines. `allExps`:111 (1), `mem_allExps`:113 (3), `smrExps_subset`:117 (1), `allTable_eq_smrProfileFb`:120 (3), `allTable_eq_v04table`:124 (2), `allTable_eq_smrProfile`:128 (4), `allTable_24_ne_smr24`:133 (1), `Out.bind`:168 (4, gone), `Out.getD`:174 (4, gone), `Out.bind_ok`:179 (3, gone), `fixLevel`:185 (14), `mkLevelOut`:201 (3), `pick`:206 (5, gone), `switchLevel`:214 (7), `stagesAll`:223 (6), `level0All`:231 (3), `fixAux`:236 (12), `genAt`:250 (5), `lamOKAll`:258 (6), `lamAll`:266 (1), `noShape`:269 (1), `allRule`:273 (4), `StopFacts`:285 (3), `AuxStopFacts`:290 (3), `fixLevel_ok`:294 (11, gone), `mkLevelOut_ok`:307 (12), `pick_ok`:320 (3, gone), `switchLevel_ok`:326 (19), `stagesAll_ok`:348 (15), `level0All_ok`:364 (8), `fixAux_ok`:374 (10), `genAt_ok`:389 (14), `genAt_t_spec`:406 (12), `lamAll_mem`:420 (5), `allRule_of_noShape`:427 (11), `verdict`:447 (5), `expectedAll`:455 (2), `gridAll`:461 (4), `verdict_true`:469 (3), `verdict_ne_abort`:473 (3), `noAbort`:478 (3), `rsAdmissible_genAt`:483 (8), `noShapeBelow`:494 (7), `shape_of_ge16`:503 (8), `allRule_below`:512 (2), `rule_eq_allTable`:516 (3), `rule_eq_allProfile`:520 (3), `lamAll_table`:525 (4), `rsAdmissible_allTable`:530 (3), `admissibleNAll`:536 (2), `admissibleNAll_iff`:540 (3), `admissibleNAll_allRule`:545 (9), `admissibleN_allRule`:556 (2), `allRule_eq_smrRule`:560 (5), `V04profileAll`:574 (2), `v04profileAll`:593 (2), `v04profileAll_rule`:597 (5), `v04profile_of_all`:604 (5), `v04profile_allProfile`:611 (2), `v04profileAll_iff_terminal`:615 (8), `terminal_allTable`:625 (6), `v04profileAll_readingA`:633 (2), `v04profileAll_readingB`:637 (5), `readingC_allTable`:654 (4), `rsParamsAll_shape`:702 (2), `budgets_rsParamsAll`:723 (9, gone), `cost_tableAll`:742 (12), `mus_allTable`:757 (5), `padGrowth`:766 (2), `padGrowth_allTable`:771 (3), `InBracket6`:776 (1), `bracketTable`:779 (4), `ledger_bracketsAll`:787 (4), `named_readsAll`:794 (7)
- Zook/Char2/Capstone/Work/V04.lean (stale): 350 lines. `TOK`:80 (1), `binSearch`:85 (7, gone), `expSearch`:94 (4, gone), `minT`:102 (1), `TOK_succ`:104 (6), `TOK_mono`:112 (4), `TOK_iff`:118 (6), `binSearch_spec`:125 (17, gone), `expSearch_spec`:143 (19, gone), `minT_spec`:164 (8), `dom4`:198 (1), `levelFix`:203 (10), `mkLevel`:215 (3), `stagesFrom`:220 (7), `auxFix`:229 (8), `smrB0`:239 (1), `smrC0`:242 (1), `smrLevel0`:245 (1), `smrAt`:248 (3), `lamGrid`:256 (1), `lamOK`:259 (4), `lamOf`:265 (1), `smrRule`:269 (1), `MarkerFree`:274 (2), `lamOf_of_noShape`:280 (11), `lamOf_mem`:293 (9), `levelFix_t`:305 (11, gone), `auxFix_t`:317 (9, gone), `mkLevel_t`:327 (4), `stagesFrom_t`:332 (12), `smrAt_t_spec`:348 (16), `table`:373 (3), `mem_smrExps`:377 (2), `rule_eq_table`:381 (4), `lamOf_factor1`:387 (3), `lamOf_columnUnion`:391 (3), `expectedAdm`:402 (2), `grid`:408 (6), `noShape`:416 (7), `markerFree_rule`:429 (5), `admissibleN_smrAt_high`:437 (8), `v04shape_table`:474 (5), `v04profile`:481 (1), `v04profile_rule`:484 (6), `v04profile_iff_terminal`:493 (7), `terminal_factor1`:502 (5), `terminal_columnUnion`:508 (5), `v04profile_readingA`:515 (2), `v04profile_readingB`:519 (5), `v04shape_readingC_19_23`:534 (4), `v04profile_factor1_fb`:549 (3), `adm_table`:567 (2), `budgetHyp_of_table`:572 (6), `budgetHyp128`:584 (5), `rsParams`:592 (10), `h04_premises`:605 (5), `budgets_rsParams`:612 (8, gone), `ledger`:630 (2), `costRow`:634 (3), `cost_table`:640 (8), `ledger_brackets`:652 (14), `named_reads`:669 (8), `readBound_table`:678 (4)
- Zook/Char2/Capstone/Work/V01.lean (stale): 127 lines. `perRound`:57 (2), `readSet_card_le`:78 (6), `readSet_card_le_queries`:86 (4), `rejecting_path_bounded`:93 (6), `accepting_path_bounded`:101 (6), `sum_getD_eq`:129 (9), `sum_map_foldsOf`:139 (4), `sum_map_backRounds`:145 (18), `sum_map_frontRounds`:164 (8), `level0_add_drop`:175 (6), `sum_schedule_queriesOf`:185 (8), `sum_queries`:195 (4), `total_reads_le`:205 (4), `total_reads_named`:211 (4), `smr16_perRound`:226 (3), `smr20_perRound`:230 (3), `smr24_perRound`:234 (4), `smr16_sum'`:240 (2), `smr20_sum'`:242 (2), `smr24_sum'`:244 (2), `smr24fb_sum'`:246 (2), `named_reads_smr16`:253 (5, gone), `named_reads_smr20`:260 (5, gone), `named_reads_smr24`:267 (5, gone), `named_reads_smr24fb`:274 (5, gone)
- Zook/Char2/Capstone/Work/H04.lean (stale): 58 lines. `target`:107 (5), `profile`:118 (30), `corollary_profile`:173 (18, gone), `capstone_profile128`:193 (5)
- Zook/Char2/Capstone/Work/V03.lean: 47 lines. `budgetHyp_iff_budgetsFor`:104 (11), `one_sub_div_eq`:161 (4), `budgetHyp_queryPart_le`:192 (6), `ell_two_pow`:207 (7), `budgetHyp_of_V04profile`:229 (8), `budgets128`:240 (9), `queryPart_shapeN12`:257 (2)
- Zook/Char2/Capstone/Work/H04All.lean (stale): 37 lines. `profileAll`:40 (37, gone)
- Zook/Char2/Capstone/TargetsProfiles.lean: 9 lines. `smrProfile`:90 (6), `smrProfileFb`:97 (3)
- Zook/Char2/Capstone/Work/H00.lean (stale): 5 lines. `capstone_profile`:333 (5, gone)
- Zook/Char2/Capstone/TargetsRev2.lean (stale): 2 lines. `V04profile`:1897 (2)

## negative control / statement test: 35 declarations, 458 code lines

- Zook/Char2/Capstone/Work/I06.lean (stale): 149 lines. `not_roundStep_lam_zero`:1136 (66), `not_target_zero`:1209 (7), `not_levelAdm_shBad`:1278 (1), `not_adm_shBad`:1280 (2), `declared_switch_neg`:1308 (14), `not_target_declared_nonadm`:1332 (59)
- Zook/Char2/Capstone/Work/P03.lean: 108 lines. `p03_preRepair_false`:309 (68), `p02_preRepair_false`:389 (39), `shE_not_adm`:433 (1)
- Zook/Char2/Capstone/Work/V04.lean (stale): 37 lines. `lamOf_of_not_mem`:424 (3), `not_admissibleN_smrAt_high`:446 (6), `not_v04general`:455 (10), `not_v04profile_readingC`:526 (6), `not_v04shape_readingC`:540 (7), `not_v04profile_columnUnion_smrProfile`:555 (5)
- Zook/Char2/Capstone/Work/P04.lean: 23 lines. `p04_preRepair_false`:590 (23)
- Zook/Char2/Capstone/Work/C01.lean (stale): 22 lines. `counterexample_char3`:221 (22)
- Zook/Char2/Capstone/Work/S05.lean: 22 lines. `target_false_of_unsat`:124 (11), `not_target_const_false`:152 (4), `exists_not_target`:159 (7)
- Zook/Char2/Capstone/Work/V02.lean: 19 lines. `not_target_zero`:79 (10, gone), `badShape`:190 (3), `dom_free_false`:197 (6)
- Zook/Char2/Capstone/Work/S03.lean: 18 lines. `lam_row_zero_false`:196 (18, gone)
- Zook/Char2/Capstone/Work/S02.lean (stale): 16 lines. `not_target_zero`:491 (16, gone)
- Zook/Char2/Capstone/Work/V03.lean: 14 lines. `not_budgetHyp_shapeN12`:264 (7), `not_budgetsFor_paramsGeneric`:275 (7)
- Zook/Char2/Capstone/Work/V04All.lean (stale): 11 lines. `not_rsAdmissible_noShape`:278 (2), `verdict_false`:466 (2), `not_v04profileAll_readingC`:644 (7)
- Zook/Char2/Capstone/Work/M04.lean: 6 lines. `not_front_zeroObs`:288 (6)
- Zook/Char2/Capstone/Work/S04.lean: 6 lines. `not_target_zero`:131 (6, gone)
- Zook/Char2/Capstone/Work/F07.lean (stale): 5 lines. `accepts_nonboolean_witness_iff`:54 (5)
- Zook/Char2/Capstone/InterfacesRev2.lean: 1 lines. `shapeN12_not_rs`:709 (1)
- Zook/Char2/Capstone/TargetsProfiles.lean: 1 lines. `smr20_termC_fails`:103 (1)

## test: 1 declarations, 1 code lines

- Zook/Char2/Schedule.lean: 1 lines. `keccakExample`:130 (1)
