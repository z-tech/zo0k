import ArkLib.Data.CodingTheory.BerlekampWelch.BerlekampWelch
import ArkLib.Data.CodingTheory.ProximityGap.CapacityBounds
import ArkLib.Data.CodingTheory.ProximityGap.BCIKS20.EpsCa
import ArkLib.Data.CodingTheory.ProximityGap.Errors
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Upstreaming.InterleavedDistance
import Upstreaming.NovelBasisRank
import Bizook.Capstone.Work.I01

/-! G03_recursive_soundness: exact types + transitive axioms of every source declaration cited in
SOUNDNESS.md that is not already in the G01 ledger (Berlekamp-Welch), plus re-checks of the ones
the recursive rounds consume. Read-only `#check`/`#print`; no declarations. -/

-- ArkLib 51a35e41: Berlekamp-Welch (NOT in the G01 audited list)
#check @BerlekampWelch.decoder_eq_some
#check @BerlekampWelch.not_exists_of_decoder_eq_none
#check @BerlekampWelch.hammingDist_le_of_decoder_eq_some
#print BerlekampWelch.decoder
#print linsolve
#print axioms BerlekampWelch.decoder_eq_some
#print axioms BerlekampWelch.not_exists_of_decoder_eq_none
#print axioms BerlekampWelch.hammingDist_le_of_decoder_eq_some

-- ArkLib 51a35e41: proximity (owned by G03_proximity; re-checked here only for the pin)
#check @ProximityGap.rs_mcaError_le_of_le_relUDR
#check @ProximityGap.mcaError_interleaved_eq
#print axioms ProximityGap.rs_mcaError_le_of_le_relUDR
#print axioms ProximityGap.mcaError_interleaved_eq

-- local Upstreaming (repo): interleaved unique decoding, novel-basis span / injectivity / domain
#check @LinearCodes.InterleavedDistance.novelBasis_unique_decoding
#check @LinearCodes.InterleavedDistance.unique_decoding
#check @LinearCodes.NovelBasis.FFT.message_polynomial_injective
#check @LinearCodes.NovelBasis.FFT.affine_domain_injective
#check @LinearCodes.NovelBasis.message_natDegree_lt
#print axioms LinearCodes.InterleavedDistance.novelBasis_unique_decoding
#print axioms LinearCodes.NovelBasis.FFT.message_polynomial_injective

-- Mathlib 56a00585
#check @MvPolynomial.schwartz_zippel_totalDegree
#check @Polynomial.card_roots'

-- I01 (integrated)
#check @Bizook.Capstone.I01.FiberConditioning.card_fiber_le_natDegree
#check @Bizook.Capstone.I01.FiberConditioning.card_queries_le
#check @Bizook.Capstone.I01.FiberConditioning.condRatio_le_of_fiber_card
#check @Bizook.Capstone.I01.knowledgeSound_of_fiber
#check @Bizook.Capstone.I01.condProb_triple_queries_le
#print axioms Bizook.Capstone.I01.knowledgeSound_of_fiber
#print axioms Bizook.Capstone.I01.FiberConditioning.card_queries_le
