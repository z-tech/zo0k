import Zook.Char2.Schedule
open Zook.Char2.Schedule

example : packedWords keccakExample = 313 := by decide
example : sourceElements keccakExample = 617 := by decide
example : sourceDegreeBound keccakExample = 621 := by decide
example : productDegreeBound keccakExample = 8 := by decide
example : squareDegreeBound keccakExample = 258 := by decide
example : (schedule keccakExample).length = 24 := by decide
example : responseCoefficients keccakExample = 887 := by decide
example : scalarMessages keccakExample = 307 := by decide
example : explicitFieldElements keccakExample = 1194 := by decide
example : codewordReads keccakExample = 24 := by decide
example : totalFieldSymbolsRead keccakExample = 1218 := by decide
-- Domains 2048, 16, 1024 for source, product and square give depths 11,4,10.
example : proofBytes keccakExample 11 4 10 = 26824 := by decide
example : challengeAfter keccakExample .source = .fullFieldVector 16 := by decide
example : challengeAfter keccakExample (.sumcheckRound 0) = .fullField := by decide
example : challengeAfter keccakExample .maskSum = .nonzeroField := by decide
example : challengeAfter keccakExample .jointResponseCoefficients = .distinctQueryTuples 3 4 := by decide
example : (schedule ⟨1, 1, 1, 1⟩).length = 9 := by decide
example : scalarMessages ⟨1, 1, 1, 1⟩ = 262 := by decide

example : sourceDegreeBound ⟨1, 1, 1, 3⟩ = 263 := by decide

#print axioms schedule_length
#print axioms scalar_message_count
