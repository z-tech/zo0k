import Review.EIDStructured

/-! Integration regressions use deliberately trivial cryptographic primitives to
isolate statement semantics. They are not cryptographic security examples. -/
namespace Zook.EID.StructuredTests
open CredentialPolicy.Disclosure
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

private def scheme : SigScheme :=
  { PK := Unit, Sig := Unit, verify := fun _ _ _ => true, prehash := id,
    committed := fun _ => [75] }
private def primitives : Primitives :=
  { sha256 := fun _ => List.replicate 43 65, b64 := id,
    b64decode := fun _ => some [0,75], rootContainsVct := fun _ _ => true,
    renderDob := fun _ => [], adultAge := 18 }
private def pub : PubG scheme :=
  { pkI := (), now := 100, t := [], encodedHeader := [], pkIOffset := 1,
    expectedVct := [], policy := .tt }
private def payload : Bytes := [123, 34, 99, 110, 102, 34, 58, 34, 75, 34, 44, 34, 110, 111, 116, 101, 34, 58, 34, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 34, 44, 34, 95, 115, 100, 34, 58, 91, 93, 125]
private def opening : Opening :=
  { salt := List.replicate 16 115, name := [110], value := .int 21, sdOffset := 19 }
private def witness : WitG scheme :=
  { c := payload, s := (), openings := [opening], pkDOffset := 8,
    deviceS := (), pkD := () }

/-- Concrete strictness witness: the old relation accepts a digest in an unrelated field. -/
theorem legacy_accepts_unrelated : StatementG scheme primitives (fun _ => []) pub witness := by
  refine ⟨[0,75], ?_⟩
  simp +decide

/-- The strengthened relation rejects that very same statement and witness. -/
theorem structured_rejects_unrelated :
    ¬ Structured.Statement scheme primitives (fun _ => []) pub witness := by
  intro h
  have check := h.2.2 opening (by simp [witness])
  have rejected : containsDigest payload 19 (List.replicate 43 65) = false := by decide +kernel
  change containsDigest payload 19 (List.replicate 43 65) = true at check
  rw [rejected] at check
  contradiction

private def goodPayload : Bytes := [123, 34, 99, 110, 102, 34, 58, 34, 75, 34, 44, 34, 95, 115, 100, 34, 58, 91, 34, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 34, 93, 125]
private def goodOpening : Opening := { opening with sdOffset := 19 }
private def goodWitness : WitG scheme :=
  { witness with c := goodPayload, openings := [goodOpening], pkDOffset := 8 }

/-- Positive non-vacuity case: a real root entry permits the structured statement. -/
theorem structured_accepts_root :
    Structured.Statement scheme primitives (fun _ => []) pub goodWitness := by
  constructor
  · refine ⟨[0,75], ?_⟩
    simp +decide
  · constructor
    · decide +kernel
    · intro o mem
      simp only [goodWitness, List.mem_singleton] at mem
      subst o
      change containsDigest goodPayload 19 (List.replicate 43 65) = true
      decide +kernel

/-- The canonical profile also has a positive test, without claiming legacy byte equality. -/
theorem canonical_accepts_root :
    Structured.CanonicalStatement scheme primitives pub goodWitness := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨[0,75], ?_⟩
    simp +decide
  · simp [goodWitness]
  · rfl
  · decide +kernel
  · intro o mem
    simp only [goodWitness, List.mem_singleton] at mem
    subst o
    refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, [91, 34, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 34, 44, 34, 110, 34, 44, 50, 49, 93], ?_, ?_, ?_⟩
    · decide +kernel
    · decide +kernel
    · decide +kernel

#print axioms Zook.EID.Structured.Statement.legacy
#print axioms Zook.EID.Structured.CanonicalStatement.to_structured
#print axioms Zook.EID.StructuredTests.structured_rejects_unrelated
#print axioms Zook.EID.StructuredTests.canonical_accepts_root
end Zook.EID.StructuredTests
