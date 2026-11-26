import Review.EID

/-! Regression checks for public policy semantics and exact legacy recovery. -/
namespace Zook.EID.PolicyTests

-- Names are literal byte lists, so these tests do not depend on a string renderer.
private def ageName : Bytes := [1]
private def countryName : Bytes := [2]
private def missing (_ : Bytes) : Option Value := none
private def adult (_ : Bytes) : Option Value := some (.int 21)
private def wrongType (_ : Bytes) : Option Value := some (.text [65])

-- Neither negation nor a successful disjunct may conceal missing inputs.
example : (Policy.not (.claim ageName (.geInt 18))).eval missing = false := by decide
example : (Policy.or .tt (.claim ageName (.geInt 18))).eval missing = false := by decide
example : (Policy.or (.claim ageName (.geInt 18)) .tt).eval missing = false := by decide
example : (Policy.not (.not (.claim ageName (.geInt 18)))).eval missing = false := by decide

-- Type errors must not become successful negative claims or get skipped by OR.
example : (Policy.not (.claim ageName (.geInt 18))).eval wrongType = false := by decide
example : (Policy.or .tt (.claim ageName (.geInt 18))).eval wrongType = false := by decide
example : (Policy.claim countryName (.eqText [65])).eval adult = false := by decide
example : (Policy.not (.claim countryName (.inText [[65]]))).eval adult = false := by decide

-- Well-typed negation and ordinary Boolean combinations remain usable.
example : (Policy.claim ageName (.geInt 18)).eval adult = true := by decide
example : (Policy.not (.claim ageName (.ltInt 18))).eval adult = true := by decide
example : (Policy.and (.claim ageName (.geInt 18)) (.claim ageName (.leInt 30))).eval adult = true := by decide
example : (Policy.or (.claim ageName (.ltInt 18)) (.claim ageName (.eqInt 21))).eval adult = true := by decide
example : (Policy.claim countryName (.inText [[65], [66]])).eval wrongType = true := by decide
example : Policy.tt.eval missing = true := by decide
example : Policy.ff.eval missing = false := by decide

-- Preserve the report's STRICT timestamp boundary; do not silently change > to >=.
example : (over18 100 18).eval (fun _ => some (.int 82)) = false := by
  simp [over18, Policy.eval, Policy.inputsValid, Policy.evalRaw, Pred.acceptsType, Pred.eval]
example : (over18 100 18).eval (fun _ => some (.int 81)) = true := by
  simp [over18, Policy.eval, Policy.inputsValid, Policy.evalRaw, Pred.acceptsType, Pred.eval]
example : (over18 0 18).eval (fun _ => some (.int (-19))) = true := by
  simp [over18, Policy.eval, Policy.inputsValid, Policy.evalRaw, Pred.acceptsType, Pred.eval]

-- Duplicated names are forbidden by StatementG, independent of lookup order.
example : ¬ ([ageName, ageName] : List Bytes).Nodup := by decide
example : (lookup [⟨[], ageName, .int 21, 1⟩] countryName) = none := by decide

-- This also checks the public theorem's API without an extra byte-encoding assumption.
example {S : SigScheme} {Pr : Primitives} {render : Value → Bytes}
    (hr : ∀ n, render (.int n) = Pr.renderDob n) (pub : Pub S) (w : Wit S) :
    StatementG S Pr render (pub.generalize Pr) w.generalize ↔ Statement S Pr pub w :=
  statement_eq_over18 hr pub w

#print axioms Zook.EID.birth_date_bytes
#print axioms Zook.EID.statement_eq_over18
#print axioms Zook.EID.Policy.eval_requires_opening

-- These are the SAME types, not equivalent copies with separately maintained evaluators.
example : Zook.EID.Policy = CredentialPolicy.Policy := rfl
example : Zook.EID.Value = CredentialPolicy.Value := rfl

example (p : Policy) (os : List Opening)
    (unique : (os.map Opening.name).Nodup) :
    p.eval (lookup os) = true ↔ p.meaning [Opening.claims os] :=
  policy_meaning_iff p os unique

-- Different attributes in one credential participate in one public conjunction.
private def both : Policy :=
  .and (.claim ageName (.geInt 18)) (.claim countryName (.inText [[65], [66]]))
private def openings : List Opening :=
  [⟨[], ageName, .int 21, 1⟩, ⟨[], countryName, .text [65], 2⟩]
example : both.eval (lookup openings) = true := by decide
example : both.meaning [Opening.claims openings] := by
  unfold CredentialPolicy.Policy.meaning
  decide
example : ¬ both.meaning [Opening.claims
    [⟨[], ageName, .int 21, 1⟩, ⟨[], countryName, .text [67], 2⟩]] := by
  unfold CredentialPolicy.Policy.meaning
  decide

#print axioms Zook.EID.policy_meaning_iff
#print axioms Zook.EID.StatementG.policy_meaning

end Zook.EID.PolicyTests
