import Init

/-!
# Statement encodings

What an encoding of an application relation `R'` into the proof system's relation `R` must provide.
Definition only; that the contract transfers along an encoding is proved in `Upstream.Lift`.
-/

namespace IOPContract

/-- An encoding of a relation `R'` on `(X', W')` into a relation `R` on `(X, W)`: a map on
instances, and witness maps in both directions that preserve the relations. -/
structure Encoding {X W X' W' : Type} (R : X → W → Prop) (R' : X' → W' → Prop) where
  /-- the instance of `R` that stands for an instance of `R'` -/
  stmt : X' → X
  /-- forward witness compiler, used by the honest prover -/
  encode : X' → W' → W
  /-- witness decoder, used after the extractor -/
  decode : X' → W → W'
  complete : ∀ x w, R' x w → R (stmt x) (encode x w)
  sound : ∀ x z, R (stmt x) z → R' x (decode x z)

end IOPContract
