import Bizook.Model.Relation
import Bizook.Model.Scheme
import Bizook.Model.Transcript
import Bizook.Model.IOPShape
import Bizook.Model.ShapeTests
import Bizook.Model.RelationLemmas
import Bizook.Model.Bounds
import Bizook.Model.Completeness
import Bizook.Model.Membership
import Bizook.Model.Product
import Bizook.Model.Batch
import Bizook.Model.OneRoot
import Bizook.Model.SchwartzZippel
import Bizook.Model.FoldRound
import Bizook.Model.Fold
import Bizook.Model.ZKMask
import Bizook.Model.SumSquare
import Bizook.Model.InnerProduct
import Bizook.Model.ModelBounds
import Bizook.Model.SumcheckProtocol
import Bizook.Model.ChallengeSoundness
import Bizook.Model.PadPrivacy
import Bizook.Model.CommitmentBoundary
import Bizook.Model.NovelPadPrivacy
import Bizook.Model.NovelPadQueries

/-! # Bizook capstone backend (`Bizook.Model`)

Backend constructions and proofs toward the `Bizook.model` capstone.
The standalone Rust backend and the Boolean frontend are distinct layers;
the reduction between them is not a deterministic encoding of one linear form.
See `Bizook/Model/OBLIGATIONS.md` for proved statements and precise remaining work. -/
