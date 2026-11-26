import Zook.Char2.Model.Relation
import Zook.Char2.Model.Scheme
import Zook.Char2.Model.Transcript
import Zook.Char2.Model.IOPShape
import Zook.Char2.Model.ShapeTests
import Zook.Char2.Model.RelationLemmas
import Zook.Char2.Model.Bounds
import Zook.Char2.Model.Completeness
import Zook.Char2.Model.Membership
import Zook.Char2.Model.Product
import Zook.Char2.Model.Batch
import Zook.Char2.Model.OneRoot
import Zook.Char2.Model.SchwartzZippel
import Zook.Char2.Model.FoldRound
import Zook.Char2.Model.Fold
import Zook.Char2.Model.ZKMask
import Zook.Char2.Model.SumSquare
import Zook.Char2.Model.InnerProduct
import Zook.Char2.Model.ModelBounds
import Zook.Char2.Model.SumcheckProtocol
import Zook.Char2.Model.ChallengeSoundness
import Zook.Char2.Model.PadPrivacy
import Zook.Char2.Model.CommitmentBoundary
import Zook.Char2.Model.NovelPadPrivacy
import Zook.Char2.Model.NovelPadQueries

/-! # Zook.Char2 capstone backend (`Zook.Char2.Model`)

Backend constructions and proofs toward the `Zook.Char2.model` capstone.
The standalone Rust backend and the Boolean frontend are distinct layers;
the reduction between them is not a deterministic encoding of one linear form.
See `Zook.Char2/Model/OBLIGATIONS.md` for proved statements and precise remaining work. -/
