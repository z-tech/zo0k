import IOPKnowledge.Folding

/-! Compatibility shim: the generic folds moved to z-lean (`IOPKnowledge.Folding`). -/

namespace Upstreaming.Folding
export IOPKnowledge.Folding (cellD foldN foldsN natOf2 foldsN_congr)
end Upstreaming.Folding
