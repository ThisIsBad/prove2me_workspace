import Mathlib
import Definitions.Def_MinorFreeOracle_LinearSpace_CopyExpansion

namespace MinorFreeOracle.LinearSpace

/-- Oh, Lemma 40, PDF p.36 (printed p.34). Generalized to any nonempty cyclic vertex-copy
expansion with a positive number of lifts of each old edge, followed by optional subdivisions.
The scaffolding of §3.2 and §7.1 is this construction with copies indexed by facial corners.
Both the graph and its natural projection are computed from the construction data. -/
theorem lemma_40 (G : TZLevelsADO.Graph) (hconn : G.Connected)
    (hnonneg : ∀ e, 0 ≤ G.wt e) (D : CopyExpansion G) (K : D.Subdivision) :
    Function.Surjective (D.projection K) ∧
    ∀ (s t : Fin G.n) (sbar tbar : Fin (D.graph K).n),
      D.projection K sbar = s → D.projection K tbar = t →
      TZLevelsADO.dist G s t = TZLevelsADO.dist (D.graph K) sbar tbar := by sorry

end MinorFreeOracle.LinearSpace

