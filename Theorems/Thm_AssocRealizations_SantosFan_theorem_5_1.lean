import Mathlib
import Definitions.Def_AssocRealizations_SantosFan_Setting

namespace AssocRealizations.SantosFan

open ChvatalArtGallery.FanPartition

/-- Theorem 5.1 (p. 19): for every seed triangulation `T₀` of the `(n + 3)`-gon, the cones
`ℝ≥0 T` of Santos' vectors over all triangulations `T` form a complete simplicial fan in
`V = ℝ^{T₀}`. -/
theorem theorem_5_1 (n : ℕ) (T₀ : Finset (Sym2 (Fin (n + 3))))
    (h₀ : IsTriangulation (n + 3) T₀) :
    IsCompleteSimplicialFan (AssocRealizations.TypesMeet.santosVec T₀) := by sorry

end AssocRealizations.SantosFan

