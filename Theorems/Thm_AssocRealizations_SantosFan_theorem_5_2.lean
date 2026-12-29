import Mathlib
import Definitions.Def_AssocRealizations_SantosFan_Setting

namespace AssocRealizations.SantosFan

open ChvatalArtGallery.FanPartition

/-- Theorems 5.1 and 5.2 (p. 19): for every seed triangulation `T₀` of the `(n + 3)`-gon, the
cones `ℝ≥0 T` of Santos' vectors form a complete simplicial fan `𝓕_{T₀}`, and `𝓕_{T₀}` is the
normal fan of a polytope (necessarily an `n`-dimensional associahedron). -/
theorem theorem_5_2 (n : ℕ) (T₀ : Finset (Sym2 (Fin (n + 3))))
    (h₀ : IsTriangulation (n + 3) T₀) :
    IsCompleteSimplicialFan (AssocRealizations.TypesMeet.santosVec T₀) ∧
      ∃ P : Set ({d // d ∈ T₀} → ℝ), IsNormalFanOf (AssocRealizations.TypesMeet.santosFan T₀) P := by sorry

end AssocRealizations.SantosFan

