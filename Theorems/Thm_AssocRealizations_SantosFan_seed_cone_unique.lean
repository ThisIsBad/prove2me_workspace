import Mathlib
import Definitions.Def_AssocRealizations_SantosFan_Setting

namespace AssocRealizations.SantosFan

open ChvatalArtGallery.FanPartition

/-- §5.1, assertion (1) (p. 20): `ℝ≥0 T₀` is a simplicial cone, it is the closed negative
orthant, and it is the only cone of `𝓕_{T₀}` that meets the interior of the negative orthant. -/
theorem seed_cone_unique (n : ℕ) (T₀ : Finset (Sym2 (Fin (n + 3))))
    (h₀ : IsTriangulation (n + 3) T₀) :
    LinearIndependent ℝ (fun e : {e // e ∈ T₀} => AssocRealizations.TypesMeet.santosVec T₀ e.1) ∧
    maxCone T₀ T₀ = {x | ∀ d, x d ≤ 0} ∧
    ∀ C ∈ AssocRealizations.TypesMeet.santosFan T₀, (∃ x ∈ C, ∀ d, x d < 0) → C = maxCone T₀ T₀ := by sorry

end AssocRealizations.SantosFan

