import Mathlib
import Definitions.Def_HyperbolicImmersion_Defs

namespace HyperbolicImmersion
open scoped ContDiff
theorem exists_C2_isometric_immersion :
    ∃ f : ℝ × ℝ → EuclideanSpace ℝ (Fin 4),
      ContDiffOn ℝ 2 f upperHalfPlane ∧
        ∀ p ∈ upperHalfPlane, ∀ v : ℝ × ℝ,
          ‖fderiv ℝ f p v‖ ^ 2 = (v.1 ^ 2 + v.2 ^ 2) / p.2 ^ 2 := by sorry
end HyperbolicImmersion

