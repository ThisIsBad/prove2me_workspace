import Mathlib
import Definitions.Def_ForestRoundingNSW_Rounding_SetFunctions
import Definitions.Def_ForestRoundingNSW_Rounding_BalancedRounding

namespace ForestRoundingNSW.Rounding

theorem sampling_conditional {X : Type} [Fintype X] [DecidableEq X] (f : Finset X → ℝ)
    (hf : IsNMS f) (ρ : (X → ℝ) → X × X) (hρ : IsChoiceRule ρ) (z : X → ℝ)
    (hz : InUnitCube z) (p : X) :
    prob (alg1Law f ρ z) (fun S => p ∈ S) = z p ∧
    (0 < z p → ∀ S : Finset X,
      (condLaw f ρ z p true S).toReal =
        (alg1Law f ρ z S).toReal * (if p ∈ S then 1 else 0) / z p) ∧
    (z p < 1 → ∀ S : Finset X,
      (condLaw f ρ z p false S).toReal =
        (alg1Law f ρ z S).toReal * (if p ∈ S then 0 else 1) / (1 - z p)) := by sorry

end ForestRoundingNSW.Rounding

