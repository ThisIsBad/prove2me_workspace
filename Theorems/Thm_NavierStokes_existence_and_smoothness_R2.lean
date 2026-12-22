import Definitions.Def_NavierStokes
import Mathlib


namespace NavierStokes
theorem existence_and_smoothness_R2 (ν : ℝ) (hν : 0 < ν) (u₀ : Vec 2 → Vec 2)
    (h₀ : IsInitialData u₀) :
    ∃ (u : ℝ → Vec 2 → Vec 2) (p : ℝ → Vec 2 → ℝ), IsSolution ν u₀ u p := by sorry
end NavierStokes

