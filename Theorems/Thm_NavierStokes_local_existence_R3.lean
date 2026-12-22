import Definitions.Def_NavierStokes
import Mathlib


namespace NavierStokes
theorem local_existence_R3 (ν : ℝ) (hν : 0 < ν) (u₀ : Vec 3 → Vec 3)
    (h₀ : IsInitialData u₀) :
    ∃ T : ℝ, 0 < T ∧ ∃ (u : ℝ → Vec 3 → Vec 3) (p : ℝ → Vec 3 → ℝ),
      IsSolutionOn ν u₀ u p (Set.Ico 0 T) := by sorry
end NavierStokes

