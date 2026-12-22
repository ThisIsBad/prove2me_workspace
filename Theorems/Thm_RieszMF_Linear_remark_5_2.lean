import Mathlib
import Definitions.Def_RieszMF_Linear_Setting

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped NNReal ENNReal FourierTransform Laplacian

namespace RieszMF.Linear

theorem remark_5_2 (d : ℕ) (hd : 3 ≤ d) (s : ℝ) (hs0 : 0 ≤ s) (hsd : s ≤ d - 2)
    (g : E d → ℝ) (r₀ : ℝ) (h3 : AssumpIII g r₀) (h4 : AssumpIV d s g) (h6 : AssumpVI d s g) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N → ∀ x : Fin N → E d, Pairwise (fun i j => x i ≠ x j) →
      ∀ μ : E d → ℝ, IsProbDensityLinfty μ → (s = 0 → LogMoment μ) →
        -C * (1 + lpNorm μ ⊤) * (N : ℝ) ^ (-(2 / (s + 2)))
            * (1 + Real.log N * ((if s = 0 then 1 else 0) + (if s = (d : ℝ) - 2 then 1 else 0)))
          ≤ modEnergy N g x μ := by sorry

end RieszMF.Linear

