import Mathlib
import Definitions.Def_RieszMF_Linear_Setting

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped NNReal ENNReal FourierTransform Laplacian

namespace RieszMF.Linear

theorem corollary_5_6 (d : ℕ) (hd : 3 ≤ d) (s : ℝ) (hs0 : 0 ≤ s) (hsd : s < d - 2)
    (g : E d → ℝ) (r₀ : ℝ) (h1 : AssumpI g) (h3 : AssumpIII g r₀) (h4 : AssumpIV d s g)
    (h6 : AssumpVI d s g) (h8 : AssumpVIII d s g r₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N → ∀ x : Fin N → E d, Pairwise (fun i j => x i ≠ x j) →
      ∀ μ : E d → ℝ, IsProbDensityLinfty μ →
        -C * (1 + lpNorm μ ⊤) * (N : ℝ) ^ (-(min 2 ((d : ℝ) - s - 2) / min (s + 4) d))
          ≤ offDiag N (fun a b => -Δ g (a - b)) x μ := by sorry

end RieszMF.Linear

