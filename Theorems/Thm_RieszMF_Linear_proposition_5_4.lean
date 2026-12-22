import Mathlib
import Definitions.Def_RieszMF_Linear_Setting

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped NNReal ENNReal FourierTransform Laplacian

namespace RieszMF.Linear

theorem proposition_5_4 (d : ℕ) (hd : 3 ≤ d) (s : ℝ) (hs1 : (d : ℝ) - 2 < s) (hs2 : s < d)
    (g : E d → ℝ) (m : ℕ) (hm : 0 < m) (G : E (d + m) → ℝ) (r₀ : ℝ)
    (hgG : ∀ x : E d, x ≠ 0 → g x = G (embed d m x)) (hG : ExtensionConds (d + m) s G r₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N → ∀ x : Fin N → E d, Pairwise (fun i j => x i ≠ x j) →
      ∀ μ : E d → ℝ, IsProbDensityLinfty μ → OffDiagIntegrable N (fun a b => g (a - b)) x μ →
      ∀ η : Fin N → ℝ, (∀ i, 0 < η i ∧ η i < min (1 / 2) (r₀ / 2)) →
        (1 / (N : ℝ) ^ 2) * ∑ i, ∑ j ∈ (Finset.univ.erase i).filter (fun j => ‖x i - x j‖ ≤ r₀ / 2),
            max (g (x j - x i) - smear G (η i) (embed d m (x j - x i))) 0
          ≤ modEnergy N g x μ
            + ∑ i, η i ^ (-s) * (1 + |Real.log (η i)| * (if s = 0 then 1 else 0)) / (N : ℝ) ^ 2
            + (C / N) * ∑ i, (lpNorm μ ⊤ * η i ^ ((d : ℝ) - s) + η i ^ 2) := by sorry

end RieszMF.Linear

