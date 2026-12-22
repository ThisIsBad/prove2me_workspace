import Mathlib
import Definitions.Def_SpectralContrastive_Basic

open Matrix

namespace SpectralContrastive

theorem main_population_bound :
    ∃ C : ℝ, ∀ (Xbar X : Type) [Fintype Xbar] [Fintype X] [DecidableEq X] (r k : ℕ)
      (P : Xbar → ℝ) (A : Xbar → X → ℝ), IsAugModel P A → 2 * r ≤ k →
      ∀ (y : Xbar → Fin r) (α : ℝ), 0 < α → (∃ g : X → Fin r, labelDisagree P A y g ≤ α) →
      ∀ f : X → Fin k → ℝ, (∀ f' : X → Fin k → ℝ, scLoss P A f ≤ scLoss P A f') →
      (0 < sparsestPartition (augWeight P A) (k / 2) →
        linearProbeError P A y f ≤
          C * (α / sparsestPartition (augWeight P A) (k / 2) ^ 2) * Real.log k) ∧
      (∀ (m : ℕ) (ρ : ℝ), 0 < ρ → ρ ≤ sparsestPartition (augWeight P A) (m + 1) → 2 * m < k →
        linearProbeError P A y f ≤ C * (α / ρ ^ 2) * Real.log k) := by sorry

end SpectralContrastive

