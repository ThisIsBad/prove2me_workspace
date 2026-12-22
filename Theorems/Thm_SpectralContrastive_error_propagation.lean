import Mathlib
import Definitions.Def_SpectralContrastive_Basic

open Matrix

namespace SpectralContrastive

theorem error_propagation :
    ∃ C : ℝ, ∀ (Xbar X : Type) [Fintype Xbar] [Fintype X] [DecidableEq X] (r k : ℕ)
      (P : Xbar → ℝ) (A : Xbar → X → ℝ), IsAugModel P A → 4 * r + 2 ≤ k →
      k ≤ Fintype.card X →
      ∀ (y : Xbar → Fin r) (α : ℝ), 0 < α → (∃ g : X → Fin r, labelDisagree P A y g ≤ α) →
      0 < sparsestPartition (augWeight P A) (k / 2) →
      0 < adjEig (augWeight P A) (3 * k / 4) - adjEig (augWeight P A) k →
      ∀ fstar : X → Fin k → ℝ, (∀ f' : X → Fin k → ℝ, scLoss P A fstar ≤ scLoss P A f') →
      ∀ (ε : ℝ), 0 < ε → ∀ fhat : X → Fin k → ℝ, scLoss P A fhat < scLoss P A fstar + ε →
      ∃ B : Matrix (Fin k) (Fin r) ℝ,
        (lapEig (augWeight P A) k < 1 →
          frobNorm B ≤ 2 * (k + 1) / (1 - lapEig (augWeight P A) k)) ∧
        probeError P A y fhat B ≤
          C * (α / sparsestPartition (augWeight P A) (k / 2) ^ 2 * Real.log k +
            k * ε / (adjEig (augWeight P A) (3 * k / 4) - adjEig (augWeight P A) k) ^ 2) := by sorry

end SpectralContrastive

