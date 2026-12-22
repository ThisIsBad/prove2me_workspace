import Mathlib
import Definitions.Def_SpectralContrastive_Basic

open Matrix

namespace SpectralContrastive

theorem probe_error_sparsest_bound :
    ∃ (c : ℝ) (K : ℕ), ∀ (Xbar X : Type) [Fintype Xbar] [Fintype X] [DecidableEq X]
      (r k k' : ℕ) (ζ : ℝ) (P : Xbar → ℝ) (A : Xbar → X → ℝ), IsAugModel P A →
      1 ≤ k → 1 ≤ k' → r ≤ k' → 0 < ζ → ζ < 1 → (k : ℝ) + 1 = (1 + ζ) * k' →
      ∀ (y : Xbar → Fin r) (yhat : X → Fin r) (f : X → Fin k → ℝ),
      (∀ f' : X → Fin k → ℝ, scLoss P A f ≤ scLoss P A f') →
      0 < sparsestPartition (augWeight P A) k' →
      ∃ B : Matrix (Fin k) (Fin r) ℝ,
        probeSqLoss P A y f B ≤
          c * ((1 + 1 / ζ) ^ K * Real.log (k + 1) * cutWeight (augWeight P A) yhat /
            sparsestPartition (augWeight P A) k' ^ 2 + labelDisagree P A y yhat) ∧
        (∀ g : X → Fin r, IsProbePred f B g →
          labelDisagree P A y g ≤
            2 * c * ((1 + 1 / ζ) ^ K * Real.log (k + 1) * cutWeight (augWeight P A) yhat /
              sparsestPartition (augWeight P A) k' ^ 2 + labelDisagree P A y yhat)) ∧
        (lapEig (augWeight P A) k < 1 → frobNorm B ≤ 1 / (1 - lapEig (augWeight P A) k)) := by sorry

end SpectralContrastive

