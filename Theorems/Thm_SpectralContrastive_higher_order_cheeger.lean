import Mathlib
import Definitions.Def_SpectralContrastive_Basic

open Matrix

namespace SpectralContrastive

theorem higher_order_cheeger :
    ∃ (C : ℝ) (K : ℕ), ∀ (V : Type) [Fintype V] [DecidableEq V] (w : V → V → ℝ),
      IsWeightedGraph w → ∀ (t s : ℕ) (ζ : ℝ), 0 < ζ → 1 ≤ t → (1 + ζ) * (t : ℝ) = s →
      s ≤ Fintype.card V →
      ∃ σ : V → Fin t, Function.Surjective σ ∧ ∀ i : Fin t,
        conductance w (Finset.univ.filter fun x => σ x = i) ≤
          C * (1 + 1 / ζ) ^ K * Real.sqrt (lapEig w s * Real.log t) := by sorry

end SpectralContrastive

