import Mathlib

open MeasureTheory Matrix Filter Topology
open scoped ENNReal

namespace QiFixedDesign.Concentration

def response {p N : ℕ} (x : ℕ → Fin p → ℝ) (β₀ : Fin p → ℝ)
    (ω : Fin N → ℝ) : Fin N → ℝ :=
  fun i => β₀ ⬝ᵥ x i.val + ω i

end QiFixedDesign.Concentration
