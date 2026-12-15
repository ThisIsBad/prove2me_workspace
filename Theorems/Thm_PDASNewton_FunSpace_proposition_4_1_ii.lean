import Mathlib
import Definitions.Def_PDASNewton_FunSpace_Setting

namespace PDASNewton.FunSpace

open MeasureTheory
open scoped ENNReal

/-- Proposition 4.1(ii), p. 11: for `1 ≤ p < q ≤ ∞` on a finite measure space, `max(0, ·)` is
slantly differentiable from `L^q` to `L^p` with slanting function `G_m` of (4.1), for every `δ`:
property (A) holds at every `y ∈ L^q`. -/
theorem proposition_4_1_ii {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (p q : ℝ≥0∞) (hp : 1 ≤ p) (hpq : p < q) (δ : ℝ) :
    ∀ y : α → ℝ, MemLp y q μ → MaxSlantingAt μ p q δ y := by sorry

end PDASNewton.FunSpace

