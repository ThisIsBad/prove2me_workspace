import Mathlib
import Definitions.Def_GenEllipPot_Potential_Model

open MeasureTheory Matrix

namespace GenEllipPot.Potential

/-- The quadratic form bound stated in the proof of Theorem 2.1, p. 10. -/
theorem quadratic_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (d : ℕ)
    (M : Model Ω μ d) (t : ℕ) (ht : 1 ≤ t) :
    ∀ᵐ ω ∂μ, M.A t ω ⬝ᵥ (postCov μ M.F M.Θ t ω *ᵥ M.A t ω) ≤ 1 := by sorry

end GenEllipPot.Potential

