import Mathlib
import Definitions.Def_ConvBoundsQA_qPlus
import Definitions.Def_ConvBoundsQA_Lam
import Definitions.Def_ConvBoundsQA_LowerME

open MeasureTheory

namespace ConvBoundsQA

/-- Proof of Theorem 1(iii), p.41: the assumption `Σ_{i=1}^n μᵢ(q⁺₀(μᵢ), q⁻₁(μᵢ)] ⩽ 1` allows for the
existence of a lower mutually exclusive random vector `(X₁, …, Xₙ)` with `Xᵢ ∼ μᵢ`
(Blanchet, Lam, Liu, Wang, *Convolution Bounds on Quantile Aggregation*, arXiv:2007.09320v5, p.41).

**Formalization Note** The interval `(q⁺₀(μᵢ), q⁻₁(μᵢ)]` is the set of reals `x` with
`q⁺₀(μᵢ) < x ⩽ q⁻₁(μᵢ)` in `EReal` (open at the left end, closed at the right end, as printed). The
random vector is its law `π ∈ Γ(μ)`. -/
theorem lower_me_exists {n : ℕ} (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (h : ∑ i, μ i {x : ℝ | qPlus 0 (μ i) < (x : EReal) ∧ (x : EReal) ≤ qMinus 1 (μ i)} ≤ 1) :
    ∃ π ∈ Gam μ, LowerME μ π := by sorry

end ConvBoundsQA

