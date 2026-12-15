import Mathlib
import Definitions.Def_ConvBoundsQA_qPlus
import Definitions.Def_ConvBoundsQA_Lam
import Definitions.Def_ConvBoundsQA_LowerME

open MeasureTheory

namespace ConvBoundsQA

/-- Proof of Theorem 2(v), p.44: (a) the assumption `Σ_{i=1}^n μᵢ[q⁺₀(μᵢ), q⁻₁(μᵢ)) ⩽ 1` allows for the
existence of an upper mutually exclusive random vector `(X₁, …, Xₙ)` with `Xᵢ ∼ μᵢ`; (b) for such a
vector, `q⁺₀(Σᵢ Xᵢ) = min_{1⩽i⩽n} (q⁺₀(μᵢ) + Σ_{j≠i} q⁻₁(μⱼ))`
(Blanchet, Lam, Liu, Wang, *Convolution Bounds on Quantile Aggregation*, arXiv:2007.09320v5, p.44).

**Formalization Note** The interval `[q⁺₀(μᵢ), q⁻₁(μᵢ))` is the set of reals `x` with
`q⁺₀(μᵢ) ⩽ x < q⁻₁(μᵢ)` in `EReal` (closed at the left end, open at the right end, as printed). The
random vector is its law `π ∈ Γ(μ)` and `Σᵢ Xᵢ` has law `λ_π`. Clause (b) is stated for every upper
mutually exclusive `π ∈ Γ(μ)`; the minimum is the `EReal` infimum over `i`, and `n ⩾ 1`. The sums are
`EReal` sums; for an upper mutually exclusive coupling `Σᵢ μᵢ(−∞, q⁻₁(μᵢ)) ⩽ 1`, so no term
`q⁺₀(μᵢ) + Σ_{j≠i} q⁻₁(μⱼ)` contains both `−∞` and `+∞`. The trailing "`⩾ inf …`" on p.44 is a step
of the proof and not part of this statement. -/
theorem upper_me {n : ℕ} (hn : 0 < n) (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] :
    (∑ i, μ i {x : ℝ | qPlus 0 (μ i) ≤ (x : EReal) ∧ (x : EReal) < qMinus 1 (μ i)} ≤ 1 →
        ∃ π ∈ Gam μ, UpperME μ π) ∧
      (∀ π ∈ Gam μ, UpperME μ π →
        qPlus 0 (aggLaw π) = ⨅ i, (qPlus 0 (μ i) + ∑ j ∈ Finset.univ.erase i, qMinus 1 (μ j))) := by sorry

end ConvBoundsQA

