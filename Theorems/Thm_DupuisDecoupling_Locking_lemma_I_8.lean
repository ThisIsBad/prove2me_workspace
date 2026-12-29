import Mathlib

open Matrix MeasureTheory
open scoped ComplexOrder

set_option autoImplicit false

namespace DupuisDecoupling.Locking

/-- **Lemma I.8 (Operator Chernoff bound)** (p. xvii), corrected: rate
`α((1 + η) ln(1 + η) − η)` in place of `αη²/(2 ln 2)`, for every `η > 0`. Let `X_1, …, X_M` be
i.i.d. random operators on `A` with `0 ⩽ X_j ⩽ I` and `A = 𝔼 X_j ⩾ α I`. Then
`Pr{(1/M) Σ_j X_j ⋠ (1 + η) A} ⩽ 2|A| exp(−M α ((1 + η) ln(1 + η) − η))`.
The i.i.d. family is `X_j(ω) = f(ω_j)` under the product of `M` copies of a probability measure
`ν`; `f` is entrywise measurable and `𝔼 X_j` is taken entrywise (the entries are bounded, hence
integrable). -/
theorem lemma_I_8 {A T : Type} [Fintype A] [DecidableEq A] [MeasurableSpace T]
    (ν : Measure T) [IsProbabilityMeasure ν] (f : T → Matrix A A ℂ)
    (hf : ∀ i j, Measurable fun t => f t i j)
    (hpos : ∀ t, (f t).PosSemidef) (hle : ∀ t, (1 - f t).PosSemidef)
    (EX : Matrix A A ℂ) (hEX : ∀ i j, EX i j = ∫ t, f t i j ∂ν)
    (α : ℝ) (hα : (EX - (α : ℂ) • (1 : Matrix A A ℂ)).PosSemidef)
    (η : ℝ) (hη : 0 < η) (M : ℕ) :
    (Measure.pi fun _ : Fin M => ν).real
        {ω | ¬ ((((1 + η : ℝ)) : ℂ) • EX - ((M : ℂ))⁻¹ • ∑ j, f (ω j)).PosSemidef}
      ≤ 2 * (Fintype.card A : ℝ) *
          Real.exp (-((M : ℝ) * α * ((1 + η) * Real.log (1 + η) - η))) := by sorry

end DupuisDecoupling.Locking

