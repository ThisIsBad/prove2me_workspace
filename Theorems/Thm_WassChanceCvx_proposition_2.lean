import Mathlib
import Definitions.Def_WassChanceCvx_IsAlphaConcaveMeasure
import Definitions.Def_WassChanceCvx_pessimisticSet
import Definitions.Def_WassChanceCvx_slack
import Definitions.Def_WassChanceCvx_VaR

open MeasureTheory

namespace WassChanceCvx

/-- **Proposition 2 (reformulation of `𝒳^p` for an α-concave reference).**
Shen, Jiang, arXiv:2111.02486v2, Proposition 2, p.7: "Suppose that `ℙ` is α-concave. Then, for
`δ > 0`, it holds that
`𝒳^p = {x ∈ ℝⁿ : δ ≤ ∫_0^{VaR_ϵ(f(x,ζ))} (ℙ[f(x, ζ) ≥ t] − (1 − ϵ)) dt` (5),
`ℙ[A(x)ζ ≤ b(x)] ≥ 1 − ϵ}` (6)."

**Formalization Note.** General affine `A(x)`, `b(x)`. Stated pointwise for `x` with
`A(x) ≠ 0`, where `f(x, ·)` is defined. `VaR_ϵ` is the lower `ϵ`-quantile of the law of
`f(x, ζ)`, `ζ ∼ P`. The integral in (5) is the oriented interval integral `∫ t in 0..v`: when
`v = VaR_ϵ(f(x, ζ)) < 0` it is `−∫_v^0`. `ϵ ∈ (0, 1)` is the standing assumption of p.1. -/
theorem proposition_2
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n k : ℕ}
    (A : (Fin n → ℝ) →ᵃ[ℝ] (Fin k → StrongDual ℝ E)) (b : (Fin n → ℝ) →ᵃ[ℝ] (Fin k → ℝ))
    (P : Measure E) [IsProbabilityMeasure P] (α : EReal) (hP : IsAlphaConcaveMeasure α P)
    (δ ϵ : ℝ) (hδ : 0 < δ) (hϵ0 : 0 < ϵ) (hϵ1 : ϵ < 1) (x : Fin n → ℝ) (hA : A x ≠ 0) :
    x ∈ pessimisticSet A b P δ ϵ ↔
      (δ ≤ ∫ t in (0 : ℝ)..VaR ϵ (P.map (fun ζ => slack (A x) (b x) ζ)),
          ((P {ζ | t ≤ slack (A x) (b x) ζ}).toReal - (1 - ϵ))) ∧
        ENNReal.ofReal (1 - ϵ) ≤ P (safeSet (A x) (b x)) := by sorry

end WassChanceCvx

