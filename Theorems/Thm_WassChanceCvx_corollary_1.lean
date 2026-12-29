import Mathlib
import Definitions.Def_WassChanceCvx_pessimisticSet
import Definitions.Def_WassChanceCvx_slack
import Definitions.Def_WassChanceCvx_VaR
import Definitions.Def_WassChanceCvx_CVaR

open MeasureTheory

namespace WassChanceCvx

/-- **Corollary 1 (reformulation of `𝒳^p` through the slack `f`).**
Shen, Jiang, arXiv:2111.02486v2, Corollary 1, p.7: "For `δ > 0`, it holds that
`𝒳^p = {x ∈ ℝⁿ : δ/ϵ + CVaR_{1−ϵ}(−f(x, ζ)) ≤ (1/ϵ)𝔼[(−f(x, ζ))⁺]` (3),
`0 ≥ VaR_{1−ϵ}(−f(x, ζ))}` (4)", with `f` the normalized slack of p.7 and `ζ ∼ ℙ`.

**Formalization Note.** General affine `A(x)`, `b(x)`; any Borel probability measure `P`. Stated
pointwise for `x` with `A(x) ≠ 0` (where `f(x, ·)` is defined), with the paper's standing
implication `aᵢ(x) = 0 ⇒ bᵢ(x) ≥ 0` (pp.6–7, "assuming the above implication without loss of
generality") required at that `x`, and with `𝔼[(−f(x, ζ))⁺] < ∞` (otherwise (3) compares `∞` with
`∞`). -/
theorem corollary_1
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n k : ℕ}
    (A : (Fin n → ℝ) →ᵃ[ℝ] (Fin k → StrongDual ℝ E)) (b : (Fin n → ℝ) →ᵃ[ℝ] (Fin k → ℝ))
    (P : Measure E) [IsProbabilityMeasure P] (δ ϵ : ℝ) (hδ : 0 < δ) (hϵ0 : 0 < ϵ) (hϵ1 : ϵ < 1)
    (x : Fin n → ℝ) (hA : A x ≠ 0) (himp : ∀ i, A x i = 0 → 0 ≤ b x i)
    (hint : Integrable (fun ζ => max (-slack (A x) (b x) ζ) 0) P) :
    x ∈ pessimisticSet A b P δ ϵ ↔
      (δ / ϵ + CVaR (1 - ϵ) (P.map (fun ζ => -slack (A x) (b x) ζ)) ≤
          (1 / ϵ) * ∫ ζ, max (-slack (A x) (b x) ζ) 0 ∂P) ∧
        0 ≥ VaR (1 - ϵ) (P.map (fun ζ => -slack (A x) (b x) ζ)) := by sorry

end WassChanceCvx

