import Mathlib
import Definitions.Def_ConvBoundsQA_qPlus

open MeasureTheory

namespace ConvBoundsQA

/-- Definition EC.1 (lower mutual exclusivity): a random vector `(X₁, …, Xₙ) ∼ π` with `Xᵢ ∼ μᵢ` is
lower mutually exclusive if `ℙ(Xᵢ > q⁺₀(μᵢ), Xⱼ > q⁺₀(μⱼ)) = 0` for all `i ≠ j`
(Blanchet, Lam, Liu, Wang, arXiv:2007.09320v5, Definition EC.1, p.41).

**Formalization Note** The random vector is its joint law `π` on `Fin n → ℝ`; the requirement
`Xᵢ ∼ μᵢ` is `π ∈ Gam μ`, stated separately where the predicate is used. The comparison with
`q⁺₀(μᵢ) ∈ [−∞, ∞)` is made in `EReal`. -/
def LowerME {n : ℕ} (μ : Fin n → Measure ℝ) (π : Measure (Fin n → ℝ)) : Prop :=
  ∀ i j, i ≠ j →
    π {x | qPlus 0 (μ i) < ((x i : ℝ) : EReal) ∧ qPlus 0 (μ j) < ((x j : ℝ) : EReal)} = 0

/-- Definition EC.1 (upper mutual exclusivity): `ℙ(Xᵢ < q⁻₁(μᵢ), Xⱼ < q⁻₁(μⱼ)) = 0` for all
`i ≠ j` (Blanchet, Lam, Liu, Wang, arXiv:2007.09320v5, Definition EC.1, p.41).

**Formalization Note** As for `LowerME`; `q⁻₁(μᵢ) ∈ (−∞, ∞]` is compared in `EReal`. -/
def UpperME {n : ℕ} (μ : Fin n → Measure ℝ) (π : Measure (Fin n → ℝ)) : Prop :=
  ∀ i j, i ≠ j →
    π {x | ((x i : ℝ) : EReal) < qMinus 1 (μ i) ∧ ((x j : ℝ) : EReal) < qMinus 1 (μ j)} = 0

end ConvBoundsQA
