import Mathlib

open MeasureTheory

namespace ConvBoundsQA

/-- The set `Γ(μ)` of probability measures on `ℝⁿ` with one-dimensional marginals `μ₁, …, μₙ`
(Blanchet, Lam, Liu, Wang, arXiv:2007.09320v5, §3, p.6).

**Formalization Note** `ℝⁿ` is `Fin n → ℝ`; the `i`-th marginal is the image of `π` under the
coordinate projection `x ↦ x i`. Every coupling is admitted (not only the product or the comonotone
one); no atomless probability space is needed. -/
def Gam {n : ℕ} (μ : Fin n → Measure ℝ) : Set (Measure (Fin n → ℝ)) :=
  {π | IsProbabilityMeasure π ∧ ∀ i, π.map (fun x => x i) = μ i}

/-- The aggregate law `λ_π`: `λ_π(−∞, x] = π{x₁ + ⋯ + xₙ ⩽ x}`, the law of `X₁ + ⋯ + Xₙ` when
`(X₁, …, Xₙ) ∼ π` (Blanchet, Lam, Liu, Wang, arXiv:2007.09320v5, §3, pp.6–7). -/
noncomputable def aggLaw {n : ℕ} (π : Measure (Fin n → ℝ)) : Measure ℝ :=
  π.map (fun x => ∑ i, x i)

/-- The set `Λ(μ) = {λ_π : π ∈ Γ(μ)}` of aggregate distribution measures with marginals `μ`
(Blanchet, Lam, Liu, Wang, arXiv:2007.09320v5, §3, p.7). -/
def Lam {n : ℕ} (μ : Fin n → Measure ℝ) : Set (Measure ℝ) :=
  aggLaw '' Gam μ

end ConvBoundsQA
