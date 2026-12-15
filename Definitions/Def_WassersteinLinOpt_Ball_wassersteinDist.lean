import Mathlib

open MeasureTheory
open scoped ENNReal NNReal

namespace WassersteinLinOpt.Ball

/-- Couplings `Π(μ₁, μ₂)` (Yue–Kuhn–Wiesemann, p. 1108, below Eq. (1)): the measures `γ` on
`X × X` whose first marginal is `μ₁` and whose second marginal is `μ₂`. Both projections are
measurable, so `Measure.map` is never the junk zero measure here; a measure with probability
marginals is automatically a probability measure. -/
def couplings {X : Type*} [MeasurableSpace X] (μ₁ μ₂ : Measure X) : Set (Measure (X × X)) :=
  {γ | γ.map Prod.fst = μ₁ ∧ γ.map Prod.snd = μ₂}

/-- The `p`-th Wasserstein distance, Eq. (1), p. 1108:
`W_p(μ₁, μ₂) = (inf_{γ ∈ Π(μ₁, μ₂)} ∫_{X×X} d^p(x₁, x₂) dγ(x₁, x₂))^{1/p}`.
It is valued in `ℝ≥0∞`, so it is `⊤` (not a junk real) for measures without a finite `p`-th
moment, which the paper explicitly allows (p. 1109). -/
noncomputable def wassersteinDist {X : Type*} [MetricSpace X] [MeasurableSpace X] (p : ℝ)
    (μ₁ μ₂ : ProbabilityMeasure X) : ℝ≥0∞ :=
  (⨅ γ ∈ couplings (μ₁ : Measure X) (μ₂ : Measure X),
      ∫⁻ z, ENNReal.ofReal (dist z.1 z.2 ^ p) ∂γ) ^ (1 / p)

end WassersteinLinOpt.Ball
