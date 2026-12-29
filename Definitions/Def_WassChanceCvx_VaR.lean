import Mathlib

open MeasureTheory

namespace WassChanceCvx

/-- **Value-at-risk (lower quantile).**
Shen, Jiang, arXiv:2111.02486v2, Definition 5, p.6: "Let `X` be a random variable, inducing
probability distribution `ℙ_X`. The `(1 − ϵ)`-VaR of `X` is defined through
`VaR_{1−ϵ}(X) := inf{x : ℙ_X[X ≤ x] ≥ 1 − ϵ}`."

`VaR β μ = inf{x ∈ ℝ : μ((−∞, x]) ≥ β}` for a law `μ` on `ℝ`. The paper's `VaR_{1−ϵ}(X)` is
`VaR (1 - ϵ) (law of X)` and its `VaR_ϵ(X)` is `VaR ϵ (law of X)`.

**Formalization Note.** The random variable enters only through its law `μ` (in the statements,
`Measure.map` of a measurable map). The infimum is `sInf` in `ℝ`: for a probability measure and
`β ∈ (0, 1)` the set is nonempty and bounded below, so this is the paper's infimum (attained);
for other arguments the value is Lean's junk `sInf`, which no statement uses. -/
noncomputable def VaR (β : ℝ) (μ : Measure ℝ) : ℝ :=
  sInf {x : ℝ | ENNReal.ofReal β ≤ μ (Set.Iic x)}

end WassChanceCvx
