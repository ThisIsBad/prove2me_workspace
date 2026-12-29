import Mathlib

open MeasureTheory

namespace WassChanceCvx

/-- **Conditional value-at-risk.**
Shen, Jiang, arXiv:2111.02486v2, Definition 5, p.6: "its `(1 − ϵ)`-CVaR is defined through
`CVaR_{1−ϵ}(X) := min_γ {γ + (1/ϵ) 𝔼[(X − γ)⁺]}`."

`CVaR β μ = inf_{γ ∈ ℝ} {γ + (1/(1 − β)) ∫ (x − γ)⁺ dμ(x)}` for a law `μ` on `ℝ`; with
`β = 1 − ϵ` the factor `1/(1 − β)` is `1/ϵ`, so `CVaR (1 - ϵ) (law of X)` is `CVaR_{1−ϵ}(X)`.

**Formalization Note.** The minimum is written as the real infimum `⨅ γ`. When `𝔼[X⁺] < ∞` and
`μ` is a probability measure with `β ∈ (0, 1)`, the objective is finite, bounded below and its
infimum is attained, so this is the paper's minimum. The expectation is a Bochner integral, which
is `0` for a non-integrable integrand; every statement that uses `CVaR` assumes `𝔼[X⁺] < ∞` or
applies it to a variable bounded above. -/
noncomputable def CVaR (β : ℝ) (μ : Measure ℝ) : ℝ :=
  ⨅ γ : ℝ, γ + (1 / (1 - β)) * ∫ x, max (x - γ) 0 ∂μ

end WassChanceCvx
