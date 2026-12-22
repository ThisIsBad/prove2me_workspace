import Mathlib

open Filter

namespace FDivToolkit

/-- The Weibull-type tail assumption `ϕ ∈ Θ(x^k)` with `ϕ = −log f`, Kruse, Schneider & Schweizer,
SSRN 3680475 (Aug 25, 2020), §3.1, p.12, and footnote 12:
`0 < lim inf_{x→∞} ϕ(x)/x^k ≤ lim sup_{x→∞} ϕ(x)/x^k < ∞`.

**Formalization Note.** The paper's `ϕ` is `+∞` where `f = 0`, whereas `Real.log 0 = 0`. A finite
lim sup forces `f x > 0` eventually, so that positivity is written out. The two bounds with
constants `c₁ > 0` and `c₂` are the lim inf and lim sup conditions. -/
def WeibullTail (f : ℝ → ℝ) (k : ℝ) : Prop :=
  ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ ∀ᶠ x in atTop,
    0 < f x ∧ c₁ * x ^ k ≤ -Real.log (f x) ∧ -Real.log (f x) ≤ c₂ * x ^ k

end FDivToolkit
