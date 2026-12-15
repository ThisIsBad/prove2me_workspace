import Mathlib

namespace RegretBandits.Stochastic

/-- `kl(p, q) = p ln(p/q) + (1 - p) ln((1 - p)/(1 - q))`, the Kullback–Leibler divergence between
Bernoulli distributions of parameters `p` and `q` (Bubeck and Cesa-Bianchi, arXiv:1204.5721v2,
p. 12). With Lean's conventions `0 * x = 0`, the formula gives the book's values for every
`p ∈ [0, 1]` and `q ∈ (0, 1)`; at `q ∈ {0, 1}`, `p ≠ q`, the book's value is `+∞` and this real
formula returns a junk value, so every statement using it excludes that case. -/
noncomputable def klBern (p q : ℝ) : ℝ :=
  p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q))

end RegretBandits.Stochastic
