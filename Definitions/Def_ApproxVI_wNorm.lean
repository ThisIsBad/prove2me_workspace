import Mathlib

namespace ApproxVI

/-- The weighted max-norm of Ramaswamy & Bhatnagar, *Analyzing Approximate Value Iteration
Algorithms*, arXiv:1709.04673v5, §3.1, p.7: given `ν = (ν₁, …, ν_d)` with `νᵢ > 0`,
`‖x‖_ν = max { |xᵢ| / νᵢ | 1 ≤ i ≤ d }`.

**Formalization Note** `ℝ^d` is `Fin d → ℝ`, states indexed from `0`. The maximum is written
as `⨆ i, |x i| / ν i` over the finite index type; every statement using it assumes
`∀ i, 0 < ν i`, as the page does. For `d = 0` the supremum over the empty index type is `0`,
the only value a norm on the zero space can take. -/
noncomputable def wNorm {d : ℕ} (ν x : Fin d → ℝ) : ℝ :=
  ⨆ i, |x i| / ν i

end ApproxVI
