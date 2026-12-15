import Mathlib

namespace ApproxVI

/-- The standard Euclidean norm `‖z‖ = √(z₁² + … + z_d²)` on `ℝ^d`, as written in
Ramaswamy & Bhatnagar, *Analyzing Approximate Value Iteration Algorithms*, arXiv:1709.04673v5,
§5, proof of Lemma 2, p.14 ("‖z‖ = √(z₁² + . . . + z_d²) is the standard Euclidean norm").
It is the unsubscripted norm `‖·‖` of (AV5) (p.7), of the Marchaud condition (p.5), of (11)
(p.15) and of Lemma 7 (p.27).

**Formalization Note** `ℝ^d` is `Fin d → ℝ` (states indexed from `0`). Mathlib's `‖z‖` on
`Fin d → ℝ` is the sup norm `‖z‖_∞`, not the Euclidean norm, so the Euclidean norm is written
out explicitly here. -/
noncomputable def euclNorm {d : ℕ} (z : Fin d → ℝ) : ℝ :=
  Real.sqrt (∑ i, z i ^ 2)

end ApproxVI
