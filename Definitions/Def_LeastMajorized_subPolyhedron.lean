import Mathlib

namespace LeastMajorized

/-- **Submodular polyhedron** `P(f)`, Schoot Uiterkamp, arXiv:2201.06596v2, §2.2, p.5:
`P(f) := {x ∈ ℝⁿ | x(A) ≤ f(A) ∀ A ∈ 2^N}`, where `x(A) := Σ_{i∈A} xᵢ` (§2.1, p.4).

**Formalization Note** `ℝⁿ` is `Fin n → ℝ`, `2^N` is `Finset (Fin n)`. The set is defined for
every set function `f`, exactly by the paper's formula; submodularity of `f` is a hypothesis of
the theorems that use it. -/
def subPolyhedron {n : ℕ} (f : Finset (Fin n) → ℝ) : Set (Fin n → ℝ) :=
  {x | ∀ A : Finset (Fin n), ∑ i ∈ A, x i ≤ f A}

end LeastMajorized
