import Mathlib
import Definitions.Def_LeastMajorized_subPolyhedron

namespace LeastMajorized

/-- **Base polyhedron** `B(f)`, Schoot Uiterkamp, arXiv:2201.06596v2, §2.2, p.5:
`B(f) := {x ∈ P(f) | x(N) = f(N)}`, with `N = {1, …, n}` the whole ground set.

**Formalization Note** `N` is `Finset.univ : Finset (Fin n)`. Defined for every set function
`f`; submodularity is a hypothesis of the theorems that use it. -/
def basePolyhedron {n : ℕ} (f : Finset (Fin n) → ℝ) : Set (Fin n → ℝ) :=
  {x | x ∈ subPolyhedron f ∧ ∑ i, x i = f Finset.univ}

end LeastMajorized
