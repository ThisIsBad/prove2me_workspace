import Mathlib

namespace LeastMajorized

/-- **Submodular set function**, Schoot Uiterkamp, *A characterization of simultaneous
optimization, majorization, and (bi)submodular polyhedra*, arXiv:2201.06596v2, §2.2, p.5:
"A set function `f: 2^N → ℝⁿ` is submodular if `f(A) + f(B) ≥ f(A ∪ B) + f(A ∩ B)` for all
`A, B ∈ 2^N`, where we assume that `f(∅) = 0`."

**Formalization Note** The ground set `N = {1, …, n}` is `Fin n` (0-based) and `2^N` is
`Finset (Fin n)`. The printed codomain `ℝⁿ` is a typo for `ℝ` (the values `f(A)` are compared
with the scalars `x(A)` in `P(f)`). The normalization `f(∅) = 0` is part of the definition, as
in the paper. -/
def IsSubmodular {n : ℕ} (f : Finset (Fin n) → ℝ) : Prop :=
  f ∅ = 0 ∧ ∀ A B : Finset (Fin n), f (A ∪ B) + f (A ∩ B) ≤ f A + f B

end LeastMajorized
