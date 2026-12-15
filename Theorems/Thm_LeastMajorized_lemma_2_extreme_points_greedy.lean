import Mathlib
import Definitions.Def_LeastMajorized_IsSubmodular
import Definitions.Def_LeastMajorized_basePolyhedron

namespace LeastMajorized

/-- **Lemma 2**, Schoot Uiterkamp, arXiv:2201.06596v2, p.5 (the paper cites Theorem 3.4 of
Fujishige and Tomizawa, *A note on submodular functions on distributive lattices*, J. Oper. Res.
Soc. Japan 26(4), 1983): "For each extreme point `z` of a (integral) base
polyhedron defined by a (integral) submodular function `f`, there exists a permutation `π` of `N`
such that `z_{π(1)} = f({π(1)})` and `z_{π(k)} = f({π(1), …, π(k)}) − f({π(1), …, π(k − 1)})`
for each `k ∈ {2, …, n}`."

**Formalization Note** The real statement is formalized; the parenthetical integral reading is
the special case of an integer-valued `f`, which it covers. A permutation of `N` is
`Equiv.Perm (Fin n)`, 0-based: for `k : Fin n`, `{π(1), …, π(k)}` is the image under `π` of
`{j | j ≤ k}` and `{π(1), …, π(k − 1)}` the image of `{j | j < k}`. The case `k = 1` of the
paper is `k = 0` here, where the second set is `∅` and `f(∅) = 0` (part of `IsSubmodular`), so
one formula covers both of the paper's cases. Extreme points are Mathlib's
`Set.extremePoints ℝ`. -/
theorem lemma_2_extreme_points_greedy {n : ℕ} (f : Finset (Fin n) → ℝ)
    (hf : IsSubmodular f) (z : Fin n → ℝ) (hz : z ∈ Set.extremePoints ℝ (basePolyhedron f)) :
    ∃ π : Equiv.Perm (Fin n), ∀ k : Fin n,
      z (π k) = f ((Finset.univ.filter (fun j : Fin n => j ≤ k)).image π) -
        f ((Finset.univ.filter (fun j : Fin n => j < k)).image π) := by sorry

end LeastMajorized

