import Mathlib
import Definitions.Def_LeastMajorized_IsSubmodular
import Definitions.Def_LeastMajorized_subPolyhedron
import Definitions.Def_LeastMajorized_basePolyhedron
import Definitions.Def_LeastMajorized_maxSetFn

namespace LeastMajorized

/-- **Lemma 15**, Schoot Uiterkamp, arXiv:2201.06596v2, p.16: "Let `C ⊂ ℝⁿ` be a closed and
bounded set. If for each permutation `π` of `N` there exists a vector `x* ∈ C` such that for all
`x ∈ C` we have `Σ_{i=1}^k x*_{π(i)} ≥ Σ_{i=1}^k x_{π(i)}` for all `k ∈ N`, then the set function
`f(A) := max_{x∈C} x(A)` is submodular and we have `B(f) ⊆ co(C) ⊆ P(f)`."

**Formalization Note** `C ⊂ ℝⁿ` means `C ⊆ ℝⁿ` (`Fin n → ℝ`); "bounded" is
`Bornology.IsBounded`; `co(C)` is `convexHull ℝ C`. Permutations are `Equiv.Perm (Fin n)`,
0-based, with the paper's `k` equal to `k.val + 1` and `Σ_{i=1}^k x_{π(i)}` the sum over
`i ≤ k`. `f` is `maxSetFn C`, the `sSup` of `{x(A) | x ∈ C}`; the hypothesis gives a point of
`C` (there is always a permutation), so `C` is nonempty, compact, and the supremum is the
paper's maximum. All three clauses of the conclusion are stated. -/
theorem lemma_15_submodular_sandwich {n : ℕ} (C : Set (Fin n → ℝ))
    (hC : IsClosed C) (hCb : Bornology.IsBounded C)
    (hnest : ∀ π : Equiv.Perm (Fin n), ∃ xs ∈ C, ∀ x ∈ C, ∀ k : Fin n,
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => i ≤ k), x (π i) ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => i ≤ k), xs (π i)) :
    IsSubmodular (maxSetFn C) ∧
      basePolyhedron (maxSetFn C) ⊆ convexHull ℝ C ∧
      convexHull ℝ C ⊆ subPolyhedron (maxSetFn C) := by sorry

end LeastMajorized

