import Mathlib
import Definitions.Def_LeastMajorized_IsLeastWeakSuperABMajorized

namespace LeastMajorized

/-- **Lemma 14**, Schoot Uiterkamp, arXiv:2201.06596v2, p.15: "Let `C ⊂ ℝⁿ` be a closed and
bounded set. Suppose that `C` has a least weakly `(1, b)`-supermajorized element for each
`b ∈ ℝⁿ`. Then for each permutation `π` of `N`, there exists a vector `x* ∈ C` such that for all
`x ∈ C` we have `Σ_{i=1}^k x*_{π(i)} ≥ Σ_{i=1}^k x_{π(i)}` for all `k ∈ N`."

**Formalization Note** `ℝⁿ` is `Fin n → ℝ`, `C ⊂ ℝⁿ` means `C ⊆ ℝⁿ`, "bounded" is
`Bornology.IsBounded`. `(1, b)` is `a = fun _ => 1`. A permutation of `N` is
`Equiv.Perm (Fin n)`, 0-based: the paper's index `k ∈ {1, …, n}` is `k : Fin n` with the paper's
`k` equal to `k.val + 1`, and `Σ_{i=1}^k x_{π(i)}` is the sum of `x (π i)` over `i ≤ k`. -/
theorem lemma_14_maximal_nested_sums {n : ℕ} (C : Set (Fin n → ℝ))
    (hC : IsClosed C) (hCb : Bornology.IsBounded C)
    (hleast : ∀ b : Fin n → ℝ, ∃ x, IsLeastWeakSuperABMajorized (fun _ => 1) b C x) :
    ∀ π : Equiv.Perm (Fin n), ∃ xs ∈ C, ∀ x ∈ C, ∀ k : Fin n,
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => i ≤ k), x (π i) ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => i ≤ k), xs (π i) := by sorry

end LeastMajorized

