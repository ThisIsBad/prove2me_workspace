import Mathlib
import Definitions.Def_RegevLWE_GaussConv_Gaussian
import Definitions.Def_RegevLWE_GaussConv_Lattice

namespace RegevLWE.SmoothingLB

/-- The first successive minimum `λ₁(L)`, the length of a shortest nonzero vector of `L`
(p. 34:18), written as the infimum of the norms of the nonzero vectors of `L`. Defined for any
`ℤ`-submodule of `ℝⁿ`, so it applies to the dual lattice `L*` (`RegevLWE.GaussConv.dual L`) as well. -/
noncomputable def lambda1 {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sInf {r : ℝ | ∃ v ∈ L, v ≠ 0 ∧ ‖v‖ = r}

/-- The `n`-th successive minimum `λ_n(L)` (p. 34:18): the minimum, over all sets of `n` linearly
independent vectors of `L`, of the length of the longest vector in the set; written as the
infimum of the `r` such that `L` contains `n` linearly independent vectors of norm at most `r`. -/
noncomputable def lambdaN {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sInf {r : ℝ | ∃ v : Fin n → EuclideanSpace ℝ (Fin n),
    LinearIndependent ℝ v ∧ ∀ i, v i ∈ L ∧ ‖v i‖ ≤ r}

end RegevLWE.SmoothingLB
