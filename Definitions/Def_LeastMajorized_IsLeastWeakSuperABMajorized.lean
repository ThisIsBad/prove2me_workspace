import Mathlib
import Definitions.Def_LeastMajorized_WeakSuperABMajorized

namespace LeastMajorized

/-- **Least weakly `(a, b)`-supermajorized element**, Schoot Uiterkamp, arXiv:2201.06596v2, §3.2,
p.9: given `C ⊆ ℝⁿ`, "a vector `x ∈ C` is a least weakly `(a, b)`-supermajorized element of `C`
if `x ≺↑_(a,b) y` for all `y ∈ C`."

**Formalization Note** Membership `x ∈ C` is part of the definition, as in the paper. -/
def IsLeastWeakSuperABMajorized {n : ℕ} (a b : Fin n → ℝ) (C : Set (Fin n → ℝ))
    (x : Fin n → ℝ) : Prop :=
  x ∈ C ∧ ∀ y ∈ C, WeakSuperABMajorized a b x y

end LeastMajorized
