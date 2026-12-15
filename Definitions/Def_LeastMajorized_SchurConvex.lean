import Mathlib
import Definitions.Def_RetailVariety_Fashion_Majorization

namespace LeastMajorized

/-- **Schur-convex function**, Schoot Uiterkamp, arXiv:2201.06596v2, §3.1, p.7: "A function
`Φ: ℝⁿ → ℝ` is said to be Schur-convex if it preserves the order of majorization, i.e., if
`Φ(x) ≤ Φ(y)` whenever `x ≺ y`."

**Formalization Note** `x ≺ y` is the published `RetailVariety.Fashion.Majorized x y`: the
decreasing rearrangements `x↓ = x ∘ σx`, `y↓ = y ∘ σy` (antitone) have equal totals and
`Σ_{i=1}^k x↓ᵢ ≤ Σ_{i=1}^k y↓ᵢ` for `1 ≤ k < n`. This is the paper's equivalent form
"`x ≺↓ y` and `x(N) = y(N)`" (p.7; the case `k = n` of `≺↓` is the equality of totals).
Continuity is not part of the definition; it is a separate hypothesis wherever the paper
says "continuous Schur-convex". -/
def SchurConvex {n : ℕ} (Φ : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ x y : Fin n → ℝ, RetailVariety.Fashion.Majorized x y → Φ x ≤ Φ y

end LeastMajorized
