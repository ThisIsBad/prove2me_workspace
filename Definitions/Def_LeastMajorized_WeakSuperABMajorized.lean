import Mathlib

namespace LeastMajorized

/-- **Weak `(a, b)`-supermajorization**, Schoot Uiterkamp, arXiv:2201.06596v2, §3.2, p.9: `x` is
weakly `(a, b)`-supermajorized by `y`, written `x ≺↑_(a,b) y`, "if for all non-increasing
continuous convex functions `φ` we have `Σ_{i∈N} aᵢ φ((xᵢ + bᵢ)/aᵢ) ≤ Σ_{i∈N} aᵢ φ((yᵢ + bᵢ)/aᵢ)`."

**Formalization Note** `φ : ℝ → ℝ` non-increasing is `Antitone φ`; convex is
`ConvexOn ℝ Set.univ φ`; continuity is kept as printed. There is no equal-sum clause. The
relation is written for every `a`; the paper fixes `a ∈ ℝⁿ_{>0}`, and the mission uses it only
with `a = (1, …, 1)`. -/
def WeakSuperABMajorized {n : ℕ} (a b x y : Fin n → ℝ) : Prop :=
  ∀ φ : ℝ → ℝ, Antitone φ → ConvexOn ℝ Set.univ φ → Continuous φ →
    ∑ i, a i * φ ((x i + b i) / a i) ≤ ∑ i, a i * φ ((y i + b i) / a i)

end LeastMajorized
