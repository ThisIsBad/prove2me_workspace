import Mathlib

open scoped InnerProductSpace

namespace SilverRateSC

/-- **Moreau envelope of a support function, in max form** (Fact A.1):
`(env₁ σ_K)(x) = max_{g ∈ K} {⟨g, x⟩ − ½‖g‖²}` for a compact convex `K ⊂ ℝ²` containing `0`.

Liu, Ye, *Silver Rate Is (Almost) Optimal for Gradient Descent: The Strongly Convex Case*,
arXiv:2609.26873, Fact A.1, p. 29.

**Formalization Note** The value is the real supremum of `g ↦ ⟨g, x⟩ − ½‖g‖²` over `K`. Every
statement using it assumes `K` compact and nonempty (it contains `0`), so the image is a nonempty
compact set of reals and the supremum is the maximum; no junk value arises. -/
noncomputable def envSupp (K : Set (EuclideanSpace ℝ (Fin 2))) (x : EuclideanSpace ℝ (Fin 2)) :
    ℝ :=
  sSup ((fun g => ⟪g, x⟫_ℝ - ‖g‖ ^ 2 / 2) '' K)

end SilverRateSC
