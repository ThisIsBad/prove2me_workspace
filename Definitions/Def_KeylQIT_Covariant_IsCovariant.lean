import Mathlib

open scoped Matrix

namespace KeylQIT.Covariant

/-- **Covariant map** (3.42), Keyl, *Fundamentals of Quantum Information Theory*,
arXiv:quant-ph/0202122v1, Subsection 3.2.2, p. 32. For a group `G` and unitary representations
`π₁ : G → U(H₁)`, `π₂ : G → U(H₂)` (group homomorphisms into the unitary groups, `H_j = ℂ^{n_j}`),
a linear map `T : B(H₁) → B(H₂)` is covariant with respect to `π₁` and `π₂` when
`T[π₁(U) A π₁(U)*] = π₂(U) T[A] π₂(U)*` for all `A ∈ B(H₁)` and all `U ∈ G`. -/
def IsCovariant {G : Type*} [Group G] {n1 n2 : Type} [Fintype n1] [DecidableEq n1]
    [Fintype n2] [DecidableEq n2]
    (π1 : G →* Matrix.unitaryGroup n1 ℂ) (π2 : G →* Matrix.unitaryGroup n2 ℂ)
    (T : Matrix n1 n1 ℂ →ₗ[ℂ] Matrix n2 n2 ℂ) : Prop :=
  ∀ (U : G) (A : Matrix n1 n1 ℂ),
    T ((π1 U : Matrix n1 n1 ℂ) * A * (π1 U : Matrix n1 n1 ℂ)ᴴ) =
      (π2 U : Matrix n2 n2 ℂ) * T A * (π2 U : Matrix n2 n2 ℂ)ᴴ

end KeylQIT.Covariant
