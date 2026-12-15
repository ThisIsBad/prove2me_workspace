import Mathlib

open scoped Matrix Kronecker

namespace KeylQIT.Channels

/-- **Stinespring form** (2.15), Keyl, arXiv:quant-ph/0202122v1, Theorem 2.3.2, p. 20: the
operator `V : H₂ → H₁ ⊗ K` (a matrix with rows indexed by `n1 × k`, columns by `n2`) represents
`T : B(H₁) → B(H₂)` when `T(A) = V* (A ⊗ 1_K) V` for every `A ∈ B(H₁)`. -/
def IsStinespringDilation {n1 n2 k : Type} [Fintype n1] [Fintype k] [DecidableEq k]
    (T : Matrix n1 n1 ℂ →ₗ[ℂ] Matrix n2 n2 ℂ) (V : Matrix (n1 × k) n2 ℂ) : Prop :=
  ∀ A : Matrix n1 n1 ℂ, T A = Vᴴ * (A ⊗ₖ (1 : Matrix k k ℂ)) * V

/-- **Minimality** of a Stinespring operator, Keyl, arXiv:quant-ph/0202122v1, Theorem 2.3.2,
p. 20: the span of all `(A ⊗ 1) V φ` with `A ∈ B(H₁)` and `φ ∈ H₂` is (dense in, hence, in finite
dimension, equal to) `H₁ ⊗ K`. -/
def IsMinimalDilation {n1 n2 k : Type} [Fintype n1] [Fintype n2] [Fintype k] [DecidableEq k]
    (V : Matrix (n1 × k) n2 ℂ) : Prop :=
  Submodule.span ℂ {v : n1 × k → ℂ | ∃ (A : Matrix n1 n1 ℂ) (φ : n2 → ℂ),
    v = (A ⊗ₖ (1 : Matrix k k ℂ)) *ᵥ (V *ᵥ φ)} = ⊤

end KeylQIT.Channels
