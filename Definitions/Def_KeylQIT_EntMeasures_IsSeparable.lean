import Mathlib
import Definitions.Def_WildeQIT_IsDensityOperator

open scoped Kronecker

namespace KeylQIT.EntMeasures

/-- **Separable state** (Keyl, *Fundamentals of Quantum Information Theory*,
arXiv:quant-ph/0202122v1, Definition 2.2.5, p. 18): a state `ρ` of the composite system
`B(H₁) ⊗ B(H₂)` is *separable* if it can be written as `ρ = ∑_j λ_j ρ_j^{(1)} ⊗ ρ_j^{(2)}` (2.12)
with states `ρ_j^{(k)}` of `B(H_k)` and weights `λ_j > 0`.

**Formalization Note** `H₁ = ℂ^a`, `H₂ = ℂ^b` for finite types `a`, `b`; a state is a density
matrix (the published `WildeQIT.IsDensityOperator`), and `⊗` is the Kronecker product on `a × b`.
The sum is finite, indexed by `Fin r`: in finite dimension every separable state is a finite
convex combination of product states (Carathéodory). Being a state is part of the definition, as
in the book ("A state ρ … is called separable"), so the weights sum to one. -/
def IsSeparable {a b : Type} [Fintype a] [Fintype b] (ρ : Matrix (a × b) (a × b) ℂ) : Prop :=
  WildeQIT.IsDensityOperator ρ ∧
    ∃ (r : ℕ) (w : Fin r → ℝ) (ρA : Fin r → Matrix a a ℂ) (ρB : Fin r → Matrix b b ℂ),
      (∀ j, 0 < w j) ∧ (∀ j, WildeQIT.IsDensityOperator (ρA j)) ∧
        (∀ j, WildeQIT.IsDensityOperator (ρB j)) ∧
        ρ = ∑ j, ((w j : ℝ) : ℂ) • (ρA j ⊗ₖ ρB j)

end KeylQIT.EntMeasures
