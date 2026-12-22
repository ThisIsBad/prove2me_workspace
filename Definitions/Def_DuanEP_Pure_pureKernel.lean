import Mathlib

namespace DuanEP.Pure

/-- The rank-one operator `|ψ⟩⟨ψ|` of a pure state given by its coefficient function `ψ : I → ℂ`
in an orthonormal basis indexed by `I`: the matrix `(p, q) ↦ ψ p · conj (ψ q)`
(Duan, Giedke, Cirac, Zoller, *Entanglement purification of Gaussian continuous variable quantum states*, arXiv:quant-ph/9912017v2, p. 1: the density operator of a pure state).

**Formalization Note** This is the body of the platform's
`QAlgorithms.Papers.Independent.Dependency50.P33.rankOne` on raw coefficient functions, so that no
`ℓ²`-membership proof is needed inside the definitions; the states of this mission are shown to be
square-summable in the milestones. -/
def pureKernel {I : Type} (ψ : I → ℂ) : Matrix I I ℂ := fun p q => ψ p * star (ψ q)

end DuanEP.Pure
