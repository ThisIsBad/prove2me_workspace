import Mathlib
import Definitions.Def_DuanEP_Pure_pairCoeff

namespace DuanEP.Pure

/-- The joint state `|Ψ⟩_{(AᵢBᵢ)}` of `m` two-mode squeezed pairs, "simply the product of all the
`|Ψ⟩_{AᵢBᵢ}`" (Duan, Giedke, Cirac, Zoller, *Entanglement purification of Gaussian continuous variable quantum states*, arXiv:quant-ph/9912017v2, before Eq. (2), p. 1), as a coefficient function on the Fock labels
`(a, b)` of the `A` side `A₁,…,A_m` and the `B` side `B₁,…,B_m`: `a i` is the occupation of `Aᵢ`
and `b i` that of `Bᵢ`.

**Formalization Note** The pair `(a, b) : (Fin m → ℕ) × (Fin m → ℕ)` encodes the bipartite cut
`A = A₁…A_m` versus `B = B₁…B_m` (the first component is Alice's, the second Bob's); the coefficient
is `∏ᵢ pairCoeff r (a i, b i)`. -/
noncomputable def jointCoeff (m : ℕ) (r : ℝ) : (Fin m → ℕ) × (Fin m → ℕ) → ℂ :=
  fun p => ∏ i, pairCoeff r (p.1 i, p.2 i)

end DuanEP.Pure
