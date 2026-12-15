import Mathlib

namespace LoPopescuCC.Dilution

/-- **`Φ ⊗ Δ` of two bipartite vectors** (Lo, Popescu, arXiv:quant-ph/9902045v2, Eq. (8), p. 4 and
Eq. (9), p. 5): the product of a vector of `H_α ⊗ H_β` and a vector of `H_γ ⊗ H_δ`, regrouped so
that Alice holds `H_α ⊗ H_γ` and Bob holds `H_β ⊗ H_δ`. Its amplitude at `((p, r), (q, s))` is
`Φ(p, q) Δ(r, s)`. -/
noncomputable def pairTensor {α β γ δ : Type} (Φ : EuclideanSpace ℂ (α × β))
    (Δ : EuclideanSpace ℂ (γ × δ)) : EuclideanSpace ℂ ((α × γ) × (β × δ)) :=
  WithLp.toLp 2 fun z => Φ (z.1.1, z.2.1) * Δ (z.1.2, z.2.2)

end LoPopescuCC.Dilution
