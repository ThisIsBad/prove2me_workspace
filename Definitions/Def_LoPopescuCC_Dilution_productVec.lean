import Mathlib

namespace LoPopescuCC.Dilution

/-- **Product Schmidt vector `α_x = α_{x_1} ⊗ ⋯ ⊗ α_{x_N}`** (Lo, Popescu,
arXiv:quant-ph/9902045v2, Proof of the Theorem, p. 5): for a family `α` of vectors of `H` and a
string `x` of `N` labels, the vector of `H^{⊗N}` with amplitude `α_x(u) = ∏_j α_{x_j}(u_j)`. These
are the Schmidt vectors of `ψ^N` on one side. -/
noncomputable def productVec {ι a : Type} (α : ι → EuclideanSpace ℂ a) {N : ℕ} (x : Fin N → ι) :
    EuclideanSpace ℂ (Fin N → a) :=
  WithLp.toLp 2 fun u => ∏ j, α (x j) (u j)

end LoPopescuCC.Dilution
