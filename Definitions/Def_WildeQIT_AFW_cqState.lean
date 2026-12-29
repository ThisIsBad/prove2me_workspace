import Mathlib
import Definitions.Def_WildeQIT_FinDist

open scoped Kronecker

namespace WildeQIT.AFW

/-- Wilde, *From Classical to Quantum Shannon Theory*, arXiv:1106.1445v8, Theorem 11.10.3,
(11.254), p. 359: the classical–quantum state
"ρ_XB = Σ_x p(x)|x⟩⟨x|_X ⊗ ρ^x_B, where p … [is a probability distribution] defined over a finite
alphabet 𝒳, {|x⟩} is an orthonormal basis, and ρ^x_B ∈ D(H_B) for all x ∈ 𝒳".

**Formalization Note.** The alphabet `𝒳` is a finite type `X` that also indexes `H_X`, so
`dim(H_X) = |𝒳|`. The orthonormal basis `{|x⟩}` is given by the columns of a matrix
`U : Matrix X X ℂ`: `|x⟩ = U.col x` (the statements require `U` unitary, i.e. the columns are an
orthonormal basis; the standard basis is `U = 1`). `|x⟩⟨x|` is `vecMulVec (U.col x) (star (U.col x))`,
and `⊗` is the Kronecker product on `X × B`. The distribution `p` is a published
`WildeQIT.FinDist X`; `ρ^x_B` is `ρx x`. -/
noncomputable def cqState {X B : Type} [Fintype X] (U : Matrix X X ℂ) (p : WildeQIT.FinDist X)
    (ρx : X → Matrix B B ℂ) : Matrix (X × B) (X × B) ℂ :=
  ∑ x, ((p.prob x : ℝ) : ℂ) • (Matrix.vecMulVec (U.col x) (star (U.col x)) ⊗ₖ ρx x)

end WildeQIT.AFW
