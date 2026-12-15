import Mathlib
import Definitions.Def_KingDiagonal_alpha

namespace KingDiagonal

/-- King, arXiv:quant-ph/0412046v1, eq. (11), p.4: the `kn × kn` matrix `τ` with blocks
`(τ)_{ij} = (α_i α_j)^{-1/2} (ρ)_{ij}`, where `α_i = Tr (ρ)_{ii}` is (10).

**Formalization Note.** Entry `((i, a), (j, b))` is `(√(α_i α_j))⁻¹ · ρ_{(i,a),(j,b)}`. The page
divides by `(α_i α_j)^{1/2}` without excluding `α_i = 0`; Lean's convention `0⁻¹ = 0` makes the
blocks with `α_i α_j = 0` zero. For a state, `α_i = 0` forces the `i`-th block row and column of
`ρ` to vanish, so this choice changes no entry where the page's formula is defined. -/
noncomputable def tau {n k : Type*} [Fintype k] (ρ : Matrix (n × k) (n × k) ℂ) :
    Matrix (n × k) (n × k) ℂ :=
  Matrix.of fun p q => (((Real.sqrt (alpha ρ p.1 * alpha ρ q.1))⁻¹ : ℝ) : ℂ) * ρ p q

end KingDiagonal
