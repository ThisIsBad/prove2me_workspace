import Mathlib
import Definitions.Def_KingDiagonal_alpha

namespace KingDiagonal

/-- King, arXiv:quant-ph/0412046v1, p.4 (after (11)): the `n × n` matrix `A` with entries
`A_{ij} = (α_i α_j)^{1/2}`, where `α_i = Tr (ρ)_{ii}` is (10).

**Formalization Note.** `Real.sqrt` is used for the power `1/2`; for a state all `α_i ≥ 0`, so
this is the page's value. -/
noncomputable def weightMatrix {n k : Type*} [Fintype k] (ρ : Matrix (n × k) (n × k) ℂ) :
    Matrix n n ℂ :=
  Matrix.of fun i j => ((Real.sqrt (alpha ρ i * alpha ρ j) : ℝ) : ℂ)

end KingDiagonal
