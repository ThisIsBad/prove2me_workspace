import Mathlib
import Definitions.Def_TomamichelThesis_AEP_Basic
import Definitions.Def_TomamichelThesis_AEP_Entropies

set_option autoImplicit false

open Matrix ComplexOrder Filter Topology

namespace TomamichelThesis.AEP

/-- **Equation (B.3)** (Tomamichel, arXiv:1203.2142v2, p. 161, PDF 167). The relative Rényi
entropies are additive: for an i.i.d. operator `A^{⊗n}` relative to another i.i.d. operator
`B^{⊗n}`, `S_α(A^{⊗n}‖B^{⊗n}) = n S_α(A‖B)`.

Stated for `A, B ∈ P(H)`, every `n` and every `α ≥ 0`, with `tr A = 1` at `α = 1` (where
`S_1 ≡ S` is set only for `tr A = 1`, p. 94). -/
theorem equation_B_3 {ι : Type} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef)
    (α : ℝ) (hα : 0 ≤ α) (h1 : α = 1 → A.trace = 1) (n : ℕ) :
    renyi α (tensorPow A n) (tensorPow B n) = ((n : ℝ) : EReal) * renyi α A B := by sorry

end TomamichelThesis.AEP

