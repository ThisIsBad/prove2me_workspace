import Mathlib

open Matrix

namespace FermionModewise

/-- **Fermion quadratures** (Botero–Reznik, arXiv:quant-ph/0404176v3, eq. (5), p.3): for a family
of modes `b : μ → Matrix ι ι ℂ`, the `2|μ|` Hermitian combinations
`γ_(i,0) = b_i + b_i†` and `γ_(i,1) = i (b_i - b_i†)`.

**Formalization Note.** The page indexes quadratures by `2i − 1` and `2i`; here they are indexed by
`μ × Fin 2`, with `(i, 0)` for `γ_{2i−1}` and `(i, 1)` for `γ_{2i}`. Then
`b_i = (γ_(i,0) − i γ_(i,1)) / 2`. -/
noncomputable def majorana {ι μ : Type} (b : μ → Matrix ι ι ℂ) : μ × Fin 2 → Matrix ι ι ℂ :=
  fun p => if p.2 = 0 then b p.1 + (b p.1)ᴴ else Complex.I • (b p.1 - (b p.1)ᴴ)

end FermionModewise
