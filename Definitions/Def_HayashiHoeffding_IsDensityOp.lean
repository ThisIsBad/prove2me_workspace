import Mathlib
import Definitions.Def_QAlgorithms_Papers_Independent_Next46_P02

open QAlgorithms.Papers.Independent.Next46.P02

namespace HayashiHoeffding

universe u

/-- A density operator on a complex Hilbert space `H`: a positive bounded operator that is
trace class and has trace `1`.

Hayashi, arXiv:quant-ph/0611013v2, "Formulation and main results", p.2 ("arbitrarily given
density operators ρ and σ on H").

**Formalization Note.** Trace class and the trace are the published
`IsModulusTraceClass` (summability of `⟨eᵢ, |ρ| eᵢ⟩` over a chosen Hilbert basis) and
`basisOperatorTrace` (`∑' i, ⟨eᵢ, ρ eᵢ⟩`) of `Def_QAlgorithms_Papers_Independent_Next46_P02`,
with scalar field `ℂ`. `0 ≤ ρ` is Mathlib's Loewner order (`ρ` is a positive operator, hence
self-adjoint). No finite dimension or separability is assumed. -/
def IsDensityOp {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ρ : H →L[ℂ] H) : Prop :=
  0 ≤ ρ ∧ IsModulusTraceClass ρ ∧ basisOperatorTrace ρ = 1

end HayashiHoeffding
