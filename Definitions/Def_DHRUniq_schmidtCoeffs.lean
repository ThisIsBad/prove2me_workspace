import Mathlib
import Definitions.Def_WildeQIT_partialTrace
import Definitions.Def_ObliviousRSP_pureState

open ObliviousRSP (pureState)
open WildeQIT (partialTraceRight)

namespace DHRUniq

/-- **The non-zero Schmidt coefficients of `|ψ⟩`** (Donald, Horodecki, Rudolph, *The uniqueness theorem for entanglement measures*, arXiv:quant-ph/0105017v2, §2, p. 4, and (P2′), p. 9), in
decreasing order, with multiplicity: the non-zero eigenvalues of `tr_B P_ψ`.

**Formalization Note** These are the `p_i` of `|ψ⟩ = ∑_i √p_i |a_i ⊗ b_i⟩` (squared amplitudes).
The eigenvalues are the roots of the characteristic polynomial with multiplicity; `tr_B P_ψ` is
Hermitian, so they are real and taking the real part loses nothing. The list has no zeros, so
two wavefunctions on different spaces can have equal lists. -/
noncomputable def schmidtCoeffs {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    (ψ : a × b → ℂ) : List ℝ :=
  open Classical in
  (((partialTraceRight (pureState ψ)).charpoly.roots.map Complex.re).filter (· ≠ 0)).sort (· ≥ ·)

end DHRUniq
