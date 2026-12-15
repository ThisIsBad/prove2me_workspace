import Mathlib
import Definitions.Def_AccessibleMaps_block

namespace AccessibleMaps

variable {a H : Type*} [Fintype a] [DecidableEq a] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The partial trace over the system, `tr_A T = ∑ i, T_{ii}`, an operator on `H`.

Carteret, Terno & Życzkowski, arXiv:quant-ph/0512167v3, §I, p.1 (PDF p.1):
"the reduced density operator ω = tr_A τ_AB".

**Formalization Note.** A finite sum of blocks, so it is a bounded operator for every bounded `T`
and is additive with no trace-class condition. -/
noncomputable def trA (T : Composite a H →L[ℂ] Composite a H) : H →L[ℂ] H :=
  ∑ i, block T i i

end AccessibleMaps
