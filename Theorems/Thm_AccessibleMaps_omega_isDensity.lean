import Mathlib
import Definitions.Def_HayashiHoeffding_IsDensityOp
import Definitions.Def_AccessibleMaps_trA

open HayashiHoeffding

namespace AccessibleMaps

variable {a H : Type*} [Fintype a] [DecidableEq a] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

/-- The marginal `ω = tr_A τ_AB` of a density operator on the composite space is a density operator
on `H`.

Carteret, Terno & Życzkowski, arXiv:quant-ph/0512167v3, §I, p.1 (PDF p.1).

**Formalization Note.** `H` is any complex Hilbert space. -/
theorem omega_isDensity (τ : Composite a H →L[ℂ] Composite a H) (hτ : IsDensityOp τ) :
    IsDensityOp (trA τ) := by sorry

end AccessibleMaps

