import Mathlib
import Definitions.Def_AccessibleMaps_Composite

namespace AccessibleMaps

variable {a H : Type*} [Fintype a] [DecidableEq a] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The injection `ψ ↦ |j⟩ ⊗ ψ` of `H` as the `j`-th block of the composite space.

Carteret, Terno & Życzkowski, arXiv:quant-ph/0512167v3, §I, p.1 (PDF p.1).

**Formalization Note.** The vector with `ψ` in block `j` and `0` in every other block. -/
noncomputable def inject (j : a) : H →L[ℂ] Composite a H :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : a => H)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.single ℂ (fun _ : a => H) j

end AccessibleMaps
