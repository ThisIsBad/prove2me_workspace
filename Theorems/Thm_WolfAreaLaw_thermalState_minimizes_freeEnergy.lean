import Mathlib
import Definitions.Def_QAlgorithms_Defs_Information
import Definitions.Def_WolfAreaLaw_thermalState
import Definitions.Def_WolfAreaLaw_freeEnergy

namespace WolfAreaLaw

/-- **Gibbs variational principle.** For a Hermitian `H` on a nonzero finite-dimensional space and
`β > 0`, the thermal state `ρ_β = e^{−βH}/tr e^{−βH}` minimizes the free energy
`F(ρ) = tr[Hρ] − (1/β) S(ρ)` over all density matrices: `F(ρ_β) ≤ F(σ)` for every state `σ`.
Wolf–Verstraete–Hastings–Cirac, arXiv:0704.3906v2, p.2: "The thermal state ρAB corresponding to
the inverse temperature β minimizes the free energy F(ρ) = tr[Hρ] − (1/β) S(ρ)."

**Formalization Note** Stated for an arbitrary finite index type `ι` (the page uses it for the
composite system `A × B` with `H = HA + H∂ + HB`). `S` is the natural-log
`WolfAreaLaw.entropy`; states are `QAlgorithms.IsDensityMatrix` (PSD, trace one). `[Nonempty ι]`
excludes the zero-dimensional space, on which no state exists. -/
theorem thermalState_minimizes_freeEnergy {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (β : ℝ) (hβ : 0 < β)
    (σ : Matrix ι ι ℂ) (hσ : QAlgorithms.IsDensityMatrix σ) :
    freeEnergy β H (thermalState β H) ≤ freeEnergy β H σ := by sorry

end WolfAreaLaw

