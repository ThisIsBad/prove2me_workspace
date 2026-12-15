import Mathlib
import Definitions.Def_QAlgorithms_Defs_SDP

namespace WolfAreaLaw

/-- **Thermal state** at inverse temperature `β` of a Hamiltonian `H`:
`ρ_β = e^{−βH} / tr e^{−βH}`.
Wolf–Verstraete–Hastings–Cirac, arXiv:0704.3906v2, p.2: "The thermal state ρAB corresponding to
the inverse temperature β".

**Formalization Note** This is the published `QAlgorithms.gibbsState` (`exp(X)/tr exp(X)` with the
plain matrix exponential `NormedSpace.exp`) applied to `X = −βH`; the sign and the factor `β` are
written here. The paper names the thermal state without a formula and characterizes it as the
minimizer of the free energy; `e^{−βH}/tr e^{−βH}` is the standard definition. On an empty index
type the trace is `0` and the value is the zero matrix. -/
noncomputable def thermalState {ι : Type*} [Fintype ι] [DecidableEq ι] (β : ℝ)
    (H : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  QAlgorithms.gibbsState (-(β : ℂ) • H)

end WolfAreaLaw
