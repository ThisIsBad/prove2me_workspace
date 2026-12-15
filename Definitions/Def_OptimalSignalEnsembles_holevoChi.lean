import Mathlib
import Definitions.Def_pme_quantum_basics
import Definitions.Def_OptimalSignalEnsembles_avgState

open ProjectiveMeasurementEquilibration

namespace OptimalSignalEnsembles

/-- The **Holevo quantity** of a finite ensemble, eq. (1):
`χ = S(ρ̄) − ∑ₖ pₖ S(ρₖ)`, with `S(ρ) = −Tr ρ log ρ` the von Neumann entropy and
`ρ̄ = ∑ₖ pₖ ρₖ` the average state.

Schumacher–Westmoreland, *Optimal signal ensembles*, arXiv:quant-ph/9912122v1, eq. (1), p.2.

**Formalization Note.** `S` is the published `ProjectiveMeasurementEquilibration.vonNeumannEntropy`,
`−Re Tr(ρ · cfc Real.log ρ)`: natural logarithm, with `0 log 0 = 0` (the paper's results are
homogeneous in the base of the logarithm). The value is a real number. -/
noncomputable def holevoChi {d : Type} [Fintype d] [DecidableEq d] {n : ℕ} (p : Fin n → ℝ)
    (ρ : Fin n → Matrix d d ℂ) : ℝ :=
  vonNeumannEntropy (avgState p ρ) - ∑ k, p k * vonNeumannEntropy (ρ k)

end OptimalSignalEnsembles
