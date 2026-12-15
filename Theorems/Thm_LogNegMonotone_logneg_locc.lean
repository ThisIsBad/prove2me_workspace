import Mathlib
import Definitions.Def_LogNegMonotone_Operations

open scoped Matrix ComplexOrder

noncomputable section

namespace LogNegMonotone

open QAlgorithms QAlgorithms.Papers.Independent.Independent1.P07

/-- arXiv:quant-ph/0505071v2, Summary (p. 3): the logarithmic negativity is an entanglement
monotone under general LOCC. For every finite adaptive LOCC protocol `P` (the published
`P07.Protocol`: local Kraus instruments of Alice and Bob, local dimensions may change, later
operations depend on all earlier outcomes), every classical coarse-graining `record` of its
transcripts and every density matrix `ρ`, the selective average satisfies
`Σ_{i : p_i > 0} p_i LN(ρ_i) ≤ LN(ρ)` with `LN = log₂ ‖·^Γ‖₁`. -/
theorem logneg_locc {a b c d : ℕ} (P : Protocol a b c d) (o : ℕ) (record : ℕ → Fin o)
    (rho : Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ) (hrho : IsDensityMatrix rho) :
    selectiveAverage logNeg (recordedBranches (protocolBranches P rho) o record) ≤
      logNeg rho := by sorry

end LogNegMonotone

