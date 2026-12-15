import Definitions.Def_QAlgorithms_Papers_Independent_Bridge50_P20

noncomputable section

namespace QAlgorithms.Papers.Independent.Bridge50.P20

open QAlgorithms QAlgorithms.Entanglement

-- Reuse pinned accepted definitions; source-specific conventions are audited below.

open QAlgorithms.Papers.Independent.Dependency50.P35 (maxRelative)

open QAlgorithms.Papers.Independent.Information100.P04 (bellProjector)

open QAlgorithms.Papers.Independent.Information100.P53 (amplitudeDamping)

open QAlgorithms.Papers.Independent.Information100.P75 (mixedIdentity)

open QAlgorithms.Papers.Independent.Next46.P29 (zRotation)

open QAlgorithms.Papers.Independent.Support50.P11 (choiState)

open scoped Matrix ComplexConjugate ComplexOrder

attribute [local instance] Classical.propDecidable Classical.decEq

/-- arXiv:1707.05543v2, PDF p.28, unnumbered corollary (B6): both minima
reduce to the displayed two-qubit family; that family exactly describes the
separable fixed points of the twirl, and its marginal equations are explicit. -/
theorem phase_restriction (rho : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hrho : IsDensityMatrix rho) (hinv : IsPhaseInvariant rho) :
    (∀ fixed : Bool, comparisonMinimum rho fixed =
      sInf {v : EReal | ∃ p : PhaseParameters, p.Valid ∧
        (fixed = true → p.FixedMarginal) ∧ v = maxRelative rho (invariantSeparableMatrix p)}) ∧
    (∀ sigma : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      (IsSeparableDensity sigma ∧ phaseTwirl sigma = sigma) ↔
        ∃ p : PhaseParameters, p.Valid ∧ sigma = invariantSeparableMatrix p) ∧
    (∀ p : PhaseParameters, p.Valid →
      (traceRight (invariantSeparableMatrix p) = mixedIdentity (Fin 2) ↔ p.FixedMarginal)) := by sorry

end QAlgorithms.Papers.Independent.Bridge50.P20

end

