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

/-- arXiv:1707.05543v2, PDF p.28, Lemma 1 (B4)-(B5): twirling either kind
of actual optimizer preserves separability and the attained divergence. In the
constrained case it also preserves the reference marginal. Each choice has its own optimizer. -/
theorem lemma1 (rho : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hrho : IsDensityMatrix rho) (hinv : IsPhaseInvariant rho) :
    ∀ (fixed : Bool) (sigma : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
      IsComparisonOptimizer rho sigma fixed →
      IsSeparableDensity (phaseTwirl sigma) ∧
      maxRelative rho sigma = maxRelative rho (phaseTwirl sigma) ∧
      (fixed = true → traceRight (phaseTwirl sigma) = mixedIdentity (Fin 2)) := by sorry

end QAlgorithms.Papers.Independent.Bridge50.P20

end

