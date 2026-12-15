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

/-- arXiv:1707.05543v2, PDF pp.27-28, (B1)-(B3): covariance implies invariance
of the normalized Choi state, and its normalized angular average equals itself. -/
theorem phase_covariance (N : Superop (Fin 2) (Fin 2))
    (hN : IsChannel N) (hc : IsPhaseCovariant N) :
    IsPhaseInvariant (choiState N) ∧ phaseTwirl (choiState N) = choiState N := by sorry

end QAlgorithms.Papers.Independent.Bridge50.P20

end

