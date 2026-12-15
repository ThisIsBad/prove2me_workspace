import Definitions.Def_QAlgorithms_Papers_Independent_Frontier30_P25

noncomputable section

namespace QAlgorithms.Papers.Independent.Frontier30.P25

open scoped Matrix ComplexConjugate ENNReal

attribute [local instance] Classical.propDecidable

attribute [local instance] Classical.decEq

-- Pinned accepted definitions; assessments record the domains of equivalence.

open QAlgorithms.Papers.Independent.Dependency50.P09 (OneDesign relativeD sandwichedD)

open QAlgorithms.Papers.Independent.Dependency50.P24 (logBits idealCCQ)

open QAlgorithms.Papers.Independent.Information100.P22 (bell)

open QAlgorithms.Papers.Independent.Information100.P58 (testingD)

open QAlgorithms.Papers.Independent.Information100.P67 (squaredFidelity privateState privacyTest)

/-- PDF p.7, Proposition 2; explicit fixed simulation from Appendix A, pp.35–36.
The resource is the computed Choi state, and the simulation works for every input. -/
theorem covariant_teleportation_simulation
    {G I B : Type} [Fintype G] [Group G] [Fintype I] [Nonempty I]
    [Fintype B] [Nonempty B] (N : Superop I B) (hN : IsChannel N)
    (U : G →* Matrix.unitaryGroup I ℂ) (V : G →* Matrix.unitaryGroup B ℂ)
    (hcov : Covariant N U V) (hdesign : OneDesign U) :
    ∃ M : G → Matrix (I × I) (I × I) ℂ,
      M = bellPOVM U ∧ IsPOVM M ∧
      ∀ rho : Matrix I I ℂ, IsDensityMatrix rho →
        teleportOutput M V (idTensorSuperop (R := I) N (pureDensity (bell I))) rho = N rho := by sorry

end QAlgorithms.Papers.Independent.Frontier30.P25

end

