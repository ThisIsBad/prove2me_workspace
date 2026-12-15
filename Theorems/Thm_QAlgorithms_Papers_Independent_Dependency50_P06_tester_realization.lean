import Definitions.Def_QAlgorithms_Papers_Independent_Dependency50_P06

noncomputable section

open scoped Matrix ComplexConjugate ComplexOrder

namespace QAlgorithms.Papers.Independent.Dependency50.P06

attribute [local instance] Classical.propDecidable Classical.decEq

open QAlgorithms.Papers.Independent.Information100.P22 (Op mixed)

open QAlgorithms.Papers.Independent.Information100.P34 (choi)

section QuantumResults

variable {A0 A1 B0 B1 : Type}

variable [Fintype A0] [Fintype A1] [Fintype B0] [Fintype B1]

variable [hA0 : Nonempty A0] [hA1 : Nonempty A1] [hB0 : Nonempty B0] [hB1 : Nonempty B1]

/-- PDF pp.12–13, Lemma B.1: every positive tester has the specified linked
realization. Ancillas, channel and joint density matrix are conclusions. -/
theorem tester_realization [Nonempty A0] [Nonempty A1] [Nonempty B0] (M : Op ((A0 × A1) × B0)) (hM : M.PosSemidef)
    (rho : Op B0) (hrho : IsDensityMatrix rho)
    (hmarg : testerMarginal M = Matrix.kronecker (1 : Op A0) rho) :
    ∃ r0 r1 : ℕ, 0 < r0 ∧ 0 < r1 ∧
      ∃ N : QMap (Fin r0 × A0) (Fin r1 × A1), IsChannel N ∧
        ∃ sigma : Op (Fin r0 × B0), IsDensityMatrix sigma ∧ M = linkedTester N sigma := by sorry

end QuantumResults

end QAlgorithms.Papers.Independent.Dependency50.P06

end

