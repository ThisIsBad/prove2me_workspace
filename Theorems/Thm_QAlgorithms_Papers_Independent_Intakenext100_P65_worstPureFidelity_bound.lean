import Definitions.Def_QAlgorithms_Papers_Independent_Intakenext100_P65

noncomputable section

namespace QAlgorithms.Papers.Independent.Intakenext100.P65

open MeasureTheory Filter

open QAlgorithms.Papers.Independent.Frontier18.P14 (displacementEntry)

open QAlgorithms.Papers.Independent.Dependency50.P40 (outputFirstChoi)

open scoped ComplexConjugate Matrix Topology

attribute [local instance] Classical.propDecidable

attribute [local instance] Classical.decEq

/-- PDF p.24 (A2): retain the printed loose constant and square of F_E. -/
theorem worstPureFidelity_bound (d : ℕ) (hd : 0 < d)
    (T : Superop (Fin d) (Fin d)) (hT : IsChannel T) :
    (∃ v : EuclideanSpace ℂ (Fin d), ‖v‖ = 1 ∧
      effectProb (pureDensity v) (T (pureDensity v)) = worstPureFidelity d T) ∧
    1 - (d : ℝ) * Real.sqrt (1 - (QuditFidelity.entanglementFidelity d hd T) ^ 2) ≤
      worstPureFidelity d T := by sorry

end QAlgorithms.Papers.Independent.Intakenext100.P65

end

