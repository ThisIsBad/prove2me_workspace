import Definitions.Def_QAlgorithms_Papers_Independent_Intakethird100_P21

noncomputable section

namespace QAlgorithms.Papers.Independent.Intakethird100.P21

open scoped Matrix ComplexConjugate

open Filter

open QAlgorithms

open QAlgorithms.Papers.Independent.Information100.P03
  (PureEnsemble convexRoof pureConcurrence concurrence SchmidtData schmidtVector)

attribute [local instance] Classical.propDecidable Classical.decEq

/-- PDF p.4, (2.2): Schmidt formula, smoothness, local-unitary invariance,
pure-roof agreement, range, and its product/maximally-entangled endpoints.
The min(dA,dB)=1 case is retained. -/
theorem pure_state_properties (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    ContDiffOn ℝ ⊤ (pureTangle (I := Fin a) (J := Fin b)) {psi | IsState psi} ∧
    (∀ s : SchmidtData a b,
      IsState (schmidtVector s) ∧
      pureTangle (schmidtVector s) = schmidtCost s.probability ∧
      schmidtCost s.probability =
        4 * ∑ i, ∑ j, (if i < j then s.probability i * s.probability j else 0)) ∧
    (∀ psi : EuclideanSpace ℂ (Fin a × Fin b), IsState psi →
      tangle (pureDensity psi) = pureTangle psi ∧
      concurrence (pureDensity psi) = pureConcurrence psi ∧
      pureConcurrence psi ^ 2 = pureTangle psi ∧
      0 ≤ pureTangle psi ∧ pureTangle psi ≤ 2 * ((min a b : ℝ) - 1) / min a b ∧
      (pureTangle psi = 0 ↔ IsPureProductState psi) ∧
      (pureTangle psi = 2 * ((min a b : ℝ) - 1) / min a b ↔ IsMaximallyEntangled psi) ∧
      ∀ U : Matrix.unitaryGroup (Fin a) ℂ, ∀ V : Matrix.unitaryGroup (Fin b) ℂ,
        pureTangle (act (Matrix.kronecker (U : Matrix (Fin a) (Fin a) ℂ)
          (V : Matrix (Fin b) (Fin b) ℂ)) psi) = pureTangle psi) := by sorry

end QAlgorithms.Papers.Independent.Intakethird100.P21

end

