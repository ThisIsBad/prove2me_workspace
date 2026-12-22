import Definitions.Def_QAlgorithms_Papers_Independent_Dependency50_P19

noncomputable section

namespace QAlgorithms.Papers.Independent.Dependency50.P19

open MeasureTheory

open QAlgorithms.Papers.Independent.Information100.P32 (purity)

open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise

attribute [local instance] Classical.propDecidable Classical.decEq

/-- Section XII, PDF pp.20–21: the same random encoder works for either recipient
with arbitrarily high probability. Encoder and good event precede recipient choice. -/
theorem recipientChoice {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [Nonempty X] [Nonempty Y]
    (psi : EuclideanSpace ℂ (X × Y)) (hpsi : IsState psi) :
    ∀ eps > (0 : ℝ), ∀ delta > (0 : ℝ), ∀ eta > (0 : ℝ), eta < 1 →
    ∃ N : ℕ, ∀ n ≥ N, ∃ l q : ℕ, 0 < l ∧ 0 < q ∧
      Real.logb 2 q ≤ n*(vnEntropy (traceRight (pureDensity psi))+delta) ∧
      n*(vnEntropy (traceRight (pureDensity psi))-delta) ≤ Real.logb 2 l ∧
      ∃ S : Superop (Fin n → X × X) (Fin (l*q)), IsChannel S ∧
      ∃ Good : Set (Matrix.unitaryGroup (Fin (l*q)) ℂ), MeasurableSet Good ∧
        ENNReal.ofReal (1-eta) ≤ Schur.unitaryHaar (l*q) Good ∧
        ∀ U ∈ Good, RecipientGood psi n l q (randomizedEncoder l q S U) eps := by sorry

end QAlgorithms.Papers.Independent.Dependency50.P19

end

