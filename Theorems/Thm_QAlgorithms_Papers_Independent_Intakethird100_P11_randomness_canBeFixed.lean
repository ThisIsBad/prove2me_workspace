import Definitions.Def_QAlgorithms_Papers_Independent_Intakethird100_P11

noncomputable section

namespace QAlgorithms.Papers.Independent.Intakethird100.P11

open MeasureTheory Filter

open scoped BigOperators ComplexConjugate Matrix

open QAlgorithms.Papers.Independent.Dependency50.P19 (both)

open QAlgorithms.Papers.Independent.Information100.P27 (shannon)

attribute [local instance] Classical.propDecidable Classical.decEq

/-- PDF p.3, Section II: fixing every party's random data yields a valid deterministic
code with the same dimension budgets and fidelity at least its randomized average.
Measurability plus the normalized-source/channel bounds ensures genuine integrability. -/
theorem randomness_canBeFixed {I A B Omega : Type*}
    [Fintype I] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [MeasurableSpace Omega] (mu : Measure Omega) [IsProbabilityMeasure mu]
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (htotal : ∑ i, p i = 1)
    (v : I → EuclideanSpace ℂ (A × B)) (hv : ∀ i, IsState (v i))
    (n da db : ℕ) (codes : Omega → DistributedBlockCode A B n da db)
    (hmeas : Measurable (fun seed => finiteFidelity p v (codes seed))) :
    Integrable (fun seed => finiteFidelity p v (codes seed)) mu ∧
      ∃ seed, (∫ s, finiteFidelity p v (codes s) ∂mu) ≤ finiteFidelity p v (codes seed) := by sorry

end QAlgorithms.Papers.Independent.Intakethird100.P11

end

