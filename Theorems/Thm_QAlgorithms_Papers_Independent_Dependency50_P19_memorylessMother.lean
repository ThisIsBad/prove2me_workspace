import Definitions.Def_QAlgorithms_Papers_Independent_Dependency50_P19

noncomputable section

namespace QAlgorithms.Papers.Independent.Dependency50.P19

open MeasureTheory

open QAlgorithms.Papers.Independent.Information100.P32 (purity)

open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise

attribute [local instance] Classical.propDecidable Classical.decEq

/-- Eq.(2), PDF p.3, established on pp.12–13: simultaneous state transfer and
entanglement distillation from a fixed normalized i.i.d. source. -/
theorem memorylessMother {R A B : Type*} [Fintype R] [Fintype A] [Fintype B]
    [DecidableEq R] [DecidableEq A] [DecidableEq B]
    [Nonempty R] [Nonempty A] [Nonempty B]
    (phi : EuclideanSpace ℂ (R × (A × B))) (hphi : IsState phi) :
    ∀ eps > (0 : ℝ), ∀ delta > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N,
      MotherCode (pureDensity phi) n
        (mutualInformation (marginalRA (pureDensity phi))/2)
        (mutualInformation (traceLeft (pureDensity phi))/2) eps delta := by sorry

end QAlgorithms.Papers.Independent.Dependency50.P19

end

