import Definitions.Def_QAlgorithms_Papers_Independent_Dependency50_P19

noncomputable section

namespace QAlgorithms.Papers.Independent.Dependency50.P19

open MeasureTheory

open QAlgorithms.Papers.Independent.Information100.P32 (purity)

open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise

attribute [local instance] Classical.propDecidable Classical.decEq

/-- Section X, PDF p.18, Eq.(52): local-only distillation improves the sum
constraint, leaving both individual constraints unchanged. -/
theorem compressionDistillationInner {R A B : Type*} [Fintype R] [Fintype A] [Fintype B]
    [DecidableEq R] [DecidableEq A] [DecidableEq B]
    [Nonempty R] [Nonempty A] [Nonempty B]
    (phi : EuclideanSpace ℂ (R × (A × B))) (hphi : IsState phi) :
    rateRegion (pureDensity phi) (localDistillable (traceLeft (pureDensity phi))) ⊆
      compressionRegion (pureDensity phi) := by sorry

end QAlgorithms.Papers.Independent.Dependency50.P19

end

