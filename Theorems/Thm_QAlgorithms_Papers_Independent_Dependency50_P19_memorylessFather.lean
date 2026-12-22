import Definitions.Def_QAlgorithms_Papers_Independent_Dependency50_P19

noncomputable section

namespace QAlgorithms.Papers.Independent.Dependency50.P19

open MeasureTheory

open QAlgorithms.Papers.Independent.Information100.P32 (purity)

open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise

attribute [local instance] Classical.propDecidable Classical.decEq

/-- Section VIII, PDF pp.13–14, resource inequality (4) on p.4.
Rates are for the fixed chosen input; no optimization over inputs is added. -/
theorem memorylessFather {R A B E : Type*}
    [Fintype R] [Fintype A] [Fintype B] [Fintype E]
    [DecidableEq R] [DecidableEq A] [DecidableEq B] [DecidableEq E]
    [Nonempty R] [Nonempty A] [Nonempty B] [Nonempty E]
    (N : Matrix (B × E) A ℂ) (hN : IsIso N)
    (psi : EuclideanSpace ℂ (R × A)) (hpsi : IsState psi) :
    ∀ eps > (0 : ℝ), ∀ delta > (0 : ℝ), ∃ N0 : ℕ, ∀ n ≥ N0,
      FatherCode (fun M => traceRight (conjSuperop N M)) n
        (mutualInformation (marginalRA (pureDensity (channelSource N psi)))/2)
        (mutualInformation (marginalRB (pureDensity (channelSource N psi)))/2) eps delta := by sorry

end QAlgorithms.Papers.Independent.Dependency50.P19

end

