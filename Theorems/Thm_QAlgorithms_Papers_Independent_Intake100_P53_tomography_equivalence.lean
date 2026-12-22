import Definitions.Def_QAlgorithms_Papers_Independent_Intake100_P53

noncomputable section

namespace QAlgorithms.Papers.Independent.Intake100.P53

open MeasureTheory

open QAlgorithms.Papers.Independent.Dependency50.P39

open scoped ComplexConjugate Matrix

attribute [local instance] Classical.propDecidable

/-- PDF pp.2--3, III--IV: complete tomography determines the entire labelled
Eve ensemble through one common support isometry, including all mixtures and
information about the signals. No equal-dimension ambient-unitary assertion
or mere marginal eigenvalue equivalence replaces ensemble equivalence. -/
theorem tomography_equivalence (P : CoherentHeterodyneParameters) (V W : GaussianAttack P) :
    (∀ alpha beta, ‖eveVector V alpha beta‖ = 1 ∧ ‖eveVector W alpha beta‖ = 1) ∧
    (∀ alpha beta, ‖eveBranch V alpha beta‖ = ‖eveBranch W alpha beta‖) ∧
    ∃ U : eveSupport V ≃ₗᵢ[ℂ] eveSupport W,
      ∀ alpha beta,
        U (supportedVector V alpha beta) = supportedVector W alpha beta ∧
        U ((‖eveBranch V alpha beta‖ : ℂ) • supportedVector V alpha beta) =
          (‖eveBranch W alpha beta‖ : ℂ) • supportedVector W alpha beta := by sorry

end QAlgorithms.Papers.Independent.Intake100.P53

end

