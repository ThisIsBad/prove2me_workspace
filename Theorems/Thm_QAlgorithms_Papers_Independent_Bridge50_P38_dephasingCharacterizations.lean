import Definitions.Def_QAlgorithms_Papers_Independent_Bridge50_P38

noncomputable section

open scoped Matrix ComplexConjugate ComplexOrder

open QAlgorithms

namespace QAlgorithms.Papers.Independent.Bridge50.P38

open QAlgorithms.Papers.Independent.Information100.P80 (log2)

open QAlgorithms.Papers.Independent.Information100.P63 (normalQuantile)

open QAlgorithms.Papers.Independent.Dependency50.P36
  (relativeEntropyFinite pairInformationVariance)

open QAlgorithms.Papers.Independent.Dependency50.P35
  (columnProjector pinch marginalAB marginalAC)

open QAlgorithms.Papers.Independent.Information100.P22
  (densityPurification singleUseInformation coherentInformation)

open QAlgorithms.Papers.Independent.Gap48.P23 (CompletelyPositive)

attribute [local instance] Classical.propDecidable Classical.decEq

variable {A B C : Type} [Fintype A] [DecidableEq A]

variable [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]

/-- PDF p.10, Lemma 3.3, BOTH clauses: conjugated second factor of the
maximally entangled dephasing, and the finite clock-conjugation average. -/
theorem dephasingCharacterizations (d : ℕ) [NeZero d]
    (U : Matrix.unitaryGroup (Fin d) ℂ) :
    firstAction (T := Fin d) (pinch (U : Matrix (Fin d) (Fin d) ℂ)) (pureDensity (finiteMaxEntangled (Fin d))) =
      ((d : ℂ)⁻¹) • ∑ i, Matrix.kronecker (columnProjector (U : Matrix (Fin d) (Fin d) ℂ) i)
        (fun a b => conj (columnProjector (U : Matrix (Fin d) (Fin d) ℂ) i a b)) ∧
    ∀ rho : Matrix (Fin d) (Fin d) ℂ, IsDensityMatrix rho →
      pinch (U : Matrix (Fin d) (Fin d) ℂ) rho = ((d : ℂ)⁻¹) •
        ∑ j : Fin d, conjSuperop (basisClock U ^ j.val) rho := by sorry

end QAlgorithms.Papers.Independent.Bridge50.P38

end

