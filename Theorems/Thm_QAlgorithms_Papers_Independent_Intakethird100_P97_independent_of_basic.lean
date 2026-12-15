import Definitions.Def_QAlgorithms_Papers_Independent_Intakethird100_P97

noncomputable section

namespace QAlgorithms.Papers.Independent.Intakethird100.P97

attribute [local instance] Classical.propDecidable Classical.decEq

local notation "A" => ({0} : Finset (Fin 4))

local notation "B" => ({1} : Finset (Fin 4))

local notation "C" => ({2} : Finset (Fin 4))

local notation "D" => ({3} : Finset (Fin 4))

/-- PDF p.6, §4: explicit linear countermodels to derivability from the basic
inequalities. Every positive multiple of either printed ray obeys all basic
inequalities and all three constraints but violates the new inequality. -/
theorem independent_of_basic :
    ∀ h ∈ ({rayOne, rayTwo} : Set (Finset (Fin 4) → ℝ)), ∀ t : ℝ, 0 < t →
      BasicInequalities (fun s => t * h s) ∧ Constraints (fun s => t * h s) ∧
      mutualValue (fun s => t * h s) C D < mutualValue (fun s => t * h s) C (A ∪ B) := by sorry

end QAlgorithms.Papers.Independent.Intakethird100.P97

end

