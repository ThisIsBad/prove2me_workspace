import Definitions.Def_QAlgorithms_Papers_Independent_Intakethird100_P60

namespace QAlgorithms.Papers.Independent.Intakethird100.P60

open CategoryTheory

universe u v w x

/-- Theorem A.2 (PDF p. 72): both kinds of lift are required. -/
theorem framed_iff_companions_and_conjoints {V : Type u} [Category.{v} V]
    (D : DoubleData.{u,v,w,x} V) (hD : DoubleCoherence D) :
    IsFramed D ↔ HasCompanions D ∧ HasConjoints D := by sorry

end QAlgorithms.Papers.Independent.Intakethird100.P60

