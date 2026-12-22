import Definitions.Def_QAlgorithms_Papers_Independent_Intakethird100_P60

namespace QAlgorithms.Papers.Independent.Intakethird100.P60

open CategoryTheory

universe u v w x

/-- Theorem 4.1 (PDF p. 15): all three conditions, with both vertical and
horizontal identities included in the companion and conjoint data. -/
theorem framing_three_characterizations {V : Type u} [Category.{v} V]
    (D : DoubleData.{u,v,w,x} V) (hD : DoubleCoherence D) :
    (IsFrameFibration D ↔ IsFrameOpfibration D) ∧
    (IsFrameFibration D ↔ HasCompanions D ∧ HasConjoints D) := by sorry

end QAlgorithms.Papers.Independent.Intakethird100.P60

