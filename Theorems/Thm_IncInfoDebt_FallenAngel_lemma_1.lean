import Mathlib
import Definitions.Def_IncInfoDebt_FallenAngel_Model

namespace IncInfoDebt.FallenAngel
open MeasureTheory

/-- Lemma 1, Online Appendix pp. 11–12: integrating (D.2) gives (D.3). -/
theorem lemma_1 (σ m L a : ℝ) (hP : Standing σ L) (ha : 0 < a) :
    (∫ y in Set.Ioi (0 : ℝ), killedDensity σ m L a y) = survival σ m L a ∧
    0 < survival σ m L a := by sorry

end IncInfoDebt.FallenAngel

