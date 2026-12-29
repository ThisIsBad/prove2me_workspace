import Mathlib
import Definitions.Def_HighDimCLT_Hyperrect_Setting

open MeasureTheory ProbabilityTheory

namespace HighDimCLT.Hyperrect

universe u

theorem lemma_A_1 :
    ∀ b : ℝ, 0 < b → ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (p : ℕ), 3 ≤ p →
      ∀ (Y : Ω → E p), HasGaussianLaw Y P →
        (∀ j, ∫ ω, Y ω j ∂P = 0) →
        (∀ j, b ≤ ∫ ω, Y ω j ^ 2 ∂P) →
      ∀ (y : E p) (a : ℝ), 0 < a →
        P.real {ω | ∀ j, Y ω j ≤ y j + a} - P.real {ω | ∀ j, Y ω j ≤ y j}
          ≤ C * a * Real.sqrt (Real.log p) := by sorry

end HighDimCLT.Hyperrect

