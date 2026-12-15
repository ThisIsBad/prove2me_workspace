import Mathlib
import Definitions.Def_GloriaOtto_Variance_Setup

open MeasureTheory ProbabilityTheory

namespace GloriaOtto.Variance

theorem definition_2_7_green_exists_unique (d : ℕ) (hd : 2 ≤ d) (α β : ℝ) (hα : 0 < α) (hαβ : α ≤ β) :
    ∀ a : Edge d → ℝ, InA α β a → ∀ T : ℝ, 0 < T → ∀ y : Site d,
      ∃! g : Site d → ℝ, IsGreen a T y g := by sorry

end GloriaOtto.Variance

