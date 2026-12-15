import Mathlib
import Definitions.Def_PrivInfoHier_Main_Model
import Definitions.Def_PrivInfoHier_Main_Filter
import Definitions.Def_PrivInfoHier_Main_B1

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PrivInfoHier.Main

/-- App. B.1, display after (B.5): on the B.1 process, for distinct databases `x ≠ x′`, every
request strategy and every `t ≥ 1`, `δ⁺_t = 1 − (1 − θ)^{t−1}`. -/
theorem delta_plus_t (𝒳 ℛ : Type) [MeasurableSpace ℛ] (θ : Set.Ioo (0 : ℝ) 1) (ε : ℝ)
    (hε : 0 < ε) (A : RequestStrategy ℛ (B1Out 𝒳)) (x x' : 𝒳) (hxx' : x ≠ x') (t : ℕ)
    (ht : 1 ≤ t) :
    deltaPlus (b1Process 𝒳 ℛ θ) A x x' ε t = ENNReal.ofReal (1 - (1 - θ.1) ^ (t - 1)) := by sorry

end PrivInfoHier.Main

