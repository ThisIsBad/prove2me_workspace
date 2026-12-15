import Mathlib
import Definitions.Def_PrivInfoHier_Main_Model
import Definitions.Def_PrivInfoHier_Main_Filter
import Definitions.Def_PrivInfoHier_Main_B1

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PrivInfoHier.Main

/-- App. B.1, (B.2): on the B.1 process the filter `T_M` that stops just before the first `m_u`
is geometric: `P(T_M = t + 1) = (1 − θ)^t θ`, `P(T_M ≤ t) = 1 − (1 − θ)^t`, and its quantile
function is `Q(u) = ⌈log(1 − u)/log(1 − θ)⌉ ≥ log(1 − u)/log(1 − θ)` for `u ∈ [0, 1)`; for every
database and every request strategy. -/
theorem eq_B_2 (𝒳 ℛ : Type) [MeasurableSpace ℛ] (θ : Set.Ioo (0 : ℝ) 1)
    (A : RequestStrategy ℛ (B1Out 𝒳)) (x : 𝒳) :
    (∀ t : ℕ, interLaw (b1Process 𝒳 ℛ θ) A x {p | TM 𝒳 ℛ θ p = t + 1}
        = ENNReal.ofReal ((1 - θ.1) ^ t * θ.1)) ∧
    (∀ t : ℕ, interLaw (b1Process 𝒳 ℛ θ) A x {p | TM 𝒳 ℛ θ p ≤ t}
        = ENNReal.ofReal (1 - (1 - θ.1) ^ t)) ∧
    (∀ u : ℝ, 0 ≤ u → u < 1 →
      quantile (interLaw (b1Process 𝒳 ℛ θ) A x) (TM 𝒳 ℛ θ) u
          = ((⌈Real.log (1 - u) / Real.log (1 - θ.1)⌉₊ : ℕ) : ℝ≥0∞) ∧
        ENNReal.ofReal (Real.log (1 - u) / Real.log (1 - θ.1))
          ≤ quantile (interLaw (b1Process 𝒳 ℛ θ) A x) (TM 𝒳 ℛ θ) u) := by sorry

end PrivInfoHier.Main

