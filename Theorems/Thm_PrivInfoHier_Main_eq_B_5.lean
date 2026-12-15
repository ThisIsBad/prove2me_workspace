import Mathlib
import Definitions.Def_PrivInfoHier_Main_Model
import Definitions.Def_PrivInfoHier_Main_Filter
import Definitions.Def_PrivInfoHier_Main_B1

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PrivInfoHier.Main

/-- App. B.1, (B.5): on the B.1 process, for every request strategy, every pair of databases and
every `t`, `δ⁺_t = sup_S (P_x((R^t, Y^t) ∈ S) − e^ε P_{x′}((R^t, Y^t) ∈ S)) = E_x[(1 − e^{ε − L^{(t)}})_+]`,
where `e^{−L^{(t)}}` is the product of the density ratios `dm_i(x′)/dm_i(x)` at the outputs. -/
theorem eq_B_5 (𝒳 ℛ : Type) [MeasurableSpace ℛ] (θ : Set.Ioo (0 : ℝ) 1) (ε : ℝ) (hε : 0 < ε)
    (A : RequestStrategy ℛ (B1Out 𝒳)) (x x' : 𝒳) (t : ℕ) :
    deltaPlus (b1Process 𝒳 ℛ θ) A x x' ε t
      = ∫⁻ p, (1 - ENNReal.ofReal (Real.exp ε) * expNegCumLoss (b1Process 𝒳 ℛ θ) x x' t p)
          ∂(interLaw (b1Process 𝒳 ℛ θ) A x) := by sorry

end PrivInfoHier.Main

