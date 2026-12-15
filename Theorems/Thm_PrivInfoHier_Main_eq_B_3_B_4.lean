import Mathlib
import Definitions.Def_PrivInfoHier_Main_Model
import Definitions.Def_PrivInfoHier_Main_Filter
import Definitions.Def_PrivInfoHier_Main_B1

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PrivInfoHier.Main

/-- App. B.1, (B.3)–(B.4), as printed: the chain bounding the δ-clipped mean of the B.1
mechanism-level filter `T_M` from below:
`U_δ(T_M) = (1/(1−δ)) ∫_0^{1−δ} Q_{T_M} ≥ (1 − δ − δ log(1/δ))/((1 − δ) log(1/(1 − θ)))`
`≥ (1 − δ − 1/e)/log(1/(1 − θ)) ≥ ((1 − θ)/θ)((e − 1)/e − δ) ≥ (1/θ)(e − 1)/e − δ/θ − 1`. -/
theorem eq_B_3_B_4 (𝒳 ℛ : Type) [MeasurableSpace ℛ] (θ : Set.Ioo (0 : ℝ) 1) (δ : ℝ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (∀ (x : 𝒳) (A : RequestStrategy ℛ (B1Out 𝒳)),
      clippedMean (fun i : 𝒳 × RequestStrategy ℛ (B1Out 𝒳) => interLaw (b1Process 𝒳 ℛ θ) i.2 i.1)
          (TM 𝒳 ℛ θ) δ
        = ENNReal.ofReal (1 / (1 - δ)) *
            ∫⁻ u in Set.Ioc 0 (1 - δ), quantile (interLaw (b1Process 𝒳 ℛ θ) A x) (TM 𝒳 ℛ θ) u) ∧
    ENNReal.ofReal ((1 - δ - δ * Real.log (1 / δ)) / ((1 - δ) * Real.log (1 / (1 - θ.1))))
      ≤ clippedMean (fun i : 𝒳 × RequestStrategy ℛ (B1Out 𝒳) => interLaw (b1Process 𝒳 ℛ θ) i.2 i.1)
          (TM 𝒳 ℛ θ) δ ∧
    (1 - δ - 1 / Real.exp 1) / Real.log (1 / (1 - θ.1))
      ≤ (1 - δ - δ * Real.log (1 / δ)) / ((1 - δ) * Real.log (1 / (1 - θ.1))) ∧
    ((1 - θ.1) / θ.1) * ((Real.exp 1 - 1) / Real.exp 1 - δ)
      ≤ (1 - δ - 1 / Real.exp 1) / Real.log (1 / (1 - θ.1)) ∧
    (1 / θ.1) * ((Real.exp 1 - 1) / Real.exp 1) - δ / θ.1 - 1
      ≤ ((1 - θ.1) / θ.1) * ((Real.exp 1 - 1) / Real.exp 1 - δ) := by sorry

end PrivInfoHier.Main

