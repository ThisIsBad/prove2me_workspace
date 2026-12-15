import Mathlib
import Definitions.Def_PrivInfoHier_Main_Model
import Definitions.Def_PrivInfoHier_Main_Filter
import Definitions.Def_PrivInfoHier_Main_B1

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PrivInfoHier.Main

/-- App. B.1, (B.9): on the B.1 process (database space with a neighbouring pair `x₀ ∼ x₀′`,
`x₀ ≠ x₀′`), every `(ε, δ)`-valid spec-level filter `T_S` has
`U_δ(T_S) = (1/(1 − δ)) ∫_0^{1−δ} Q_{T_S}(u) du` under every database and request strategy, and
`U_δ(T_S) ≤ 1 + (1/((1 − δ) log(1 − θ))) ∫_0^{1−δ} log(1 − δ/(1 − u)) du = 1 − h(δ)/((1 − δ) log(1 − θ))
 = 1 + h(δ)/((1 − δ) log(1/(1 − θ))) ≤ 1 + h(δ)/(θ(1 − δ))`, `h` the binary entropy in nats. -/
theorem eq_B_9 (𝒳 ℛ : Type) [MeasurableSpace ℛ] (nb : 𝒳 → 𝒳 → Prop)
    (hnd : ∃ x₀ x₀' : 𝒳, nb x₀ x₀' ∧ x₀ ≠ x₀')
    (θ : Set.Ioo (0 : ℝ) 1) (ε δ : ℝ) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (𝒵 : Type) [MeasurableSpace 𝒵] (μZ : Measure 𝒵) [IsProbabilityMeasure μZ]
    (T : 𝒵 × Path ℛ (B1Out 𝒳) → ℕ) (hspec : IsSpecLevel T)
    (hvalid : IsValid (b1Process 𝒳 ℛ θ) nb ε δ μZ T) :
    (∀ (x : 𝒳) (A : RequestStrategy ℛ (B1Out 𝒳)),
      filterClippedMean (b1Process 𝒳 ℛ θ) μZ T δ
        = ENNReal.ofReal (1 / (1 - δ)) *
            ∫⁻ u in Set.Ioc 0 (1 - δ), quantile (filterLaw (b1Process 𝒳 ℛ θ) A x μZ) T u) ∧
    filterClippedMean (b1Process 𝒳 ℛ θ) μZ T δ
      ≤ ENNReal.ofReal (1 + (1 / ((1 - δ) * Real.log (1 - θ.1))) *
          ∫ u in (0 : ℝ)..(1 - δ), Real.log (1 - δ / (1 - u))) ∧
    1 + (1 / ((1 - δ) * Real.log (1 - θ.1))) * ∫ u in (0 : ℝ)..(1 - δ), Real.log (1 - δ / (1 - u))
      = 1 - Real.binEntropy δ / ((1 - δ) * Real.log (1 - θ.1)) ∧
    1 - Real.binEntropy δ / ((1 - δ) * Real.log (1 - θ.1))
      = 1 + Real.binEntropy δ / ((1 - δ) * Real.log (1 / (1 - θ.1))) ∧
    1 + Real.binEntropy δ / ((1 - δ) * Real.log (1 / (1 - θ.1)))
      ≤ 1 + Real.binEntropy δ / (θ.1 * (1 - δ)) := by sorry

end PrivInfoHier.Main

