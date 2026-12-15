import Mathlib
import Definitions.Def_PrivInfoHier_Main_Model
import Definitions.Def_PrivInfoHier_Main_Filter
import Definitions.Def_PrivInfoHier_Main_B1

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PrivInfoHier.Main

/-- App. B.1, (B.8): on the B.1 process (database space with a neighbouring pair `x₀ ∼ x₀′`,
`x₀ ≠ x₀′`), every `(ε, δ)`-valid spec-level filter `T_S` has, under every database and every
request strategy, `Q_{T_S}(u) ≤ 1 + log(1 − δ/(1 − u))/log(1 − θ)` for `0 ≤ u < 1 − δ`. -/
theorem eq_B_8 (𝒳 ℛ : Type) [MeasurableSpace ℛ] (nb : 𝒳 → 𝒳 → Prop)
    (hnd : ∃ x₀ x₀' : 𝒳, nb x₀ x₀' ∧ x₀ ≠ x₀')
    (θ : Set.Ioo (0 : ℝ) 1) (ε δ : ℝ) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (𝒵 : Type) [MeasurableSpace 𝒵] (μZ : Measure 𝒵) [IsProbabilityMeasure μZ]
    (T : 𝒵 × Path ℛ (B1Out 𝒳) → ℕ) (hspec : IsSpecLevel T)
    (hvalid : IsValid (b1Process 𝒳 ℛ θ) nb ε δ μZ T)
    (A : RequestStrategy ℛ (B1Out 𝒳)) (x : 𝒳) (u : ℝ) (hu0 : 0 ≤ u) (hu : u < 1 - δ) :
    quantile (filterLaw (b1Process 𝒳 ℛ θ) A x μZ) T u
      ≤ ENNReal.ofReal (1 + Real.log (1 - δ / (1 - u)) / Real.log (1 - θ.1)) := by sorry

end PrivInfoHier.Main

