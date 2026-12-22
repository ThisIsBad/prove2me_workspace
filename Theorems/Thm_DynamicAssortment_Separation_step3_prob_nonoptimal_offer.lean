import Mathlib
import Definitions.Def_DynamicAssortment_Separation_ChoiceModel
import Definitions.Def_DynamicAssortment_Separation_History
import Definitions.Def_DynamicAssortment_Separation_SeparationPolicy
import Definitions.Def_DynamicAssortment_Separation_AssumptionOne

namespace DynamicAssortment.Separation

/-- Step 3 of the proof of Theorem 2 (App. A, pp. 402–403): there is `c > 0` (not depending on
`κ₁` or `T`) such that every exploitation-phase customer `t` (0-based `t ≥ |𝒜| ⌈κ₁ log T⌉`)
is offered a nonoptimal assortment with probability
`ℙ{NO(t)} ≤ ∑_{A_j ∈ 𝒜} 2 |A_j| T^{-κ₁ c}`. -/
theorem step3_prob_nonoptimal_offer {N C : ℕ} (hC : 1 ≤ C) (hCN : C ≤ N)
    (f : ℝ → ℝ) (hf : IsNoiseDensity f) (w : Fin N → ℝ) (hw : ∀ i, 0 < w i)
    (μ : Fin N → ℝ) (opt : (Fin N → ℝ) → Finset (Fin N))
    (hopt : IsOptimalSelection f w C opt) (huniq : UniqueOptimum f w C μ (opt μ))
    (eta : Finset (Fin N) → (Fin N → ℝ) → (Fin N → ℝ)) (hid : Identifiability f C eta) :
    ∃ c : ℝ, 0 < c ∧ ∀ κ₁ : ℝ, 0 < κ₁ → ∀ T t : ℕ,
      numTests N C * ⌈κ₁ * Real.log T⌉₊ ≤ t → t < T →
        prob f μ (algorithm1 C opt eta κ₁ T)
            (fun h => offeredSeq (algorithm1 C opt eta κ₁ T) h t ≠ opt μ)
          ≤ ∑ j ∈ Finset.range (numTests N C),
              2 * ((testAssortment N C j).card : ℝ) * (T : ℝ) ^ (-(κ₁ * c)) := by sorry

end DynamicAssortment.Separation

