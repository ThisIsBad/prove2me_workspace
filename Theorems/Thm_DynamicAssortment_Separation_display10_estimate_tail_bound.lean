import Mathlib
import Definitions.Def_DynamicAssortment_Separation_ChoiceModel
import Definitions.Def_DynamicAssortment_Separation_History
import Definitions.Def_DynamicAssortment_Separation_SeparationPolicy
import Definitions.Def_DynamicAssortment_Separation_AssumptionOne

namespace DynamicAssortment.Separation

/-- Display (10) (App. A, p. 402): under Algorithm 1, for every `ε > 0` there is `c > 0`
(not depending on `κ₁`, `T`, `t`, `n`) with
`ℙ{‖μ - μ̂_t‖_{A_j} > ε, T^j(t) ≥ n} ≤ 2 |A_j| exp(-c n)` for every `n ≥ 1`. -/
theorem display10_estimate_tail_bound {N C : ℕ} (hC : 1 ≤ C) (hCN : C ≤ N)
    (f : ℝ → ℝ) (hf : IsNoiseDensity f) (w : Fin N → ℝ) (hw : ∀ i, 0 < w i)
    (μ : Fin N → ℝ) (opt : (Fin N → ℝ) → Finset (Fin N))
    (hopt : IsOptimalSelection f w C opt) (huniq : UniqueOptimum f w C μ (opt μ))
    (eta : Finset (Fin N) → (Fin N → ℝ) → (Fin N → ℝ)) (hid : Identifiability f C eta) :
    ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ κ₁ : ℝ, 0 < κ₁ → ∀ T t n : ℕ, t < T → 1 ≤ n →
      ∀ j < numTests N C,
        prob f μ (algorithm1 C opt eta κ₁ T) (fun h =>
            ε < normOn (testAssortment N C j)
                (μ - muHat C eta (offeredSeq (algorithm1 C opt eta κ₁ T) h) (histSeq h) t) ∧
              n ≤ visitCount (offeredSeq (algorithm1 C opt eta κ₁ T) h) (testAssortment N C j) t)
          ≤ 2 * ((testAssortment N C j).card : ℝ) * Real.exp (-(c * n)) := by sorry

end DynamicAssortment.Separation

