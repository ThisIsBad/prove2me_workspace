import Mathlib
import Definitions.Def_DynamicAssortment_Separation_ChoiceModel
import Definitions.Def_DynamicAssortment_Separation_History
import Definitions.Def_DynamicAssortment_Separation_SeparationPolicy
import Definitions.Def_DynamicAssortment_Separation_AssumptionOne

namespace DynamicAssortment.Separation

/-- Lemma 1 (App. A, p. 402): under Algorithm 1, for a test assortment `A_j` and `i ∈ A_j`,
`ℙ{|∑_{u<t} (Z_i^u - p_i(A_j, μ)) 1{S_u = A_j}| ≥ ε T^j(t), T^j(t) ≥ n} ≤ 2 exp(-c(ε) n)`
for every `n ≥ 1`, with `c(ε) > 0` not depending on `κ₁`, `T`, `t` or `n`. -/
theorem lemma1_frequency_concentration {N C : ℕ} (hC : 1 ≤ C) (hCN : C ≤ N)
    (f : ℝ → ℝ) (hf : IsNoiseDensity f) (w : Fin N → ℝ) (hw : ∀ i, 0 < w i)
    (μ : Fin N → ℝ) (opt : (Fin N → ℝ) → Finset (Fin N))
    (hopt : IsOptimalSelection f w C opt) (huniq : UniqueOptimum f w C μ (opt μ))
    (eta : Finset (Fin N) → (Fin N → ℝ) → (Fin N → ℝ)) (hid : Identifiability f C eta)
    (j : ℕ) (hj : j < numTests N C) (i : Fin N) (hi : i ∈ testAssortment N C j) :
    ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ κ₁ : ℝ, 0 < κ₁ → ∀ T t n : ℕ, t < T → 1 ≤ n →
      prob f μ (algorithm1 C opt eta κ₁ T) (fun h =>
          ε * (visitCount (offeredSeq (algorithm1 C opt eta κ₁ T) h) (testAssortment N C j) t : ℝ)
              ≤ |∑ u ∈ Finset.range t,
                  (purchased (histSeq h) u i - choiceProb f μ (testAssortment N C j) i) *
                    (if offeredSeq (algorithm1 C opt eta κ₁ T) h u = testAssortment N C j
                      then (1 : ℝ) else 0)| ∧
            n ≤ visitCount (offeredSeq (algorithm1 C opt eta κ₁ T) h) (testAssortment N C j) t)
        ≤ 2 * Real.exp (-(c * n)) := by sorry

end DynamicAssortment.Separation

