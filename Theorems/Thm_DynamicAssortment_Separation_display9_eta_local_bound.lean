import Mathlib
import Definitions.Def_DynamicAssortment_Separation_ChoiceModel
import Definitions.Def_DynamicAssortment_Separation_History
import Definitions.Def_DynamicAssortment_Separation_SeparationPolicy
import Definitions.Def_DynamicAssortment_Separation_AssumptionOne

namespace DynamicAssortment.Separation

/-- Display (9) (App. A, p. 402): for every small enough `ε > 0` there is `1 < κ(ε) < ∞` with
`‖μ - μ̂_t‖_{A_j} ≤ κ(ε) ‖p - p̂_t‖_{A_j}` whenever `‖p - p̂_t‖_{A_j} < ε`, where
`p_i = p_i(A_j, μ)`; deterministic, for any past assortments `S`, purchases `h` and time `t`. -/
theorem display9_eta_local_bound {N C : ℕ} (hC : 1 ≤ C) (hCN : C ≤ N)
    (f : ℝ → ℝ) (hf : IsNoiseDensity f) (w : Fin N → ℝ) (hw : ∀ i, 0 < w i)
    (μ : Fin N → ℝ) (opt : (Fin N → ℝ) → Finset (Fin N))
    (hopt : IsOptimalSelection f w C opt) (huniq : UniqueOptimum f w C μ (opt μ))
    (eta : Finset (Fin N) → (Fin N → ℝ) → (Fin N → ℝ)) (hid : Identifiability f C eta) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∃ κ : ℝ, 1 < κ ∧
      ∀ j < numTests N C, ∀ (S : ℕ → Finset (Fin N)) (h : ℕ → Option (Fin N)) (t : ℕ),
        normOn (testAssortment N C j) ((fun i => choiceProb f μ (testAssortment N C j) i) -
            freqEstimate S h (testAssortment N C j) t) < ε →
          normOn (testAssortment N C j) (μ - muHat C eta S h t) ≤
            κ * normOn (testAssortment N C j) ((fun i => choiceProb f μ (testAssortment N C j) i) -
              freqEstimate S h (testAssortment N C j) t) := by sorry

end DynamicAssortment.Separation

