import Mathlib
import Definitions.Def_LichtmanLargeModuli

namespace LichtmanLargeModuli

theorem lemma_6_5 :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ a : ℤ, a ≠ 0 → ∀ A B₀ : ℝ, 0 < A →
        ∃ K x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ Q : ℝ, Q < x ^ (1 - ε) →
          ∀ γ c : ℕ → ℂ, DivBdd B₀ γ → DivBdd B₀ c →
            ‖∑ q ∈ dyad Q,
                if Int.gcd (q : ℤ) a = 1 ∧
                    x ^ (1 / Real.log (Real.log x)) ≤ (smoothPart q (x ^ (1 / Real.log (Real.log x) ^ 3)) : ℝ) then
                  c q * ∑ b ∈ Finset.Icc 1 ⌊x⌋₊, γ b * ((Sn a q b : ℝ) : ℂ)
                else 0‖ ≤ K * x / Real.log x ^ A := by
  sorry

end LichtmanLargeModuli

