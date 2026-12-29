import Mathlib
import Definitions.Def_LichtmanLargeModuli

namespace LichtmanLargeModuli

theorem lemma_6_6 :
    ∀ E₁ E₂ : ℝ, ∃ E₃ K x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ N : Finset (ℕ × ℕ),
      (∀ p ∈ N, 0 < p.1 ∧ 0 < p.2 ∧ (p.1 : ℝ) ≤ x ^ E₁ ∧ (p.2 : ℝ) ≤ x ^ E₁ ∧ Nat.Coprime p.1 p.2 ∧
        (p.1.primeFactors.card : ℝ) ≤ E₂ * Real.log (Real.log x) ^ 3 ∧
        (p.2.primeFactors.card : ℝ) ≤ E₂ * Real.log (Real.log x) ^ 3) →
      ∃ (J : ℕ) (f : ℕ × ℕ → Fin J), (J : ℝ) ≤ K * Real.exp (E₃ * Real.log (Real.log x) ^ 4) ∧
        ∀ p ∈ N, ∀ p' ∈ N, f p = f p' → Nat.Coprime p.1 p'.2 ∧ Nat.Coprime p'.1 p.2 := by
  sorry

end LichtmanLargeModuli

