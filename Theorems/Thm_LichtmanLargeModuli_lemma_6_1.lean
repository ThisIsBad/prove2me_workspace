import Mathlib
import Definitions.Def_LichtmanLargeModuli

namespace LichtmanLargeModuli

theorem lemma_6_1 :
    ∀ (a : ℤ) (C ε : ℝ), 0 < C → 0 < ε →
      ∃ E K x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ (q : ℕ) (y : ℝ) (b : ℤ),
        1 ≤ q → Int.gcd a q = 1 → |(b : ℝ)| < x - y → (q : ℝ) * x ^ ε ≤ y → y ≤ x →
        ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => x - y ≤ n ∧ (n : ℤ) ≡ a [ZMOD (q : ℤ)]),
            tauR n ^ C * tauR (((n : ℤ) - b).natAbs) ^ C ≤ K * (y / q) * (tauR q * Real.log x) ^ E := by
  sorry

end LichtmanLargeModuli

