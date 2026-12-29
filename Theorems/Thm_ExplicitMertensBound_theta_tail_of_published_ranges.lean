import Mathlib

namespace ExplicitMertensBound

theorem theta_tail_of_published_ranges
    (hB : ∀ x : ℝ, 11 < x → x ≤ 10 ^ 19 → |Chebyshev.psi x - x| ≤ (94 / 100) * Real.sqrt x)
    (hS : ∀ x : ℝ, 10 ^ 8 ≤ x →
      Chebyshev.psi x - Chebyshev.theta x <
        (1 + 147 / 10 ^ 9) * Real.sqrt x + (178 / 100) * x ^ ((1 : ℝ) / 3))
    (hK : ∀ x : ℝ, Real.exp 43 < x →
      |Chebyshev.theta x - x| ≤ (57184 / 1000) * x / (Real.log x) ^ 4)
    (x : ℝ) (h1 : 10 ^ 8 ≤ x) :
    |(∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (p : ℝ)) - x| < 100 * x / (Real.log x) ^ 4 := by
  sorry

end ExplicitMertensBound

