import Mathlib

namespace ExplicitMertensBound

theorem mawia_large_of_theta_tail
    (hθ : ∀ x : ℝ, 10 ^ 8 ≤ x →
      |(∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (p : ℝ)) - x| < 100 * x / (Real.log x) ^ 4)
    (x : ℝ) (hx : 10 ^ 8 ≤ x) :
    |(∑ p ∈ Nat.primesLE ⌊x⌋₊, 1 / (p : ℝ)) - Real.log (Real.log x) -
        (Real.eulerMascheroniConstant +
          ∑' p : Nat.Primes, (Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ)))| ≤
      4 / (Real.log x) ^ 3 := by
  sorry

end ExplicitMertensBound

