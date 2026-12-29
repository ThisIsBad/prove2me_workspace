import Mathlib

namespace QAdvFew.PoQOracle

/-- A negligible function (Goldin, Lombardi, Morimae, *Quantum Advantage has Few Complexity
Implications*, arXiv:2611.05303v1, §3.1, p. 11 (PDF p. 13): "A nonnegative function `ν(n)` is
negligible if for every constant `c > 0`, `ν(n) ≤ n^{−c}` for all sufficiently large `n`"). -/
def Negligible (ν : ℕ → ℝ) : Prop :=
  (∀ n, 0 ≤ ν n) ∧ ∀ c : ℝ, 0 < c → ∀ᶠ n : ℕ in Filter.atTop, ν n ≤ (n : ℝ) ^ (-c)

end QAdvFew.PoQOracle
