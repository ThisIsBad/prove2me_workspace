import Mathlib

namespace StaticCalendar

/-- `E[min{c, Bin(T,p)}]`, arXiv:1811.01077v5, p.14, written as the explicit binomial sum. -/
noncomputable def binomMinExp (T : ℕ) (p c : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (T + 1), (T.choose k : ℝ) * p ^ k * (1 - p) ^ (T - k) * min c (k : ℝ)

end StaticCalendar
