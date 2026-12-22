import Mathlib

open MeasureTheory Matrix

namespace ScalarMultiRisk

/-- **The inner product of a price and a portfolio.** `S^T X`, the random variable
`ω ↦ S(ω)ᵀ X(ω)`, used throughout arXiv:1807.10694v5, §3.2 and §4. -/
def payoff {Ω : Type*} {d : ℕ} (S X : Ω → Fin d → ℝ) : Ω → ℝ :=
  fun ω => S ω ⬝ᵥ X ω

end ScalarMultiRisk
