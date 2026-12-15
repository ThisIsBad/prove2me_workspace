import Mathlib

namespace ApproxVI

/-- The time grid of Ramaswamy & Bhatnagar, *Analyzing Approximate Value Iteration Algorithms*,
arXiv:1709.04673v5, §6.1, p.22: `t₀ := 0` and `tₙ := Σ_{m=0}^{n−1} a(m)` for `n ≥ 1`. -/
def tSeq (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.range n, a m

end ApproxVI
