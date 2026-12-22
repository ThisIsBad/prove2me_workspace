import Mathlib

namespace PrefixVR.Supplement

/-- **Assumption 4 (the PL condition).** Jiang, Wang, Yang, Li, Zhang, *Memory-efficient
Finite-sum Optimization without Full Gradient Refreshes* (manuscript, sha256 ed33106a…),
Assumption 4, Eq. (13), p.8: "There exists μ > 0 such that, for all x ∈ ℝᵈ,
½‖∇f(x)‖² ≥ μ(f(x) − f_*)."

`Assumption4 f μ` says `0 < μ` and `½‖∇f(x)‖² ≥ μ (f(x) − f_*)` for every `x`, with
`f_* = ⨅ y, f y` (Assumption 2, p.4).

**Formalization Note.** `ℝᵈ` is `EuclideanSpace ℝ (Fin d)` and `∇f` is Mathlib's `gradient`.
The infimum `f_*` is the real infimum `⨅ y, f y`; it is the true infimum when `f` is bounded
below (Assumption 2), which every theorem using this definition assumes separately. No minimizer
is required to exist. -/
def Assumption4 {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (μ : ℝ) : Prop :=
  0 < μ ∧ ∀ x : EuclideanSpace ℝ (Fin d), μ * (f x - ⨅ y, f y) ≤ (1 / 2) * ‖gradient f x‖ ^ 2

end PrefixVR.Supplement
