import Mathlib
import Definitions.Def_SilverRateLB_gdRun
import Definitions.Def_HighResODE_NAGSC_FunctionClass

open scoped ENNReal

namespace SilverRateSC

/-- **Worst-case squared-distance ratio** `D_{n,κ}(H)`, (1):
`D_{n,κ}(H) := sup_{d ∈ ℕ} sup_{F ∈ F_{1/κ,1}(ℝ^d)} sup_{x_0 ≠ x_*} ‖x_n − x_*‖² / ‖x_0 − x_*‖²`,
where `F_{1/κ,1}(ℝ^d)` is the class of differentiable `1/κ`-strongly convex functions on `ℝ^d`
with `1`-Lipschitz gradient, `x_*` is the minimizer of `F`, and `x_n` is the gradient-descent
iterate after the schedule `H = (h_1, …, h_n)` started at `x_0`.

Liu, Ye, *Silver Rate Is (Almost) Optimal for Gradient Descent: The Strongly Convex Case*,
arXiv:2609.26873, §1.1, (1), p. 5 (normalization `L = 1`, `µ = 1/κ`: footnote 3, p. 4).

**Formalization Note** The supremum is taken in `ℝ≥0∞`, so an unbounded family would give `⊤`
and no junk value `0` arises. `F_{1/κ,1}(ℝ^d)` is `HighResODE.NAGSC.IsS1 F κ⁻¹ 1`
(differentiable, convex, `1`-Lipschitz gradient, `κ⁻¹`-strongly convex, `0 < κ⁻¹ ≤ 1`); for
`κ < 1` the class is empty in every dimension `d ≥ 1`, as in the paper. The minimizer is the binder
`x_*` with `∀ y, F x_* ≤ F y` (unique by strong convexity). The schedule is a `List ℝ` read left
to right and `n` is its length; `x_n` is `SilverRateLB.gdRun F H x₀`. `d = 0` contributes nothing
(there is no `x_0 ≠ x_*`). -/
noncomputable def worstDist (κ : ℝ) (H : List ℝ) : ℝ≥0∞ :=
  ⨆ (d : ℕ) (F : EuclideanSpace ℝ (Fin d) → ℝ) (_ : HighResODE.NAGSC.IsS1 F κ⁻¹ 1)
    (xs : EuclideanSpace ℝ (Fin d)) (_ : ∀ y, F xs ≤ F y)
    (x₀ : EuclideanSpace ℝ (Fin d)) (_ : x₀ ≠ xs),
    ENNReal.ofReal (‖SilverRateLB.gdRun F H x₀ - xs‖ ^ 2 / ‖x₀ - xs‖ ^ 2)

end SilverRateSC
