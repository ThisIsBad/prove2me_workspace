import Mathlib

namespace SuperPolyak

/-- **Solution set** `X* = argmin_{x ∈ ℝᵈ} f(x)` (Charisopoulos & Davis, *A superlinearly
convergent subgradient method for sharp semismooth problems*, arXiv:2201.04611v1, §2, display (6),
p.7): the set of global minimizers of `f : ℝᵈ → ℝ`.

**Formalization Note** `ℝᵈ` is `EuclideanSpace ℝ (Fin d)`. When `x̄ ∈ X*`, the optimal value
`f*` of the paper is `f x̄`; the mission's statements write `f x̄` for `f*`. -/
def solutionSet {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ y, f x ≤ f y}

/-- **Projection map** `P_X(x) := argmin_{y ∈ X} ‖y − x‖` (arXiv:2201.04611v1, §1.1, p.5): the
*set* of nearest points of `X` to `x`. The paper's "`x̂ ∈ P_{X*}(x)`" means any such nearest point.

**Formalization Note** The distance `dist(x, X) := inf_{y ∈ X} ‖y − x‖` of the same paragraph is
Mathlib's `Metric.infDist x X`. For a nonempty closed set in `ℝᵈ` the set `P_X(x)` is nonempty;
for an arbitrary set it may be empty, and no statement of the mission asserts that it is not. -/
def nearestPoints {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {y | y ∈ X ∧ ∀ z ∈ X, ‖y - x‖ ≤ ‖z - x‖}

end SuperPolyak
