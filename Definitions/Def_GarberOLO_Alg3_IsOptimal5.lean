import Mathlib

namespace GarberOLO.Alg3

/-- **Optimal solutions of Problem (5)** (Lemma 5).
Garber, *Efficient Online Linear Optimization with Approximation Algorithms*, arXiv:1709.03093v1, Lemma 5, eq. (5), p. 10: "let (a₁, …, a_N) be an optimal solution to the following
optimization problem: min ½ ‖Σ_{i=1}^N aᵢ vᵢ − x‖² s.t. ∀ i ∈ {1, …, N} : aᵢ ≥ 0,
Σ_{i=1}^N aᵢ = 1. (5)"

`IsOptimal5 x v a` says that `a` lies in the probability simplex of `ℝᴺ` and that
`½ ‖Σᵢ aᵢ vᵢ − x‖²` is at most the same quantity for every point `b` of the simplex.

**Formalization Note.** For `N = 0` the simplex is empty and no `a` is optimal. -/
def IsOptimal5 {d N : ℕ} (x : EuclideanSpace ℝ (Fin d)) (v : Fin N → EuclideanSpace ℝ (Fin d))
    (a : Fin N → ℝ) : Prop :=
  (∀ i, 0 ≤ a i) ∧ ∑ i, a i = 1 ∧
    ∀ b : Fin N → ℝ, (∀ i, 0 ≤ b i) → ∑ i, b i = 1 →
      (1 / 2 : ℝ) * ‖∑ i, a i • v i - x‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖∑ i, b i • v i - x‖ ^ 2

end GarberOLO.Alg3
