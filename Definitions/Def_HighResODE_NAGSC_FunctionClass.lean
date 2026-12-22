import Mathlib

namespace HighResODE.NAGSC

open scoped InnerProductSpace

/-- The Euclidean space `ℝⁿ`. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- §1.4, p. 8: `f ∈ F¹_L(ℝⁿ)`, the class of `L`-smooth convex functions: `L > 0`,
`f(y) ≥ f(x) + ⟨∇f(x), y − x⟩` for all `x, y`, and `‖∇f(x) − ∇f(y)‖ ≤ L‖x − y‖`. -/
structure IsF1 {n : ℕ} (f : E n → ℝ) (L : ℝ) : Prop where
  L_pos : 0 < L
  differentiable : Differentiable ℝ f
  convex : ∀ x y : E n, f x + ⟪gradient f x, y - x⟫_ℝ ≤ f y
  lipschitz_gradient : ∀ x y : E n, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖

/-- §1.4, p. 8: `f ∈ S¹_{μ,L}(ℝⁿ)`: `f ∈ F¹_L(ℝⁿ)`, `0 < μ ≤ L`, and
`f(y) ≥ f(x) + ⟨∇f(x), y − x⟩ + (μ/2)‖y − x‖²` for all `x, y`. -/
structure IsS1 {n : ℕ} (f : E n → ℝ) (μ L : ℝ) : Prop where
  isF1 : IsF1 f L
  mu_pos : 0 < μ
  mu_le_L : μ ≤ L
  strongly_convex : ∀ x y : E n, f x + ⟪gradient f x, y - x⟫_ℝ + μ / 2 * ‖y - x‖ ^ 2 ≤ f y

end HighResODE.NAGSC
