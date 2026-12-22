import Mathlib

namespace KatyushaNs

/-- **Convex and `L`-smooth (Definition 1.2).**
Allen-Zhu, *Katyusha: The First Direct Acceleration of Stochastic Gradient Methods*,
arXiv:1603.05953v6, Definition 1.2, p. 6 (PDF p. 7): "For a convex function f : Rn → R, …
f is L-smooth if ∀x, y ∈ Rn, it satisfies ‖∇f(x) − ∇f(y)‖ ≤ L‖x − y‖."

`IsConvexLSmooth L φ` says: `φ` is convex on `ℝᵈ`, differentiable, and its gradient is
`L`-Lipschitz: `‖∇φ(x) − ∇φ(y)‖ ≤ L‖x − y‖` for all `x, y`. This is the hypothesis on each
summand `fᵢ` of Problem (1.1) in Theorem 4.1 ("each fi(x) is convex, L-smooth").

**Formalization Note.** `ℝᵈ` is `EuclideanSpace ℝ (Fin d)` and `∇` is Mathlib's `gradient`; the
clause `Differentiable ℝ φ` makes `gradient φ` the true gradient (Mathlib's `gradient` is `0` at
points of non-differentiability). `0 < L` is not bundled; the theorems state it separately. -/
def IsConvexLSmooth {d : ℕ} (L : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ConvexOn ℝ Set.univ φ ∧ Differentiable ℝ φ ∧
    ∀ x y : EuclideanSpace ℝ (Fin d), ‖gradient φ x - gradient φ y‖ ≤ L * ‖x - y‖

end KatyushaNs
