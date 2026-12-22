import Mathlib
import Definitions.Def_KatyushaNs_IsConvexLSmooth

namespace SilverRateSC

/-- **A local hard function with input threshold `ℓ_i`**: `Φ : ℝ² → ℝ` is nonnegative, convex
and `1`-smooth, `∂_YΦ ≤ 0` everywhere, and `Φ(X, Y) = 0` whenever `X ≤ ℓ_i`, `Y ≥ 0`.

Liu, Ye, *Silver Rate Is (Almost) Optimal for Gradient Descent: The Strongly Convex Case*,
arXiv:2609.26873, Lemmas 3.1–3.3, pp. 15–16 (the common first sentence of the three lemmas).

**Formalization Note** `ℝ²` is `EuclideanSpace ℝ (Fin 2)` with coordinates `(X, Y)`; `∂_YΦ` is
coordinate `1` of Mathlib's `gradient`. "Convex and `1`-smooth" is the published
`KatyushaNs.IsConvexLSmooth 1 Φ` (convex, differentiable, `1`-Lipschitz gradient), so the gradient
is the true one. -/
def IsLocalComponent (Φ : EuclideanSpace ℝ (Fin 2) → ℝ) (ℓ : ℝ) : Prop :=
  (∀ z, 0 ≤ Φ z) ∧ KatyushaNs.IsConvexLSmooth 1 Φ ∧ (∀ z, gradient Φ z 1 ≤ 0) ∧
    ∀ X Y : ℝ, X ≤ ℓ → 0 ≤ Y → Φ !₂[X, Y] = 0

/-- `∂_YΦ(X, Y) = 0` for all `X ∈ ℝ`, `Y ≥ ℓ_{i+1}` (Lemmas 3.1 and 3.3). -/
def IsFlatAbove (Φ : EuclideanSpace ℝ (Fin 2) → ℝ) (ℓ' : ℝ) : Prop :=
  ∀ X Y : ℝ, ℓ' ≤ Y → gradient Φ !₂[X, Y] 1 = 0

end SilverRateSC
