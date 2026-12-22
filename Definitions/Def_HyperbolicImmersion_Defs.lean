import Mathlib

namespace HyperbolicImmersion

open scoped ContDiff

/-- The upper half-plane, the underlying set of the Poincaré model of the hyperbolic plane. -/
def upperHalfPlane : Set (ℝ × ℝ) := {p | 0 < p.2}

/-- `f` is a smooth (C^∞) isometric immersion of the Poincaré upper half-plane, with metric
`(dx² + dy²) / y²`, into Euclidean `R⁴`. -/
def IsSmoothIsometricImmersion (f : ℝ × ℝ → EuclideanSpace ℝ (Fin 4)) : Prop :=
  ContDiffOn ℝ ∞ f upperHalfPlane ∧
    ∀ p ∈ upperHalfPlane, ∀ v : ℝ × ℝ,
      ‖fderiv ℝ f p v‖ ^ 2 = (v.1 ^ 2 + v.2 ^ 2) / p.2 ^ 2

end HyperbolicImmersion