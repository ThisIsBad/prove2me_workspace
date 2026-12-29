import Mathlib

open Filter Topology
open scoped InnerProductSpace

namespace NonconvexSplitting.Shared

/-- `v` is a regular (Fréchet) subgradient of the extended-real-valued function `f` at `x`:
`f x < +∞` and, for every `ε > 0`, `f x + ⟪v, z - x⟫ - ε ‖z - x‖ ≤ f z` for all `z` near `x`.
For `f` never equal to `-∞` this is the condition
`liminf_{z → x} (f z - f x - ⟪v, z - x⟫) / ‖z - x‖ ≥ 0` inside (2) of Li–Pong (p. 3). -/
def IsRegularSubgrad {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (f : X → EReal) (x v : X) : Prop :=
  f x ≠ ⊤ ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ z in 𝓝 x,
    f x + ((⟪v, z - x⟫_ℝ - ε * ‖z - x‖ : ℝ) : EReal) ≤ f z

/-- The limiting subdifferential (2) of Li–Pong (p. 3): `v ∈ ∂f(x)` iff `f x < +∞` and there are
sequences `xs t → x` with `f (xs t) → f x` and `vs t → v`, where each `vs t` is a regular
subgradient of `f` at `xs t`. -/
def LimitingSubdiff {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (f : X → EReal) (x : X) : Set X :=
  {v | f x ≠ ⊤ ∧ ∃ xs vs : ℕ → X,
    Tendsto xs atTop (𝓝 x) ∧ Tendsto (fun t => f (xs t)) atTop (𝓝 (f x)) ∧
    Tendsto vs atTop (𝓝 v) ∧ ∀ t, IsRegularSubgrad f (xs t) (vs t)}

end NonconvexSplitting.Shared
