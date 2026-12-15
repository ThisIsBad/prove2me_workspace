import Mathlib

namespace MoreauProx.Decomposition

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- `Γ₀(H)` (Moreau 1965, §2.a, pp. 275–276): the functions `f : H → ]−∞, +∞]` that are convex,
lower semicontinuous and not identically `+∞`. Values live in `EReal`; `f x ≠ ⊥` excludes `−∞`.
Convexity of an extended-valued function is convexity of its epigraph `{(x, r) | f x ≤ r}` in
`H × ℝ`. -/
structure GammaZero (f : H → EReal) : Prop where
  ne_bot : ∀ x, f x ≠ ⊥
  exists_ne_top : ∃ x, f x ≠ ⊤
  convex_epigraph : Convex ℝ {p : H × ℝ | f p.1 ≤ (p.2 : EReal)}
  lowerSemicontinuous : LowerSemicontinuous f

/-- The dual (conjugate) function of `f` (Moreau 1965, (2.2), p. 276):
`g(y) = sup_{x ∈ H} [(x | y) − f(x)]`, computed in `EReal` (a term with `f x = +∞` is `−∞`). -/
noncomputable def conj (f : H → EReal) (y : H) : EReal :=
  ⨆ x, ((⟪x, y⟫_ℝ : ℝ) : EReal) - f x

/-- The subdifferential `∂f(x)` (Moreau 1965, §2.c, p. 277): the points `y` conjugate to `x`
with respect to `f` and its dual, i.e. with `f(x) + g(y) = (x | y)`. -/
def subdiff (f : H → EReal) (x : H) : Set H :=
  {y | f x + conj f y = ((⟪x, y⟫_ℝ : ℝ) : EReal)}

/-- The proximal objective `Φ(u) = ½‖u − z‖² + f(u)` (Moreau 1965, 3.a, p. 278). -/
noncomputable def proxObjective (f : H → EReal) (z u : H) : EReal :=
  ((‖u - z‖ ^ 2 / 2 : ℝ) : EReal) + f u

/-- `x` is a proximal point of `z` relative to `f`: `x` minimizes `u ↦ ½‖u − z‖² + f(u)` over
`H` (Moreau 1965, 3.b, p. 278). For `f ∈ Γ₀(H)` this minimizer exists and is unique (3.a), and
`IsProx f z x` is exactly `x = prox_f z`. -/
def IsProx (f : H → EReal) (z x : H) : Prop :=
  ∀ u, proxObjective f z x ≤ proxObjective f z u

end MoreauProx.Decomposition
