import Mathlib
import Definitions.Def_SilverRateSC_aBeta

namespace SilverRateSC

/-- **The arc**: the shorter arc of the circle with center `(β, β)` and radius `R = 1 + β`
joining `(c_β, 0)` to `(β, −1)`, i.e. the points `(p, q)` of that circle with `p ≥ β` and
`−1 ≤ q ≤ 0`. -/
def arcPts (β : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | (z 0 - β) ^ 2 + (z 1 - β) ^ 2 = RBeta β ^ 2 ∧ β ≤ z 0 ∧ -1 ≤ z 1 ∧ z 1 ≤ 0}

/-- **The set `K`** of the bending construction: the convex hull of the origin and the shorter
arc of the circle with center `(β, β)` and radius `R = 1 + β` joining `(c_β, 0)` to `(β, −1)`.

Liu, Ye, *Silver Rate Is (Almost) Optimal for Gradient Descent: The Strongly Convex Case*,
arXiv:2609.26873, §A.1, p. 29: "Let K be the convex hull of the origin and the shorter arc of this
circle joining (cβ,0) to (β,−1)."

**Formalization Note** `ℝ²` is `EuclideanSpace ℝ (Fin 2)`, coordinate `0` first. On the circle,
the conditions `p ≥ β`, `−1 ≤ q ≤ 0` cut out exactly the arc between the two endpoints: `q = 0`
forces `p = β + √(1 + 2β) = c_β`, `q = −1` forces `p = β`, and the arc spans less than a
quarter turn, so it is the shorter one. -/
def arcK (β : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  convexHull ℝ ({0} ∪ arcPts β)

end SilverRateSC
