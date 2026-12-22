import Mathlib

namespace SilverRateSC

/-- The radius `R = 1 + β` of the circular arc, (31). -/
noncomputable def RBeta (β : ℝ) : ℝ := 1 + β

/-- The constant `c_β = β + √(1 + 2β)`, (31): the first coordinate of the endpoint `(c_β, 0)`
of the arc. -/
noncomputable def cBeta (β : ℝ) : ℝ := β + Real.sqrt (1 + 2 * β)

/-- **The bending constants** (31), (34): `R = 1 + β`, `c_β = β + √(1 + 2β)` and
`a_β := 8 + 4β + 4 exp[(√2·R − β)/β]`, for a bending parameter `0 < β ≤ 1/4`.

Liu, Ye, *Silver Rate Is (Almost) Optimal for Gradient Descent: The Strongly Convex Case*,
arXiv:2609.26873, §A.1, (31), p. 29 and (34), p. 30.

**Formalization Note** In (34) the radical covers only `2`: the exponent is `(√2 · R − β)/β`
(checked on the rendered page). The definitions are used only with `0 < β ≤ 1/4`. -/
noncomputable def aBeta (β : ℝ) : ℝ :=
  8 + 4 * β + 4 * Real.exp ((Real.sqrt 2 * RBeta β - β) / β)

end SilverRateSC
