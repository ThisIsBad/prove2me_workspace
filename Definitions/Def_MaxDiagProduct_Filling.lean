import Mathlib

namespace MaxDiagProduct

/-!
# The column-filling functions `t`, `r`, `ψ`, `h`

Lavi, *The Maximum Diagonal Product of a Stochastic Matrix of Bounded Rank*, hexagon:2611.00296v1, (2.5), p. 4 (PDF p. 4).

**Formalization Note.** The paper defines these for `0 < x ≤ 1`, and every theorem uses them only
there. `t(x)` is the floor of `1/x`, a natural number.
-/

/-- `t(x) = ⌊1/x⌋` ((2.5), p. 4). -/
noncomputable def fillT (x : ℝ) : ℕ := ⌊1 / x⌋₊

/-- `r(x) = 1 - t(x) x` ((2.5), p. 4). -/
noncomputable def fillR (x : ℝ) : ℝ := 1 - (fillT x : ℝ) * x

/-- `ψ(x) = r(x) (x - r(x))` ((2.5), p. 4). -/
noncomputable def fillPsi (x : ℝ) : ℝ := fillR x * (x - fillR x)

/-- `h(x) = x + ψ(x)` ((2.5), p. 4). -/
noncomputable def fillH (x : ℝ) : ℝ := x + fillPsi x

end MaxDiagProduct
