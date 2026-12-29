import Mathlib
import Definitions.Def_UnboundedMinimaCG_Family

set_option autoImplicit false

namespace UnboundedMinimaCG.Ground

/-!
# The sets `Y_j` and `Y_{i:j}`

Miah, *Maximal Sublattices of Convex Geometries with Unbounded Complement Minima*,
hexagon:2610.00541v1, Section 3.4, p. 4.
-/

/-- `Y_j = {y_1, …, y_j}` for `0 ≤ j ≤ m`, with `Y_0 = ∅`.

**Formalization Note.** `y i` is the paper's `y_{i+1}`, so these are the `y i` with `i < j`. -/
def Yinit (m j : ℕ) : Set (Ground m) := {p | ∃ k : Fin m, k.val < j ∧ p = y k}

/-- `Y_{i:j} = {y_i, …, y_j}`, used for `i ≤ j`.

**Formalization Note.** The indices are elements of `Fin m`: `Yint i j` is the paper's `Y_{i+1:j+1}`. -/
def Yint {m : ℕ} (i j : Fin m) : Set (Ground m) := {p | ∃ k : Fin m, i ≤ k ∧ k ≤ j ∧ p = y k}

end UnboundedMinimaCG.Ground
