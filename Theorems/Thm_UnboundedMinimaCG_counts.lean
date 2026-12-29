import Mathlib
import Definitions.Def_UnboundedMinimaCG_ConvexGeometry
import Definitions.Def_UnboundedMinimaCG_ConvexDimension
import Definitions.Def_UnboundedMinimaCG_Family
import Definitions.Def_UnboundedMinimaCG_YIntervals

set_option autoImplicit false

namespace UnboundedMinimaCG

open Ground

/-- **Counts by membership of `d`.** There are `m(m+1)/2` nonempty `Y`-intervals, and

`#{X ∈ L_r : d ∉ X} = (1 + m(m+1)/2 + 3(m+1)) + 3 + (m+3) = (m+4)(m+5)/2`,

`#{X ∈ L_r : d ∈ X} = (1 + m(m+1)/2 + 2(m+1)) + (m+1) + 1 + 1 = (m+3)(m+4)/2`.

Miah, *Maximal Sublattices of Convex Geometries with Unbounded Complement Minima*,
hexagon:2610.00541v1, Section 3.4, p. 5.

**Formalization Note.** `m = r - 2 ≥ 1`. All natural-number divisions are exact. -/
theorem counts (m : ℕ) (hm : 1 ≤ m) :
    {I : Set (Ground m) | ∃ i j : Fin m, i ≤ j ∧ I = Yint i j}.ncard = m * (m + 1) / 2 ∧
    ({X | X ∈ L m ∧ d ∉ X}.ncard = (1 + m * (m + 1) / 2 + 3 * (m + 1)) + 3 + (m + 3) ∧
      {X | X ∈ L m ∧ d ∉ X}.ncard = (m + 4) * (m + 5) / 2) ∧
    ({X | X ∈ L m ∧ d ∈ X}.ncard = (1 + m * (m + 1) / 2 + 2 * (m + 1)) + (m + 1) + 1 + 1 ∧
      {X | X ∈ L m ∧ d ∈ X}.ncard = (m + 3) * (m + 4) / 2) := by sorry

end UnboundedMinimaCG

