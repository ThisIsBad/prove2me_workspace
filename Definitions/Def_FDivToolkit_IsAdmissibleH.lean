import Mathlib

open Filter

namespace FDivToolkit

/-- The class of generating functions `H` (Kruse, Schneider & Schweizer, SSRN 3680475
(Aug 25, 2020), §2.1, p.5): "Let `H : ℝ → ℝ` be a continuous, strictly increasing function such
that `lim_{y→∞} H(y) = ∞` and `H(0) = 0`." -/
structure IsAdmissibleH (H : ℝ → ℝ) : Prop where
  continuous : Continuous H
  strictMono : StrictMono H
  tendsto_atTop : Tendsto H atTop atTop
  map_zero : H 0 = 0

/-- The inverse `H⁻¹` of `H` (Kruse, Schneider & Schweizer, SSRN 3680475 (Aug 25, 2020),
Proposition 1, p.8).

**Formalization Note.** For an admissible `H`, the range of `H` is the open ray `(L, ∞)` with
`L = lim_{y→−∞} H(y)`. `Hinv H` is a genuine inverse on that range and an arbitrary value off it,
so it is only ever applied to points of the range: nonnegative points, or points tested by
`· ∈ Set.range H` as in `gwc`. -/
noncomputable def Hinv (H : ℝ → ℝ) : ℝ → ℝ :=
  Function.invFun H

end FDivToolkit
