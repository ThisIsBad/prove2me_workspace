import Mathlib
import Definitions.Def_SunflowerFourThree_Families
import Definitions.Def_SunflowerFourThree_TripleModels

set_option autoImplicit false

namespace SunflowerFourThree

open Finset

/-- **Proposition 3.2** (p. 3). (Intersecting triple classification) An intersecting three-uniform three-sunflower-free family has at
most ten members. At ten it is `P`; at nine it is `P9`; at eight it is `P8` or `Q8`, up to relabelling.

O. Babanskyy, *An upper bound for three-sunflower-free families of four-element sets*, Hexagon,
hexagon:2611.00552v1, Proposition 3.2, p. 3.

**Formalization Note.** `P9` is `P` with any one block deleted and `P8` is `P` with any two distinct blocks deleted. -/
theorem proposition_3_2 {α : Type*} [DecidableEq α] (L : Finset (Finset α))
    (hL : IsSF 3 L) (hint : IsIntersecting L) :
    L.card ≤ 10 ∧ (L.card = 10 → IsP L) ∧ (L.card = 9 → IsP9 L) ∧
      (L.card = 8 → IsP8 L ∨ IsQ8 L) := by sorry

end SunflowerFourThree

