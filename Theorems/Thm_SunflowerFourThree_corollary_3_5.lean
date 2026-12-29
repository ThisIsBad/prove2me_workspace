import Mathlib
import Definitions.Def_SunflowerFourThree_Families

set_option autoImplicit false

namespace SunflowerFourThree

open Finset

/-- **Corollary 3.5** (p. 5). The maximum size of a simple three-uniform family without a three-sunflower is 20. Therefore in a
four-uniform such family `d(x) ≤ 20`, `d(x,y) ≤ 6` and `d(x,y,z) ≤ 2`.

O. Babanskyy, *An upper bound for three-sunflower-free families of four-element sets*, Hexagon,
hexagon:2611.00552v1, Corollary 3.5, p. 5.

**Formalization Note.** The maximum is exact: 20 is attained and is an upper bound over every ground set (`IsGreatest`).
The points in `d(x,y)` and `d(x,y,z)` are distinct, as in the paper, where these count members through
a pair and through a triple of points. -/
theorem corollary_3_5 :
    IsGreatest (familySizes 3) 20 ∧
    ∀ (α : Type*) [DecidableEq α] (F : Finset (Finset α)), IsSF 4 F →
      (∀ x, degree F x ≤ 20) ∧
      (∀ x y, x ≠ y → codegree F x y ≤ 6) ∧
      (∀ x y z, x ≠ y → x ≠ z → y ≠ z → tripleDegree F x y z ≤ 2) := by sorry

end SunflowerFourThree

