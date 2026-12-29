import Mathlib
import Definitions.Def_SunflowerFourThree_Families

set_option autoImplicit false

namespace SunflowerFourThree

open Finset

/-- **Lemma 3.4** (p. 4). (B4 separation) Let `A` belong to a sunflower-free triple family `L`. If at least eight members of `L`
are disjoint from `A`, its closed neighbourhood `N_L[A]` is intersecting and has at most ten members.

O. Babanskyy, *An upper bound for three-sunflower-free families of four-element sets*, Hexagon,
hexagon:2611.00552v1, Lemma 3.4, p. 4.

**Formalization Note.** The closed neighbourhood contains `A` itself. -/
theorem lemma_3_4 {α : Type*} [DecidableEq α] (L : Finset (Finset α)) (hL : IsSF 3 L)
    (A : Finset α) (hA : A ∈ L) (h8 : 8 ≤ (disjointPart L A).card) :
    IsIntersecting (closedNbhd L A) ∧ (closedNbhd L A).card ≤ 10 := by sorry

end SunflowerFourThree

