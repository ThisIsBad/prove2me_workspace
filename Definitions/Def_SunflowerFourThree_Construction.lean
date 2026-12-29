import Mathlib
import Definitions.Def_SunflowerFourThree_Families

set_option autoImplicit false

namespace SunflowerFourThree

/-!
# The classical 27-member family D27

O. Babanskyy, *An upper bound for three-sunflower-free families of four-element sets*, Hexagon,
hexagon:2611.00552v1, Section 10 (p. 16).

**Formalization Note.** The three groups are arbitrary finite sets `U₁, U₂, U₃` of the ground type.
The paper's conditions (three points in each group, groups pairwise disjoint) are the separate
predicate `IsThreeGroups`.
-/

open Finset

variable {α : Type*} [DecidableEq α]

/-- The sets formed from a pair in `U` and a pair in `V`. -/
def pairPair (U V : Finset α) : Finset (Finset α) :=
  (U.powersetCard 2 ×ˢ V.powersetCard 2).image fun p => p.1 ∪ p.2

/-- `D27` on the groups `U₁, U₂, U₃` (p. 16): all quadruples formed from a pair in each of two
groups. -/
def d27 (U₁ U₂ U₃ : Finset α) : Finset (Finset α) :=
  pairPair U₁ U₂ ∪ pairPair U₁ U₃ ∪ pairPair U₂ U₃

/-- Nine points partitioned into three groups of three (p. 16). -/
def IsThreeGroups (U₁ U₂ U₃ : Finset α) : Prop :=
  U₁.card = 3 ∧ U₂.card = 3 ∧ U₃.card = 3 ∧
    Disjoint U₁ U₂ ∧ Disjoint U₁ U₃ ∧ Disjoint U₂ U₃

end SunflowerFourThree
