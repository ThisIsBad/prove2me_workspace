import Mathlib
import Definitions.Def_SunflowerFourThree_Families
import Definitions.Def_SunflowerFourThree_Construction

set_option autoImplicit false

namespace SunflowerFourThree

open Finset

/-- **Proposition 10.1** (p. 16). `D27` is intersecting and three-sunflower-free, with 27 members. Two copies on disjoint supports
give a three-sunflower-free family of size 54.

O. Babanskyy, *An upper bound for three-sunflower-free families of four-element sets*, Hexagon,
hexagon:2611.00552v1, Proposition 10.1, p. 16.

**Formalization Note.** The groups are arbitrary three-element sets of any ground type, so the statement covers every
labelled copy. The count 27 is the sentence that introduces `D27` just before the proposition. The two
copies have disjoint ground sets `U₁ ∪ U₂ ∪ U₃` and `V₁ ∪ V₂ ∪ V₃`. -/
theorem proposition_10_1 {α : Type*} [DecidableEq α] (U₁ U₂ U₃ : Finset α) (hU : IsThreeGroups U₁ U₂ U₃) :
    (d27 U₁ U₂ U₃).card = 27 ∧ IsIntersecting (d27 U₁ U₂ U₃) ∧ IsSF 4 (d27 U₁ U₂ U₃) ∧
    ∀ V₁ V₂ V₃ : Finset α, IsThreeGroups V₁ V₂ V₃ →
      Disjoint (U₁ ∪ U₂ ∪ U₃) (V₁ ∪ V₂ ∪ V₃) →
      IsSF 4 (d27 U₁ U₂ U₃ ∪ d27 V₁ V₂ V₃) ∧ (d27 U₁ U₂ U₃ ∪ d27 V₁ V₂ V₃).card = 54 := by sorry

end SunflowerFourThree

