import Mathlib
import Definitions.Def_GrossmanInevitable_Intersection_Relation
import Definitions.Def_GrossmanInevitable_Intersection_Inevitable

namespace GrossmanInevitable.Intersection

/-- **Lemma 1.4** (printed p. 4 / PDF 6; restated with proof, printed p. 18 / PDF 20). Let `A`, `B`
be finite, `R ⊆ A × B × W` a relation and `f : A × B → {0, 1}` a decision problem such that every
input in `f⁻¹(1)` has an `R`-witness. Then the least `α ∈ ℕ` for which `R` is `α`-inevitable for
`f` (Definition 1.2) is `max_{∅ ≠ X × Y ⊆ f⁻¹(1)} D(R|X×Y)`, the maximum over an empty set being
`0` (`oneRectMax`). -/
theorem lemma_1_4 {A B W : Type} [Fintype A] [Fintype B] (R : A → B → W → Prop)
    (f : A → B → Bool) (hf : ∀ a b, f a b = true → ∃ w, R a b w) :
    IsLeast {α : ℕ | IsInevitableBool f R (α : ENNReal)} (oneRectMax f R) := by sorry

end GrossmanInevitable.Intersection

