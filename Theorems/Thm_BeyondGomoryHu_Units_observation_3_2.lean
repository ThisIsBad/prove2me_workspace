import Mathlib
import Definitions.Def_BeyondGomoryHu_Units_Hierarchy

set_option autoImplicit false

namespace BeyondGomoryHu.Units

theorem observation_3_2 {V : Type} [Fintype V] [DecidableEq V] (G : WGraph V) (hG : G.Connected) (μ : Finset V) (hμ : IsNode G μ) (hμ2 : 2 ≤ μ.card)
    {N : Type} [Fintype N] (K : Carcass V N) (hK : IsCarcass G μ K)
    (a b : N) (hab : a ≠ b) (x y : V) (hx : x ∈ K.terms a) (hy : y ∈ K.terms b) (T : Set N) (hT : IsABComp K a b T) :
    SameUnitSets G x y (compTerms K T) (compTerms K T) ∧
      ∀ T', IsABComp K a b T' → T' ≠ T →
        ∀ s ∈ compTerms K T, ∀ t ∈ compTerms K T', ¬ SameUnit G x y s t := by sorry

end BeyondGomoryHu.Units

