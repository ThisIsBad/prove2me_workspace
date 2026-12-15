import Mathlib
import Definitions.Def_BeyondGomoryHu_Units_Hierarchy

set_option autoImplicit false

namespace BeyondGomoryHu.Units

theorem lemma_3_4 {V : Type} [Fintype V] [DecidableEq V] (G : WGraph V) (hG : G.Connected) (μ : Finset V) (hμ : IsNode G μ) (hμ2 : 2 ≤ μ.card)
    {N : Type} [Fintype N] (K : Carcass V N) (hK : IsCarcass G μ K)
    (a b : N) (hab : a ≠ b) (x y : V) (hx : x ∈ K.terms a) (hy : y ∈ K.terms b) (u v : V)
    (hu : ∀ t ∈ μ, ¬ SameUnit G x y u t) (hv : ∀ t ∈ μ, ¬ SameUnit G x y v t) :
    SameUnit G x y u v ↔ SEquiv G μ u v := by sorry

end BeyondGomoryHu.Units

