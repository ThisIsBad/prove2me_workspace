import Mathlib
import Definitions.Def_BeyondGomoryHu_Units_Hierarchy

set_option autoImplicit false

namespace BeyondGomoryHu.Units

theorem lemma_6_3 {V : Type} [Fintype V] [DecidableEq V] (G : WGraph V) (hG : G.Connected) (μ : Finset V) (hμ : IsNode G μ) (hμ2 : 2 ≤ μ.card)
    {N : Type} [Fintype N] (K : Carcass V N) (hK : IsCarcass G μ K) (c γ : N)
    (hf : IsTreeEdge K.H s(c, γ)) :
    ∃ σ : V → ℕ, (∀ v, 1 ≤ σ v ∧ σ v ≤ Fintype.card V) ∧ IsSigma G μ K c γ σ := by sorry

end BeyondGomoryHu.Units

