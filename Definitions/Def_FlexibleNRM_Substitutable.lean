import Mathlib
import Definitions.Def_FlexibleNRM_Network

namespace FlexibleNRM

/-- The **substitutability property** `φ_jt(S) ≥ φ_jt(Q)` for all `S ⊆ Q ⊆ J`, `j ∈ S`, `t ∈ T`.

Zhu, Topaloglu, manuscript of November 16, 2022, §2, p.7.

**Formalization Note** This is the paper's form. The published
`PersonalizedAssortment.IB.Substitutable` is an insert form over a family of assortments and is not
used. -/
def Substitutable {n m r : ℕ} (N : Network n m r) : Prop :=
  ∀ t ∈ Finset.Icc 1 N.T, ∀ S Q : Finset (Fin n), S ⊆ Q → ∀ j ∈ S,
    (N.φ t).prob Q j ≤ (N.φ t).prob S j

end FlexibleNRM
