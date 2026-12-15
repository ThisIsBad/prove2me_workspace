import Mathlib
import Definitions.Def_RepGQML_IsEquivariant

namespace RepGQML

/-- Two representations are **equivalent** (isomorphic) when an invertible equivariant map exists
between them (Ragone et al., *Representation Theory for Geometric Quantum Machine Learning*, arXiv:2210.07980v2, Definition 16, p.24). -/
def AreEquivalent {k G V W : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (ρ : Representation k G V) (σ : Representation k G W) : Prop :=
  ∃ φ : V →ₗ[k] W, IsEquivariant ρ σ φ ∧ Function.Bijective φ

end RepGQML
