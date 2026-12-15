import Mathlib

namespace RepGQML

/-- A linear map `φ : V → W` is **equivariant** between representations `ρ` and `σ` of `G` when
`φ ∘ ρ_g = σ_g ∘ φ` for all `g ∈ G` (Ragone et al., *Representation Theory for Geometric Quantum Machine Learning*, arXiv:2210.07980v2, Definition 16, p.24). -/
def IsEquivariant {k G V W : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (ρ : Representation k G V) (σ : Representation k G W)
    (φ : V →ₗ[k] W) : Prop :=
  ∀ g : G, φ ∘ₗ ρ g = σ g ∘ₗ φ

end RepGQML
