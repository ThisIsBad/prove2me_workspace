import Mathlib

namespace RepGQML

/-- A representation `ρ` on an inner product space is **unitary** when every `ρ g` preserves the
inner product (Ragone et al., *Representation Theory for Geometric Quantum Machine Learning*, arXiv:2210.07980v2, Definition 15, p.23: `R†_g R_g = 1` for all `g`).

**Formalization Note** Since `ρ` is a homomorphism from a group, each `ρ g` is invertible, so
preserving the inner product is exactly `R†_g R_g = 1`. Def 6 (p.9) allows real or complex `V`, hence
`RCLike`. Def 15 speaks of a Lie group; the predicate is stated for any group. -/
def IsUnitaryRep {𝕜 G V : Type*} [RCLike 𝕜] [Group G] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    (ρ : Representation 𝕜 G V) : Prop :=
  ∀ (g : G) (x y : V), inner 𝕜 (ρ g x) (ρ g y) = inner 𝕜 x y

end RepGQML
