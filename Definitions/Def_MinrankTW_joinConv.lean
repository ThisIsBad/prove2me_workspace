import Mathlib
import Definitions.Def_MinrankTW_relJoin

namespace MinrankTW

/-- The **join convolution** of two tables on linear relations (Perles–Weinstein, *Efficient Algorithms for Minrank and Index Coding for Low-Treewidth Graphs*, STOC 2027 submission manuscript (sha256 32a91384…c57991), §2.3, p.8, Eq. (10), and
Lemma 2, p.13): `h(R) = ∑_{R₁ ⊞ R₂ = R} f(R₁) g(R₂)`.

**Formalization Note** Tables take values in any commutative semiring `A`. The sum is a
`finsum` over pairs of submodules; the space `(α → F) × (γ → F)` is finite for finite `F`,
`α`, `γ`, so there are finitely many linear relations and the `finsum` is the finite sum. -/
noncomputable def joinConv {F : Type*} [Field F] {α γ : Type*} {A : Type*} [CommSemiring A]
    (f g : Submodule F ((α → F) × (γ → F)) → A) (R : Submodule F ((α → F) × (γ → F))) : A :=
  ∑ᶠ (R₁ : Submodule F ((α → F) × (γ → F))) (R₂ : Submodule F ((α → F) × (γ → F)))
    (_ : relJoin R₁ R₂ = R), f R₁ * g R₂

end MinrankTW
