import Mathlib
import Definitions.Def_MinrankTW_relJoin
import Definitions.Def_MinrankTW_RelTriple

namespace MinrankTW

/-- **Eqs. (16)–(18)** (Linear measurements), Perles–Weinstein, *Efficient Algorithms for Minrank and Index Coding for Low-Treewidth Graphs*, STOC 2027 submission manuscript (sha256 32a91384…c57991), §4.1, pp.12–13.
1. (16) Every linear relation `R ≤ F^a ⊕ F^c` has a triple `(D, L, β)`: `D = dom R`,
   `L = {λ : λy = 0 on R(0)}`, and `β(x, λ) = λy` for `(x, y) ∈ R` is a well-defined bilinear
   form on `D × L`.
2. (17) `R = {(x, y) : x ∈ D, λy = β(x, λ) for all λ ∈ L}`.
3. Every triple `(D, L, β)` is the triple of the relation (17) it defines, so (16) represents
   linear relations bijectively by triples.
4. (18) `(D₁, L₁, β₁) ⊞ (D₂, L₂, β₂) = (D₁ ∩ D₂, L₁ ∩ L₂, β₁ + β₂)`, both forms restricted to
   the common spaces.

**Formalization Note** Row vectors are `γ → F` acting by `dotProduct`; `Represents R T` is
"`T` is the triple (16) of `R`" and `tripleToRel` is (17). -/
theorem eq_16_18 {F : Type} [Field F] [Fintype F] {α γ : Type} [Fintype α] [Fintype γ] :
    (∀ R : Submodule F ((α → F) × (γ → F)), ∃ T : RelTriple F α γ, Represents R T) ∧
    (∀ (R : Submodule F ((α → F) × (γ → F))) (T : RelTriple F α γ),
      Represents R T → tripleToRel T = R) ∧
    (∀ T : RelTriple F α γ, Represents (tripleToRel T) T) ∧
    Function.Bijective (tripleToRel : RelTriple F α γ → Submodule F ((α → F) × (γ → F))) ∧
    (∀ (R₁ R₂ : Submodule F ((α → F) × (γ → F))) (T₁ T₂ T : RelTriple F α γ),
      Represents R₁ T₁ → Represents R₂ T₂ → Represents (relJoin R₁ R₂) T →
      T.D = T₁.D ⊓ T₂.D ∧ T.L = T₁.L ⊓ T₂.L ∧
      ∀ (x : α → F) (l : γ → F) (hx : x ∈ T.D) (hx₁ : x ∈ T₁.D) (hx₂ : x ∈ T₂.D)
        (hl : l ∈ T.L) (hl₁ : l ∈ T₁.L) (hl₂ : l ∈ T₂.L),
        T.β ⟨x, hx⟩ ⟨l, hl⟩ = T₁.β ⟨x, hx₁⟩ ⟨l, hl₁⟩ + T₂.β ⟨x, hx₂⟩ ⟨l, hl₂⟩) := by sorry

end MinrankTW

