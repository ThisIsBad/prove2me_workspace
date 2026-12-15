import Mathlib

namespace MinrankTW

/-!
# Linear relations: domain, zero fibre, kernel part

Perles–Weinstein, *Efficient Algorithms for Minrank and Index Coding for Low-Treewidth Graphs*, STOC 2027 submission manuscript (sha256 32a91384…c57991), Definition 1, p.6: a **linear relation** between `F^a` and `F^c` is a subspace
`R ≤ F^a ⊕ F^c`; its elements are pairs `(x, y)`. §3.1, p.9: `dom R = {x : ∃ y, (x, y) ∈ R}`
and `R(0) = {y : (0, y) ∈ R}`; §2.1, p.7 (and Lemma 1, p.10): `K(R) = {x : (x, 0) ∈ R}`.

**Formalization Note** A linear relation is any `Submodule F ((α → F) × (γ → F))` for finite
index types `α` (the `x`-coordinates, `a = |α|`) and `γ` (the `y`-coordinates,
`c = |γ|`); no separate structure is introduced. The three spaces are the image under the first
projection, the preimage under `y ↦ (0, y)` and the preimage under `x ↦ (x, 0)`.
-/

variable {F : Type*} [Field F] {α γ : Type*}

/-- `dom R = {x : ∃ y, (x, y) ∈ R}` (p.9). -/
def relDom (R : Submodule F ((α → F) × (γ → F))) : Submodule F (α → F) :=
  R.map (LinearMap.fst F (α → F) (γ → F))

/-- `R(0) = {y : (0, y) ∈ R}` (p.9). -/
def relZero (R : Submodule F ((α → F) × (γ → F))) : Submodule F (γ → F) :=
  R.comap (LinearMap.inr F (α → F) (γ → F))

/-- `K(R) = {x : (x, 0) ∈ R}` (p.7, p.10). -/
def relKer (R : Submodule F ((α → F) × (γ → F))) : Submodule F (α → F) :=
  R.comap (LinearMap.inl F (α → F) (γ → F))

end MinrankTW
