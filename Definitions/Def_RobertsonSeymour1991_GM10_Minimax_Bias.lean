import Mathlib
import Definitions.Def_RobertsonSeymour1991_GM10_Minimax_BranchDecomposition

namespace RobertsonSeymour1991.GM10.Minimax

/-- p. 159: `κ` is a connectivity function on `E`: `κ(X) = κ(E − X)` and
`κ(X ∪ Y) + κ(X ∩ Y) ≤ κ(X) + κ(Y)` for all `X, Y ⊆ E`. Here `E − X` is `Xᶜ`. -/
def IsConnectivityFunction {E : Type} (κ : Set E → ℤ) : Prop :=
  (∀ X : Set E, κ X = κ Xᶜ) ∧ ∀ X Y : Set E, κ (X ∪ Y) + κ (X ∩ Y) ≤ κ X + κ Y

/-- p. 159: `ℬ` is a bias (for `κ`): a set of efficient sets (`κ(X) ≤ 0`) such that (i) every efficient
`X ⊆ E` has `X ∈ ℬ` or `E − X ∈ ℬ`, and (ii) `X ∪ Y ∪ Z ≠ E` for all `X, Y, Z ∈ ℬ`. -/
def IsBias {E : Type} (κ : Set E → ℤ) (ℬ : Set (Set E)) : Prop :=
  (∀ X ∈ ℬ, κ X ≤ 0) ∧
  (∀ X : Set E, κ X ≤ 0 → X ∈ ℬ ∨ Xᶜ ∈ ℬ) ∧
  (∀ X ∈ ℬ, ∀ Y ∈ ℬ, ∀ Z ∈ ℬ, X ∪ Y ∪ Z ≠ Set.univ)

/-- pp. 159–160: a tree-labelling `(T, α)` over `𝒜`. The ternary tree `T` is on `Fin n`; the incidence
`(u, e)` with `e = uw` is the ordered adjacent pair `(u, w)`, and `α u w` is `α(u, e)`. The values of `α`
on non-adjacent pairs are not used. -/
structure TreeLabelling {E : Type} (κ : Set E → ℤ) (𝒜 : Set (Set E)) (n : ℕ) where
  T : SimpleGraph (Fin n)
  ternary : IsTernaryTree T
  α : Fin n → Fin n → Set E
  /-- every label is efficient -/
  efficient : ∀ u w, T.Adj u w → κ (α u w) ≤ 0
  /-- (i): `α(u, e) = E − α(v, e)` for each edge `e` with ends `u, v` -/
  compl : ∀ u w, T.Adj u w → α u w = (α w u)ᶜ
  /-- (ii): at a leaf `v`, `α(v, e) = E` or `α(v, e) ∪ X = E` for some `X ∈ 𝒜` -/
  leaf : ∀ u w, T.Adj u w → (T.neighborSet u).ncard = 1 →
    α u w = Set.univ ∨ ∃ X ∈ 𝒜, α u w ∪ X = Set.univ
  /-- (iii): at a vertex of valency 3 with edges `e₁, e₂, e₃`, `α(v, e₁) ∪ α(v, e₂) ∪ α(v, e₃) = E` -/
  node : ∀ u w₁ w₂ w₃, T.Adj u w₁ → T.Adj u w₂ → T.Adj u w₃ → w₁ ≠ w₂ → w₁ ≠ w₃ → w₂ ≠ w₃ →
    α u w₁ ∪ α u w₂ ∪ α u w₃ = Set.univ

/-- p. 160: `(T, α)` is exact: every fork `{e₁, e₂}` (distinct edges with a common end `t`, the nub)
has `α(t, e₁) ∩ α(t, e₂) = ∅`. -/
def TreeLabelling.IsExact {E : Type} {κ : Set E → ℤ} {𝒜 : Set (Set E)} {n : ℕ}
    (L : TreeLabelling κ 𝒜 n) : Prop :=
  ∀ t w₁ w₂, L.T.Adj t w₁ → L.T.Adj t w₂ → w₁ ≠ w₂ → L.α t w₁ ∩ L.α t w₂ = ∅

end RobertsonSeymour1991.GM10.Minimax
