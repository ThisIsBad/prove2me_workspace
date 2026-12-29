import Mathlib
import Definitions.Def_SunflowerFourThree_Families

set_option autoImplicit false

namespace SunflowerFourThree

/-!
# The triple families P, P9, P8, Q8, R, the class R16, and transversals

O. Babanskyy, *An upper bound for three-sunflower-free families of four-element sets*, Hexagon,
hexagon:2611.00552v1, Section 3.2 (p. 3), Section 4 (p. 5), Section 5 (p. 6) and Lemma 5.2 (p. 8).

**Formalization Note.**
* "Up to relabelling" means the image of the model under an injection of its labels into the ground
  type. For `Q8` and `R` the points are quantified directly, with every distinctness condition.
* `P8` is `P` with any two distinct blocks deleted. There are two isomorphism types, according to
  whether the deleted blocks share one point or two.
* `IsR16` is the condition of p. 6 (sixteen triples, no three-sunflower, every member disjoint from at
  most seven members). It is not the explicit family `rFamily`; Theorem 5.1 connects the two.
* The points of a transversal may lie outside the support of the family.
-/

open Finset

/-- The ten triples `P = {012, 015, 023, 034, 045, 124, 134, 135, 235, 245}` (p. 3). -/
def pFamily : Finset (Finset (Fin 6)) :=
  {{0, 1, 2}, {0, 1, 5}, {0, 2, 3}, {0, 3, 4}, {0, 4, 5},
    {1, 2, 4}, {1, 3, 4}, {1, 3, 5}, {2, 3, 5}, {2, 4, 5}}

variable {α : Type*} [DecidableEq α]

/-- The image of a family under an injective relabelling of its points. -/
def relabel {β : Type*} (f : β ↪ α) (F : Finset (Finset β)) : Finset (Finset α) :=
  F.image fun A => A.map f

/-- `L` is `P` up to relabelling. -/
def IsP (L : Finset (Finset α)) : Prop :=
  ∃ f : Fin 6 ↪ α, L = relabel f pFamily

/-- `L` is a `P9`: `P` with one block deleted, up to relabelling (p. 3). -/
def IsP9 (L : Finset (Finset α)) : Prop :=
  ∃ f : Fin 6 ↪ α, ∃ T ∈ pFamily, L = relabel f (pFamily.erase T)

/-- `L` is a `P8`: `P` with two distinct blocks deleted, up to relabelling (p. 3). -/
def IsP8 (L : Finset (Finset α)) : Prop :=
  ∃ f : Fin 6 ↪ α, ∃ T ∈ pFamily, ∃ U ∈ pFamily, T ≠ U ∧
    L = relabel f ((pFamily.erase T).erase U)

/-- `Q(h, k; T; a, b)` (p. 3): the triples `{h} ∪ S` and `{k} ∪ S` for the two-element subsets `S` of
`T`, together with `{h, k, a}` and `{h, k, b}`. -/
def qFamily (h k : α) (T : Finset α) (a b : α) : Finset (Finset α) :=
  (T.powersetCard 2).image (fun S => insert h S) ∪
    (T.powersetCard 2).image (fun S => insert k S) ∪ {{h, k, a}, {h, k, b}}

/-- `L` is a `Q8`: `Q(h, k; T; a, b)` on seven distinct points `h, k, a, b` and the three points of
`T` (p. 3). -/
def IsQ8 (L : Finset (Finset α)) : Prop :=
  ∃ (h k a b : α) (T : Finset α), T.card = 3 ∧ [h, k, a, b].Nodup ∧
    h ∉ T ∧ k ∉ T ∧ a ∉ T ∧ b ∉ T ∧ L = qFamily h k T a b

/-- The explicit family `R` of Theorem 5.1 (p. 6), with hubs `u, v, a, b` and triads `D, E`: the
triples `{i} ∪ P` for `i ∈ {u, v}` and two-element `P ⊆ D`, the three-element subsets of
`{u, v, a, b}`, and the triples `{i} ∪ Q` for `i ∈ {a, b}` and two-element `Q ⊆ E`. -/
def rFamily (u v a b : α) (D E : Finset α) : Finset (Finset α) :=
  (({u, v} : Finset α) ×ˢ D.powersetCard 2).image (fun p => insert p.1 p.2) ∪
    ({u, v, a, b} : Finset α).powersetCard 3 ∪
    (({a, b} : Finset α) ×ˢ E.powersetCard 2).image (fun p => insert p.1 p.2)

/-- The conditions on the points of `R` (p. 6): four distinct hubs and two disjoint three-element
sets, both disjoint from the hubs. -/
def IsRConfig (u v a b : α) (D E : Finset α) : Prop :=
  [u, v, a, b].Nodup ∧ D.card = 3 ∧ E.card = 3 ∧ Disjoint D E ∧
    Disjoint D {u, v, a, b} ∧ Disjoint E {u, v, a, b}

/-- An `R16` (p. 6): a three-uniform family with no three-sunflower, with exactly sixteen members,
in which every member is disjoint from at most seven members (`ρ(L) ≤ 7`). -/
def IsR16 (L : Finset (Finset α)) : Prop :=
  IsSF 3 L ∧ L.card = 16 ∧ ∀ T ∈ L, (disjointPart L T).card ≤ 7

/-- An `I_j` (Lemma 5.2, p. 8): an intersecting three-uniform family with no three-sunflower and
exactly `j` members. -/
def IsI (j : ℕ) (L : Finset (Finset α)) : Prop :=
  IsSF 3 L ∧ IsIntersecting L ∧ L.card = j

/-- `L = L₁ ⊔ L₂` on disjoint supports (Lemma 5.2, p. 8). -/
def IsDisjointUnion (L L₁ L₂ : Finset (Finset α)) : Prop :=
  L = L₁ ∪ L₂ ∧ Disjoint (support L₁) (support L₂)

/-- A complete transversal (p. 5): a four-point set that meets every member. -/
def IsCompleteTransversal (L : Finset (Finset α)) (S : Finset α) : Prop :=
  S.card = 4 ∧ ∀ T ∈ L, (S ∩ T).Nonempty

/-- A near-transversal relative to `A` (p. 5): a four-point set disjoint from `A` that meets every
other member. -/
def IsNearTransversal (L : Finset (Finset α)) (A S : Finset α) : Prop :=
  S.card = 4 ∧ Disjoint S A ∧ ∀ T ∈ L, T ≠ A → (S ∩ T).Nonempty

end SunflowerFourThree
