import Mathlib

set_option autoImplicit false

namespace SunflowerFourThree

/-!
# Three-sunflower-free families, degrees, neighbourhoods, links and exact traces

O. Babanskyy, *An upper bound for three-sunflower-free families of four-element sets*, Hexagon,
hexagon:2611.00552v1, Section 1 (p. 1), Section 2 (p. 2) and Section 4 (p. 5).

**Formalization Note.**
* A finite simple family is a `Finset (Finset α)`: a set occurs at most once. The ground type `α` is
  arbitrary, so no support cutoff is built in.
* The kernel of a sunflower may be empty, so three pairwise disjoint sets are a three-sunflower.
* `μ(F) ≥ c` is written `MuAtLeast F c`, "every member has at least `c` members in its closed
  neighbourhood", so no minimum of an empty set is taken.
* `degree`, `codegree`, `pointLink` always refer to the family passed to them, which is the whole
  ambient family in every statement.
-/

open Finset

variable {α : Type*} [DecidableEq α]

/-- Three distinct sets whose pairwise intersections are equal (p. 1). The common intersection, the
kernel, may be empty. -/
def IsThreeSunflower (A B C : Finset α) : Prop :=
  A ≠ B ∧ A ≠ C ∧ B ≠ C ∧ A ∩ B = A ∩ C ∧ A ∩ C = B ∩ C

/-- `SFr` (p. 2): a finite simple `r`-uniform family with no three-sunflower. -/
def IsSF (r : ℕ) (F : Finset (Finset α)) : Prop :=
  (∀ A ∈ F, A.card = r) ∧ ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, ¬ IsThreeSunflower A B C

/-- Any two members of the family meet. -/
def IsIntersecting (F : Finset (Finset α)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty

/-- The support: the points that occur in some member (p. 2). -/
def support (F : Finset (Finset α)) : Finset α := F.biUnion id

/-- The degree `d(x)`: the number of members containing `x` (p. 2). -/
def degree (F : Finset (Finset α)) (x : α) : ℕ := (F.filter fun A => x ∈ A).card

/-- The codegree `d(x, y)`: the number of members containing both points (p. 2). -/
def codegree (F : Finset (Finset α)) (x y : α) : ℕ := (F.filter fun A => x ∈ A ∧ y ∈ A).card

/-- `d(x, y, z)`: the number of members containing all three points (Corollary 3.5, p. 5). -/
def tripleDegree (F : Finset (Finset α)) (x y z : α) : ℕ :=
  (F.filter fun A => x ∈ A ∧ y ∈ A ∧ z ∈ A).card

/-- The closed neighbourhood `N_F[R] = {A ∈ F : A ∩ R ≠ ∅}` (p. 2). It contains `R` itself when
`R ∈ F` is nonempty. -/
def closedNbhd (F : Finset (Finset α)) (R : Finset α) : Finset (Finset α) :=
  F.filter fun A => (A ∩ R).Nonempty

/-- The disjoint part `D_F(R) = {A ∈ F : A ∩ R = ∅}` (p. 2). -/
def disjointPart (F : Finset (Finset α)) (R : Finset α) : Finset (Finset α) :=
  F.filter fun A => A ∩ R = ∅

/-- `μ(F) ≥ c`, where `μ(F)` is the minimum of `|N_F[R]|` over the members `R` of `F` (p. 2). -/
def MuAtLeast (F : Finset (Finset α)) (c : ℕ) : Prop :=
  ∀ R ∈ F, c ≤ (closedNbhd F R).card

/-- The complete point-link `L_x = {A \ {x} : A ∈ F, x ∈ A}` (p. 2). -/
def pointLink (F : Finset (Finset α)) (x : α) : Finset (Finset α) :=
  (F.filter fun A => x ∈ A).image fun A => A.erase x

/-- The exact singleton count `s_x` at the member `R` (p. 5): the number of members `A` with
`A ∩ R = {x}`. -/
def singletonCount (F : Finset (Finset α)) (R : Finset α) (x : α) : ℕ :=
  (F.filter fun A => A ∩ R = {x}).card

/-- The cardinalities of finite simple `r`-uniform families with no three-sunflower, over every
ground set. -/
def familySizes (r : ℕ) : Set ℕ :=
  {n | ∃ (β : Type) (_ : DecidableEq β) (F : Finset (Finset β)), IsSF r F ∧ F.card = n}

/-- `M(r, 3)`, the largest size of a finite simple `r`-uniform family with no three-sunflower; the
paper's `M(4, 3)` (p. 1) is `maxSize 4`. The set is nonempty (it contains `0`) and bounded by the
Erdős–Rado theorem, so the supremum is a maximum. -/
noncomputable def maxSize (r : ℕ) : ℕ := sSup (familySizes r)

end SunflowerFourThree
