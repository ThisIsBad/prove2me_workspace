module
public import Mathlib.Data.Set.Finite.Powerset
public import Mathlib.Order.Closure
public import Mathlib.Order.Preorder.Finite
set_option autoImplicit true
@[expose] public section
@[expose] public section
open Set
namespace PretorsionImageClosed
abbrev SetClosure (E : Type*) := ClosureOperator (Set E)
namespace SetClosure
variable {E : Type*} (c : SetClosure E)
def IsFinitary : Prop :=
  ∀ ⦃X : Set E⦄ ⦃x : E⦄, x ∈ c X →
    ∃ Y : Set E, Y.Finite ∧ Y ⊆ X ∧ x ∈ c Y
def IsAntiExchange : Prop :=
  ∀ ⦃C : Set E⦄ ⦃x y : E⦄, c.IsClosed C → x ∉ C → y ∉ C → x ≠ y →
    x ∈ c (insert y C) → y ∉ c (insert x C)
def IsConvexGeometry : Prop :=
  c.IsClosed ∅ ∧ c.IsAntiExchange
def extremePoints (C : Set E) : Set E :=
  {x | x ∈ C ∧ x ∉ c (C \ {x})}
variable {c}
end SetClosure
end PretorsionImageClosed
