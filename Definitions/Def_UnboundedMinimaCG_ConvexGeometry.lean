import Mathlib
import Definitions.Def_PretorsionImageClosed_ConvexGeometry_Basic

set_option autoImplicit false

namespace UnboundedMinimaCG

/-!
# Convex geometries and the lattice of closed sets of a closure operator

Miah, *Maximal Sublattices of Convex Geometries with Unbounded Complement Minima*,
hexagon:2610.00541v1, Section 1, pp. 1-2.
-/

/-- The paper's wording of *convex geometry*: a closure operator `cl` on the subsets of a finite ground set `E`
with `cl ∅ = ∅` and the *anti-exchange property*: for every closed `A ⊆ E` and distinct `x, y ∉ A`,
`x ∈ cl (A ∪ {y})` implies `y ∉ cl (A ∪ {x})`.

hexagon:2610.00541v1, Section 1, p. 1.

**Formalization Note.** The predicate is the published
`PretorsionImageClosed.SetClosure.IsConvexGeometry`, on Mathlib's `ClosureOperator (Set E)` (monotone, extensive,
idempotent). It asks that `∅` be closed, which is `cl ∅ = ∅`, and anti-exchange. It does not ask that `E` be
finite; finiteness of the ground set is stated where the predicate is used. `insert y A` is `A ∪ {y}`. -/
theorem isConvexGeometry_iff {E : Type*} (cl : ClosureOperator (Set E)) :
    PretorsionImageClosed.SetClosure.IsConvexGeometry cl ↔
      cl ∅ = ∅ ∧ ∀ A : Set E, cl.IsClosed A → ∀ x y : E, x ≠ y → x ∉ A → y ∉ A →
        x ∈ cl (insert y A) → y ∉ cl (insert x A) :=
  ⟨fun h => ⟨h.1.closure_eq, fun _ hA _ _ hxy hx hy => h.2 hA hx hy hxy⟩,
    fun h => ⟨cl.isClosed_iff.2 h.1, fun _ _ _ hA hx hy hxy => h.2 _ hA _ _ hxy hx hy⟩⟩

section Lattice

variable {E : Type*} (cl : ClosureOperator (Set E))

/-- The *lattice of closed sets* of a closure operator, ordered by inclusion, with `A ⊓ B = A ∩ B` and
`A ⊔ B = cl (A ∪ B)` (not the union).

hexagon:2610.00541v1, Section 1, p. 2.

**Formalization Note.** The carrier is Mathlib's subtype `cl.Closeds` of closed sets, with its inclusion order. -/
instance closedsLattice : Lattice cl.Closeds :=
  { (inferInstance : PartialOrder cl.Closeds) with
    inf := fun A B => ⟨A.1 ∩ B.1, cl.isClosed_iff_closure_le.2 (Set.subset_inter
      ((cl.monotone Set.inter_subset_left).trans A.2.closure_eq.le)
      ((cl.monotone Set.inter_subset_right).trans B.2.closure_eq.le))⟩
    sup := fun A B => ⟨cl (A.1 ∪ B.1), cl.isClosed_closure _⟩
    inf_le_left := fun _ _ => Set.inter_subset_left
    inf_le_right := fun _ _ => Set.inter_subset_right
    le_inf := fun _ _ _ h₁ h₂ => Set.subset_inter h₁ h₂
    le_sup_left := fun _ _ => Set.subset_union_left.trans (cl.le_closure _)
    le_sup_right := fun _ _ => Set.subset_union_right.trans (cl.le_closure _)
    sup_le := fun _ _ C h₁ h₂ => C.2.closure_le_iff.2 (Set.union_subset h₁ h₂) }

/-- The least closed set is `cl ∅` (which is `∅` for a convex geometry), the greatest is `E`. -/
instance closedsBoundedOrder : BoundedOrder cl.Closeds where
  bot := ⟨cl ∅, cl.isClosed_closure _⟩
  bot_le A := A.2.closure_le_iff.2 (Set.empty_subset _)
  top := ⟨Set.univ, cl.isClosed_iff_closure_le.2 (Set.subset_univ _)⟩
  le_top _ := Set.subset_univ _

end Lattice

end UnboundedMinimaCG
