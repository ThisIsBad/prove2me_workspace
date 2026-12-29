import Mathlib
import Definitions.Def_PretorsionImageClosed_ConvexGeometry_Basic
import Definitions.Def_UnboundedMinimaCG_ConvexGeometry
import Definitions.Def_UnboundedMinimaCG_ConvexDimension

set_option autoImplicit false

namespace UnboundedMinimaCG

/-- **Corollary 2.** There is no bound, as a function of convex dimension alone, on the number of minimal
elements in the complement of a maximal proper sublattice of a finite atomistic convex geometry. This already
occurs at convex dimension three.

Miah, *Maximal Sublattices of Convex Geometries with Unbounded Complement Minima*,
hexagon:2610.00541v1, Corollary 2, p. 6.

**Formalization Note.** First clause: no `F : ℕ → ℕ` satisfies `|Min(L \ S)| ≤ F(k)` for all finite atomistic
convex geometries `cl`, all `k` that are the convex dimension of `cl`, and all maximal proper sublattices `S` of
the lattice `L` of closed sets. Second clause: in convex dimension three the numbers `|Min(L \ S)|` exceed
every natural number `N`. Ground sets range over the finite types in `Type`, which covers every finite set up to
relabelling; their finiteness is a hypothesis of its own, since `IsConvexGeometry` does not include it. `IsCoatom S` says that `S` is a maximal proper sublattice. -/
theorem corollary_2 :
    (¬ ∃ F : ℕ → ℕ, ∀ (E : Type) [Finite E] (cl : ClosureOperator (Set E)) (k : ℕ),
      PretorsionImageClosed.SetClosure.IsConvexGeometry cl → IsAtomistic cl.Closeds → HasConvexDimension cl k →
      ∀ S : Sublattice cl.Closeds, IsCoatom S →
        {X : cl.Closeds | Minimal (· ∉ S) X}.ncard ≤ F k) ∧
    (∀ N : ℕ, ∃ (E : Type) (_ : Finite E) (cl : ClosureOperator (Set E)),
      PretorsionImageClosed.SetClosure.IsConvexGeometry cl ∧ IsAtomistic cl.Closeds ∧ HasConvexDimension cl 3 ∧
      ∃ S : Sublattice cl.Closeds, IsCoatom S ∧
        N < {X : cl.Closeds | Minimal (· ∉ S) X}.ncard) := by sorry

end UnboundedMinimaCG

