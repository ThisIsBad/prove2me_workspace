import Mathlib
import Definitions.Def_PretorsionImageClosed_ConvexGeometry_Basic
import Definitions.Def_UnboundedMinimaCG_ConvexGeometry
import Definitions.Def_UnboundedMinimaCG_ConvexDimension
import Definitions.Def_UnboundedMinimaCG_Family

set_option autoImplicit false

namespace UnboundedMinimaCG

open Ground

/-- **Theorem 1.** For every integer `r ≥ 3`, with `m = r - 2`:

1. `L_r` is the lattice of an atomistic convex geometry of convex dimension exactly three;
2. `M_r` is a maximal proper sublattice of `L_r`;
3. the minimal elements of the complement `C_r` are `{u}, {v}, {y_1}, …, {y_m}` and its maximal elements are
   `{a, u, v}` and `{f, u, v} ∪ Y`; in particular there are `r` of the former and `2` of the latter;
4. `|L_r| = (r+2)²`, `|M_r| = (r+1)(r+2)/2 + 3`, `|C_r| = r(r+5)/2`.

Miah, *Maximal Sublattices of Convex Geometries with Unbounded Complement Minima*,
hexagon:2610.00541v1, Theorem 1, p. 2.

**Formalization Note.** The family is indexed by `m`, with `m = r - 2` a hypothesis; `y i` is `y_{i+1}`.
Part (1): the closed sets of `closure m` are the members of `L m`, and `closure m` is a convex geometry.
Part (2): `S` is a sublattice of the lattice of closed sets (join `cl (A ∪ B)`) whose members are exactly the
sets in `M m`; `IsCoatom S` says that `S` is proper and no proper sublattice is strictly larger, that is,
adjoining any element outside `S` generates the whole lattice. Part (3): order is inclusion, inside `C m`.
Part (4): both natural-number divisions are exact. -/
theorem theorem_1 (r m : ℕ) (hr : 3 ≤ r) (hm : m = r - 2) :
    ((∀ X : Set (Ground m), (closure m).IsClosed X ↔ X ∈ L m) ∧
      PretorsionImageClosed.SetClosure.IsConvexGeometry (closure m) ∧ IsAtomistic (closure m).Closeds ∧
      HasConvexDimension (closure m) 3) ∧
    (∃ S : Sublattice (closure m).Closeds,
      Subtype.val '' (S : Set (closure m).Closeds) = M m ∧ IsCoatom S) ∧
    ({X | Minimal (· ∈ C m) X} = {{u}, {v}} ∪ Set.range (fun i : Fin m => {y i}) ∧
      {X | Maximal (· ∈ C m) X} = {{a, u, v}, {f, u, v} ∪ Y m} ∧
      {X | Minimal (· ∈ C m) X}.ncard = r ∧
      {X | Maximal (· ∈ C m) X}.ncard = 2) ∧
    ((L m).ncard = (r + 2) ^ 2 ∧
      (M m).ncard = (r + 1) * (r + 2) / 2 + 3 ∧
      (C m).ncard = r * (r + 5) / 2) := by sorry

end UnboundedMinimaCG

