import Mathlib
import Definitions.Def_UnboundedMinimaCG_ConvexGeometry
import Definitions.Def_UnboundedMinimaCG_ConvexDimension
import Definitions.Def_UnboundedMinimaCG_Family

set_option autoImplicit false

namespace UnboundedMinimaCG

open Ground

/-- **The meet-irreducible sets (7) and their upper covers.** The sets
`P = {a, u, v}`, `Q = {f, v} ∪ Y`, `R = {d} ∪ Y` are pairwise incomparable closed sets. Their respective unique
upper covers in `L_r` are `P ∪ {d}`, `Q ∪ {u}`, `R ∪ {u}`, every strictly larger closed set contains the indicated
extension, and the three sets are meet-irreducible.

Miah, *Maximal Sublattices of Convex Geometries with Unbounded Complement Minima*,
hexagon:2610.00541v1, Section 3.1, display (7), p. 3.

**Formalization Note.** `m = r - 2 ≥ 1`. `P ⋖ Z` is the covering relation of the lattice of closed sets.
`InfIrred` is Mathlib's meet-irreducibility: not the greatest element, and not the meet of two other elements. -/
theorem meet_irreducibles (m : ℕ) (hm : 1 ≤ m) :
    ∃ P Q R : (closure m).Closeds,
      P.1 = {a, u, v} ∧ Q.1 = {f, v} ∪ Y m ∧ R.1 = {d} ∪ Y m ∧
      (¬ P ≤ Q ∧ ¬ Q ≤ P ∧ ¬ P ≤ R ∧ ¬ R ≤ P ∧ ¬ Q ≤ R ∧ ¬ R ≤ Q) ∧
      (P.1 ∪ {d} ∈ L m ∧ (∀ Z, P ⋖ Z ↔ Z.1 = P.1 ∪ {d}) ∧ ∀ Z, P < Z → P.1 ∪ {d} ⊆ Z.1) ∧
      (Q.1 ∪ {u} ∈ L m ∧ (∀ Z, Q ⋖ Z ↔ Z.1 = Q.1 ∪ {u}) ∧ ∀ Z, Q < Z → Q.1 ∪ {u} ⊆ Z.1) ∧
      (R.1 ∪ {u} ∈ L m ∧ (∀ Z, R ⋖ Z ↔ Z.1 = R.1 ∪ {u}) ∧ ∀ Z, R < Z → R.1 ∪ {u} ⊆ Z.1) ∧
      InfIrred P ∧ InfIrred Q ∧ InfIrred R := by sorry

end UnboundedMinimaCG

