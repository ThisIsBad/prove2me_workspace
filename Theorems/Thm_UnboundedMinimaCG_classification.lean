import Mathlib
import Definitions.Def_UnboundedMinimaCG_ConvexGeometry
import Definitions.Def_UnboundedMinimaCG_ConvexDimension
import Definitions.Def_UnboundedMinimaCG_Family
import Definitions.Def_UnboundedMinimaCG_YIntervals

set_option autoImplicit false

namespace UnboundedMinimaCG

open Ground

/-- **Classification of the closed sets.** With `Y_0 = ∅`, `Y_j = {y_1, …, y_j}` and `Y_{i:j} = {y_i, …, y_j}`, where `j`
ranges from `0` to `m` in `Y_j` and `1 ≤ i ≤ j ≤ m` in `Y_{i:j}`, the closed sets are the following.

Avoiding `d`:
* neither `a` nor `f`: `∅`, `Y_{i:j}`, `{u} ∪ Y_j`, `{v} ∪ Y_j`, `{u, v} ∪ Y_j`;
* `a`, not `f`: `{a}`, `{a, u}`, `{a, u, v}`;
* `f`, not `a`: `{f}`, `{f, v} ∪ Y_j`, `{f, u, v} ∪ Y`.

Containing `d`:
* neither `a` nor `f`: `{d}`, `{d} ∪ Y_{i:j}`, `{d, u} ∪ Y_j`, `{d, u, v} ∪ Y_j`;
* `a`, not `f`: `{a, d, u, v} ∪ Y_j`;
* `f`, not `a`: `E_r \ {a}`;
* both `a` and `f`: `E_r`.

Miah, *Maximal Sublattices of Convex Geometries with Unbounded Complement Minima*,
hexagon:2610.00541v1, Section 3.4, p. 4.

**Formalization Note.** `m = r - 2 ≥ 1`. One equivalence per row, so the list is exhaustive and every listed set is
closed. The fourth clause records that no closed set contains `a` and `f` but not `d`, which is the absence of such
a row in the paper's list. `Yint i j` is indexed from `0`. -/
theorem classification (m : ℕ) (hm : 1 ≤ m) (X : Set (Ground m)) :
    (X ∈ L m ∧ d ∉ X ∧ a ∉ X ∧ f ∉ X ↔
      X = ∅ ∨ (∃ i j : Fin m, i ≤ j ∧ X = Yint i j) ∨
        ∃ j ≤ m, X = {u} ∪ Yinit m j ∨ X = {v} ∪ Yinit m j ∨ X = {u, v} ∪ Yinit m j) ∧
    (X ∈ L m ∧ d ∉ X ∧ a ∈ X ∧ f ∉ X ↔ X = {a} ∨ X = {a, u} ∨ X = {a, u, v}) ∧
    (X ∈ L m ∧ d ∉ X ∧ a ∉ X ∧ f ∈ X ↔
      X = {f} ∨ (∃ j ≤ m, X = {f, v} ∪ Yinit m j) ∨ X = {f, u, v} ∪ Y m) ∧
    (¬ (X ∈ L m ∧ d ∉ X ∧ a ∈ X ∧ f ∈ X)) ∧
    (X ∈ L m ∧ d ∈ X ∧ a ∉ X ∧ f ∉ X ↔
      X = {d} ∨ (∃ i j : Fin m, i ≤ j ∧ X = {d} ∪ Yint i j) ∨
        ∃ j ≤ m, X = {d, u} ∪ Yinit m j ∨ X = {d, u, v} ∪ Yinit m j) ∧
    (X ∈ L m ∧ d ∈ X ∧ a ∈ X ∧ f ∉ X ↔ ∃ j ≤ m, X = {a, d, u, v} ∪ Yinit m j) ∧
    (X ∈ L m ∧ d ∈ X ∧ a ∉ X ∧ f ∈ X ↔ X = Set.univ \ {a}) ∧
    (X ∈ L m ∧ d ∈ X ∧ a ∈ X ∧ f ∈ X ↔ X = Set.univ) := by sorry

end UnboundedMinimaCG

