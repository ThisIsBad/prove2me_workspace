import Mathlib
import Definitions.Def_PendantContraction_SubtreeOrder
import Definitions.Def_PendantContraction_Construction
import Definitions.Def_PendantContraction_CyclePaths

set_option autoImplicit false

namespace PendantContraction

/-- **Lemma 2.1** (Alexander M. Kramer, *Contracting a pendant edge can increase the mean
subtree order*, hexagon:2611.00151v2, Lemma 2.1, p. 1). Let `M` be a set of `j ≥ 1` vertices of the
cycle `C_m`, and let `d_1, …, d_j` be the numbers of edges on the arcs of `C_m` between consecutive
vertices of `M`. The subtrees of `C_m` are its paths, and there are `m` distinct spanning paths. The
number `Q` and the total order `S` of the subtrees of `C_m` containing `M` are
`Q = m + ∑ C(d_i, 2)` and `S = m Q − ∑ C(d_i + 1, 3)`. For `M = ∅`, `Q = m²` and `S = m²(m + 1)/2`.

**Formalization Note.** `C_m` is `SimpleGraph.cycleGraph m` on `Fin m`; graphs are simple, so `m ≥ 3`. The
sums run over the arcs, indexed by their starting vertices `a ∈ M`, with `d = arcLength M a` (equal to `m`
if `M = {a}`). The identities for `S` are stated in `ℚ`, so the subtraction and the division are exact. -/
theorem lemma_2_1 (m : ℕ) (hm : 3 ≤ m) :
    (∀ T : (SimpleGraph.cycleGraph m).Subgraph, IsSubtree T ↔ IsPathSubgraph T) ∧
    {T : (SimpleGraph.cycleGraph m).Subgraph | IsPathSubgraph T ∧ T.verts = Set.univ}.ncard = m ∧
    (∀ M : Finset (Fin m), M.Nonempty →
      numSubtreesContaining (SimpleGraph.cycleGraph m) (M : Set (Fin m)) =
        m + ∑ a ∈ M, (arcLength M a).choose 2 ∧
      (totalOrderContaining (SimpleGraph.cycleGraph m) (M : Set (Fin m)) : ℚ) =
        (m : ℚ) * (numSubtreesContaining (SimpleGraph.cycleGraph m) (M : Set (Fin m)) : ℚ) -
          ∑ a ∈ M, ((arcLength M a + 1).choose 3 : ℚ)) ∧
    numSubtreesContaining (SimpleGraph.cycleGraph m) (∅ : Set (Fin m)) = m ^ 2 ∧
    (totalOrderContaining (SimpleGraph.cycleGraph m) (∅ : Set (Fin m)) : ℚ) =
      (m : ℚ) ^ 2 * ((m : ℚ) + 1) / 2 := by sorry

end PendantContraction

