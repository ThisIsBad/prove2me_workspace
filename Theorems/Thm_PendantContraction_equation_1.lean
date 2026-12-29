import Mathlib
import Definitions.Def_PendantContraction_SubtreeOrder
import Definitions.Def_PendantContraction_Construction

set_option autoImplicit false

namespace PendantContraction

/-- **Equation (1)** (Alexander M. Kramer, *Contracting a pendant edge can increase the mean
subtree order*, hexagon:2611.00151v2, Equation (1), p. 2). The subtrees of `G_t` are the subtrees of
`H_t`, the single vertex `w`, and the subtrees of `H_t` containing `v` extended by the edge `vw`. Hence
`N(G_t) = N_t + A_t + 1` and `R(G_t) = R_t + B_t + A_t + 1`, where `N_t = N(H_t)`, `R_t = R(H_t)`, and `A_t`
and `B_t` are the number and the total order of the subtrees of `H_t` containing `v`.

**Formalization Note.** A subtree of `H_t` is seen in `G_t` through the inclusion `H_t → G_t`
(`Subgraph.map`). Extending by the edge `vw` is the union with the subgraph consisting of `v`, `w` and the
edge `vw`. -/
theorem equation_1 (t : ℕ+) (hvw : (G t).Adj (vG t) (wG t)) :
    {T : (G t).Subgraph | IsSubtree T} =
      (fun T : (H t).Subgraph => T.map (inclusion t)) '' {T | IsSubtree T} ∪
      {(G t).singletonSubgraph (wG t)} ∪
      (fun T : (H t).Subgraph => T.map (inclusion t) ⊔ (G t).subgraphOfAdj hvw) ''
        {T | IsSubtree T ∧ vH t ∈ T.verts} ∧
    numSubtrees (G t) = numSubtrees (H t) + numSubtreesContaining (H t) {vH t} + 1 ∧
    totalOrder (G t) =
      totalOrder (H t) + totalOrderContaining (H t) {vH t} + numSubtreesContaining (H t) {vH t} + 1 := by sorry

end PendantContraction

