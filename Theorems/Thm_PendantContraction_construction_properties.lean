import Mathlib
import Definitions.Def_GenTuranHard_Supplement_contractEdge
import Definitions.Def_PendantContraction_SubtreeOrder
import Definitions.Def_PendantContraction_Construction
import Definitions.Def_PendantContraction_Conjecture

set_option autoImplicit false

namespace PendantContraction

open GenTuranHard.Supplement (contractEdge)

/-- **Properties of `H_t` and `G_t`** (Alexander M. Kramer, *Contracting a pendant edge can increase the mean
subtree order*, hexagon:2611.00151v2, Section 1, p. 1). "Both graphs are unicyclic with
maximum degree 3, G_t has order n = 10t + 1, and G_t/vw = H_t because w is a leaf."

**Formalization Note.** `t : ℕ+` is the paper's integer `t ≥ 1`. "`w` is a leaf" is the clause that `v`
is the only neighbour of `w`. `G_t/vw` keeps `v` and removes `w`; its vertices are the vertices of `G_t`
other than `w`, so "`G_t/vw = H_t`" is the graph isomorphism that sends each vertex `x` of `H_t`, seen in
`G_t`, to `x` itself. The maximum degree is Mathlib's `maxDegree`, for any decision procedure for
adjacency. -/
theorem construction_properties (t : ℕ+) [DecidableRel (H t).Adj] [DecidableRel (G t).Adj] :
    IsUnicyclic (H t) ∧ IsUnicyclic (G t) ∧
    (H t).maxDegree = 3 ∧ (G t).maxDegree = 3 ∧
    Nat.card (GVertex t) = 10 * (t : ℕ) + 1 ∧
    (G t).neighborSet (wG t) = {vG t} ∧
    ∃ φ : contractEdge (G t) (vG t) (wG t) ≃g H t,
      ∀ x : HVertex t, φ ⟨some x, Option.some_ne_none x⟩ = x := by sorry

end PendantContraction

