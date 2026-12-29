import Mathlib
import Definitions.Def_GenTuranHard_Supplement_contractEdge
import Definitions.Def_PendantContraction_SubtreeOrder
import Definitions.Def_PendantContraction_Conjecture

set_option autoImplicit false

namespace PendantContraction

open GenTuranHard.Supplement (contractEdge)

/-- **Disproof of the Cambie–Jooken–Wagner conjecture** (Alexander M. Kramer, *Contracting a pendant edge can increase the mean
subtree order*, hexagon:2611.00151v2, Section 1 and abstract, p. 1).
"We show that the conjecture fails even for pendant edges of unicyclic graphs with maximum degree 3." There
are a finite connected unicyclic graph of maximum degree 3 and a pendant edge `vw` of it, `w` being the leaf,
whose contraction increases the mean subtree order: `μ(G) < μ(G/vw)`. In particular
`μ(G) − μ(G/vw) ≥ 1/3` fails, and the conjecture is false.

**Formalization Note.** The conjecture is stated for every edge of every finite connected graph, together with
its equality clause. The second clause refutes its inequality, not only the equality clause. `w` is a leaf:
its only neighbour is `v`. `IsUnicyclic` includes connectedness. The strict increase is the abstract's claim
("contracting a pendant edge increases the mean subtree order"). -/
theorem conjecture_fails :
    ¬ CambieJookenWagnerConjecture ∧
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj) (v w : V),
      IsUnicyclic G ∧ G.maxDegree = 3 ∧ G.neighborSet w = {v} ∧
      meanOrder G - meanOrder (contractEdge G v w) < 1 / 3 ∧
      meanOrder G < meanOrder (contractEdge G v w) := by sorry

end PendantContraction

