import Mathlib
import Definitions.Def_PendantContraction_SubtreeOrder
import Definitions.Def_PendantContraction_Construction
import Definitions.Def_PendantContraction_CyclePaths

set_option autoImplicit false

namespace PendantContraction

open scoped Classical in
/-- **Equation (2)** (Alexander M. Kramer, *Contracting a pendant edge can increase the mean
subtree order*, hexagon:2611.00151v2, Equation (2), p. 2). With `Q_X`, `S_X` the number and total
order of the cycle paths containing `X`, and `U = {0, 2t}`:
`N_t = ∑_{X ⊆ U} t^|X| Q_X + t(t+1)`,
`R_t = ∑_{X ⊆ U} t^|X| (S_X + ½(t+1)|X| Q_X) + ⅓ t(t+1)(t+2)`,
and replacing `Q_X`, `S_X` by `Q_{X∪{v}}`, `S_{X∪{v}}` and omitting the last terms gives `A_t`, `B_t`. The
expansion uses, for every cycle path `P` through `h` attachment vertices, the identities
`(t+1)^h = ∑_{X ⊆ U∩V(P)} t^|X|` and `∑_{X ⊆ U∩V(P)} |X| t^|X| = h t (t+1)^(h−1)`.

**Formalization Note.** `N_t = N(H_t)`, `R_t = R(H_t)`, and `A_t`, `B_t` are the number and total order of the
subtrees of `H_t` containing `v`. Equations with fractions are in `ℚ`. For `h = 0` the exponent `h − 1` is `0`
in `ℕ`, and the right-hand side is `0` because of the factor `h`. -/
theorem equation_2 (t : ℕ+) :
    (∀ P : (SimpleGraph.cycleGraph (8 * (t : ℕ))).Subgraph, IsSubtree P →
      ((t : ℕ) + 1) ^ ((U t).filter (· ∈ P.verts)).card =
        ∑ X ∈ ((U t).filter (· ∈ P.verts)).powerset, (t : ℕ) ^ X.card ∧
      ∑ X ∈ ((U t).filter (· ∈ P.verts)).powerset, X.card * (t : ℕ) ^ X.card =
        ((U t).filter (· ∈ P.verts)).card * (t : ℕ) *
          ((t : ℕ) + 1) ^ (((U t).filter (· ∈ P.verts)).card - 1)) ∧
    numSubtrees (H t) = ∑ X ∈ (U t).powerset, (t : ℕ) ^ X.card * Q t X + (t : ℕ) * ((t : ℕ) + 1) ∧
    (totalOrder (H t) : ℚ) =
      ∑ X ∈ (U t).powerset, (t : ℚ) ^ X.card *
        ((S t X : ℚ) + 1 / 2 * ((t : ℚ) + 1) * (X.card : ℚ) * (Q t X : ℚ)) +
      1 / 3 * (t : ℚ) * ((t : ℚ) + 1) * ((t : ℚ) + 2) ∧
    numSubtreesContaining (H t) {vH t} =
      ∑ X ∈ (U t).powerset, (t : ℕ) ^ X.card * Q t (X ∪ {cycleVertexT t}) ∧
    (totalOrderContaining (H t) {vH t} : ℚ) =
      ∑ X ∈ (U t).powerset, (t : ℚ) ^ X.card *
        ((S t (X ∪ {cycleVertexT t}) : ℚ) +
          1 / 2 * ((t : ℚ) + 1) * (X.card : ℚ) * (Q t (X ∪ {cycleVertexT t}) : ℚ)) := by sorry

end PendantContraction

