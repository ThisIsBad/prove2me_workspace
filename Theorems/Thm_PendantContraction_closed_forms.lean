import Mathlib
import Definitions.Def_PendantContraction_SubtreeOrder
import Definitions.Def_PendantContraction_Construction
import Definitions.Def_PendantContraction_CyclePaths

set_option autoImplicit false

namespace PendantContraction

/-- **Closed forms of `N_t`, `R_t`, `A_t`, `B_t`** (Alexander M. Kramer, *Contracting a pendant edge can increase the mean
subtree order*, hexagon:2611.00151v2, Section 2, p. 2).
`N_t = Q_∅ + 2t Q_{0} + t² Q_{0,2t} + t(t+1)`, and
`N_t = 20t⁴ + 68t³ + 73t² + t`, `3R_t = 428t⁵ + 1288t⁴ + 1085t³ + 119t² + 2t`,
`A_t = 19t⁴ + 54t³ + 40t² + 4t`, `3B_t = 404t⁵ + 1096t⁴ + 807t³ + 116t² + 4t`.

**Formalization Note.** `N_t` and `R_t` are the number and total order of the subtrees of the graph `H_t`, and
`A_t`, `B_t` those of its subtrees containing `v`. All identities are between natural numbers. The attachment
vertex `0` is `attachVertex t 0`, and `{0, 2t}` is `U t`. -/
theorem closed_forms (t : ℕ+) :
    numSubtrees (H t) =
      Q t ∅ + 2 * (t : ℕ) * Q t {attachVertex t 0} + (t : ℕ) ^ 2 * Q t (U t) +
        (t : ℕ) * ((t : ℕ) + 1) ∧
    numSubtrees (H t) = 20 * (t : ℕ) ^ 4 + 68 * (t : ℕ) ^ 3 + 73 * (t : ℕ) ^ 2 + (t : ℕ) ∧
    3 * totalOrder (H t) =
      428 * (t : ℕ) ^ 5 + 1288 * (t : ℕ) ^ 4 + 1085 * (t : ℕ) ^ 3 + 119 * (t : ℕ) ^ 2 + 2 * (t : ℕ) ∧
    numSubtreesContaining (H t) {vH t} =
      19 * (t : ℕ) ^ 4 + 54 * (t : ℕ) ^ 3 + 40 * (t : ℕ) ^ 2 + 4 * (t : ℕ) ∧
    3 * totalOrderContaining (H t) {vH t} =
      404 * (t : ℕ) ^ 5 + 1096 * (t : ℕ) ^ 4 + 807 * (t : ℕ) ^ 3 + 116 * (t : ℕ) ^ 2 + 4 * (t : ℕ) := by sorry

end PendantContraction

