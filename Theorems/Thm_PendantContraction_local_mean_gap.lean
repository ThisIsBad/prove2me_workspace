import Mathlib
import Definitions.Def_PendantContraction_SubtreeOrder
import Definitions.Def_PendantContraction_Construction

set_option autoImplicit false

namespace PendantContraction

/-- **Local mean gap** (Alexander M. Kramer, *Contracting a pendant edge can increase the mean
subtree order*, hexagon:2611.00151v2, Section 2, p. 2, and Section 1, p. 1).
`μ(H_t, v) − μ(H_t) = B_t/A_t − R_t/N_t = −13t/285 + O(1)`; so for sufficiently large `t` the local mean
`μ(H_t, v)` lies below `μ(H_t)` by an amount linear in `t`.

**Formalization Note.** `N_t`, `R_t` count the subtrees of `H_t`, and `A_t`, `B_t` the subtrees of `H_t` (not `G_t`)
containing `v`. `O(1)` is one constant `C`, chosen before `t`, that bounds the error for every `t ≥ 1`; this is
equivalent to the bound for all large `t`. "Below by an amount linear in `t`" is a constant `c > 0` with
`μ(H_t, v) ≤ μ(H_t) − c t` for all large `t`. -/
theorem local_mean_gap :
    (∀ t : ℕ+, localMean (H t) (vH t) - meanOrder (H t) =
      (totalOrderContaining (H t) {vH t} : ℚ) / (numSubtreesContaining (H t) {vH t} : ℚ) -
        (totalOrder (H t) : ℚ) / (numSubtrees (H t) : ℚ)) ∧
    (∃ C : ℚ, ∀ t : ℕ+,
      |localMean (H t) (vH t) - meanOrder (H t) - (-(13 * (t : ℚ) / 285))| ≤ C) ∧
    (∃ c : ℚ, 0 < c ∧ ∃ T : ℕ+, ∀ t : ℕ+, T ≤ t →
      localMean (H t) (vH t) ≤ meanOrder (H t) - c * (t : ℚ)) := by sorry

end PendantContraction

