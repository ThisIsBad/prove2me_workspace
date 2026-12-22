import Mathlib
import Definitions.Def_PersuadeEarly_Private_Valuation
import Definitions.Def_PersuadeEarly_Private_Mechanism
import Definitions.Def_PersuadeEarly_Private_AppendixA

namespace PersuadeEarly.Private

/-- Drakopoulos, Jain, Randhawa, Persuading Customers to Buy Early: The Value of Personalized Information Provisioning, SSRN 3191629 (version of April 17, 2020), p. 44, Lemma 3: let `t*` be an optimal solution of (A.16); then, for the pair of prices
`p1, p2`, the `(t*, p1, p2)`-mechanism is an optimal private signaling mechanism.

Stated as: for prices `0 ≤ p2 < p1` and a maximizer `t*` of `J` over the feasible thresholds of
(A.16), the `(t*, p1, p2)`-mechanism is valid and obedient, earns `D̄(p1, p2)`, and earns at least
as much as every valid obedient mechanism with the same prices.

**Formalization Note** `p2 < p1` is implicit in (A.16) and in (B), which divide by `p1 − p2`.
(B) is read with `min{·, 1}`; `D̄` includes the no-Buy threshold (`F̄(t) = 0`). The obedience
conjunct is the paper's "after observing that the above is feasible in the original problem". -/
theorem lemma_3 (M : Model) (hM : M.Standing) :
    ∀ p1 p2 : ℝ, 0 ≤ p2 → p2 < p1 → ∀ tstar, feasible M p1 p2 tstar →
      (∀ t, feasible M p1 p2 t → J M p1 p2 t ≤ J M p1 p2 tstar) →
      (tMech M p1 p2 tstar).Valid ∧ (tMech M p1 p2 tstar).Obedient ∧
        (tMech M p1 p2 tstar).revenue = Dbar M p1 p2 ∧
        ∀ (n : ℕ) (N : Mech M n), N.Valid → N.Obedient → N.p1 = p1 → N.p2 = p2 →
          N.revenue ≤ (tMech M p1 p2 tstar).revenue := by sorry

end PersuadeEarly.Private

