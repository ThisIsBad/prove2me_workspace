import Mathlib
import Definitions.Def_PersuadeEarly_Private_Valuation
import Definitions.Def_PersuadeEarly_Private_Mechanism

namespace PersuadeEarly.Private

/-- Drakopoulos, Jain, Randhawa, Persuading Customers to Buy Early: The Value of Personalized Information Provisioning, SSRN 3191629 (version of April 17, 2020), p. 15, Theorem 1 (c): the firm's revenue under any optimal public signaling mechanism is
`R*_ϕ = P(L) p1 F̄(p1) + P(H) p2 F̄(p2)` (11), with `p1 = max{F̄^{-1}(qL), p^m}` and `p2 = p^m`.

Stated as: `R*_ϕ` is the greatest revenue of a valid public signaling mechanism (with any finite
public signal space `Fin n` and any prices `p1, p2 ≥ 0`); in particular it is attained.

**Formalization Note** Public mechanisms are the aggregate straightforward mechanisms whose
recommendations depend only on the public signal `k` and the valuation, and which are obedient
given each realized `k` (`Mech.IsPublic`). Holds for every `qL ∈ (0, 1]`. -/
theorem theorem_1_c (M : Model) (hM : M.Standing) :
    IsGreatest {r | ∃ (n : ℕ) (N : Mech M n), N.Valid ∧ N.IsPublic ∧ N.revenue = r} (Rphi M) := by sorry

end PersuadeEarly.Private

