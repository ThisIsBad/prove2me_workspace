import Mathlib
import Definitions.Def_PersuadeEarly_Private_Valuation
import Definitions.Def_PersuadeEarly_Private_Mechanism
import Definitions.Def_PersuadeEarly_Private_PrivateMech

namespace PersuadeEarly.Private

/-- Drakopoulos, Jain, Randhawa, Persuading Customers to Buy Early: The Value of Personalized Information Provisioning, SSRN 3191629 (version of April 17, 2020), p. 17, Theorem 2: if `qL ≤ F̄(p^m)`, then the private signaling mechanism described by (PS1)
and (PS2) is the optimal signaling mechanism. In this case, `R_private > R*_ϕ`.

Stated as: if `qL ≤ F̄(p^m)`, then (i) the price condition (14) has a root `p2 ∈ (0, p1)`, where
`p1 = F̄^{-1}(qL)`; and (ii) for every root `p2 ∈ [0, p1)` of (14), the mechanism (PS2) is valid and
obedient, earns at least the revenue of every valid obedient mechanism at any prices
`p1', p2' ≥ 0` and any finite latent index, and earns strictly more than `R*_ϕ`.

**Formalization Note** The game of Definitions 1–2 is replaced by obedient straightforward
mechanisms with aggregate masses and a finite latent index (`Mech`), the class the paper's proofs
reduce to (p. 39, footnote 5). "The optimal" is stated as "an optimal" (ties exist). Prices
`p2' > p1'` are included (p. 8). (14) is written `F̄(p2) − p2 f(p2) = F̄(v̄)`. The existence conjunct
keeps the second part from being vacuous; the root lies in `(0, p1)` (p. 45 says `(0, p^m)`, which
fails when `F̄(v̄) = 0` at `p2 = p^m`). -/
theorem theorem_2 (M : Model) (hM : M.Standing) (hq : M.qL ≤ M.Fbar M.pm) :
    (∃ p2, 0 < p2 ∧ p2 < M.FbarInv M.qL ∧ PS14 M p2) ∧
    ∀ p2, 0 ≤ p2 → p2 < M.FbarInv M.qL → PS14 M p2 →
      (psMech M p2).Valid ∧ (psMech M p2).Obedient ∧
      (∀ (n : ℕ) (N : Mech M n), N.Valid → N.Obedient → N.revenue ≤ (psMech M p2).revenue) ∧
      Rphi M < (psMech M p2).revenue := by sorry

end PersuadeEarly.Private

