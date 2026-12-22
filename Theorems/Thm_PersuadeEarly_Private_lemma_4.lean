import Mathlib
import Definitions.Def_PersuadeEarly_Private_Valuation
import Definitions.Def_PersuadeEarly_Private_AppendixA

namespace PersuadeEarly.Private

/-- Drakopoulos, Jain, Randhawa, Persuading Customers to Buy Early: The Value of Personalized Information Provisioning, SSRN 3191629 (version of April 17, 2020), p. 44, Lemma 4 (corrected reading): "The optimal solution to (A.18) is such that either:
(a) F̄(p2) ≤ qL or (b) F̄(p1) = qL."

Stated as the claim its proof (pp. 46–50) establishes: for prices `0 ≤ p2 < p1` with
`F̄(p2) > qL`, moving `p1` to `F̄^{-1}(qL)` does not lower the value, `D̄(p1, p2) ≤ D̄(F̄^{-1}(qL), p2)`.

**Formalization Note** As printed ("the optimal solution … is such that") the lemma fails at ties:
for uniform valuations on `[0, 1]`, `qL = 0.2`, `P(H) = 0.8`, `p2 = 0.5`, every `p1 ∈ [0.6, 0.8]`
attains the optimum `0.236` with `F̄(p2) > qL` and `F̄(p1) ≠ qL`. The weak form here is what the
proof of Theorem 2 uses. `p2 < p1` is implicit in (A.16)–(A.18). -/
theorem lemma_4 (M : Model) (hM : M.Standing) :
    ∀ p1 p2 : ℝ, 0 ≤ p2 → p2 < p1 → M.qL < M.Fbar p2 →
      Dbar M p1 p2 ≤ Dbar M (M.FbarInv M.qL) p2 := by sorry

end PersuadeEarly.Private

