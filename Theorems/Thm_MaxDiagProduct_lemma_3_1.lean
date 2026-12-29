import Mathlib
import Definitions.Def_MaxDiagProduct_Filling
import Definitions.Def_MaxDiagProduct_LogConstants

namespace MaxDiagProduct

/-- **Lemma 3.1** (logarithmic inequality with two contacts). Lavi, *The Maximum Diagonal Product of a Stochastic Matrix of Bounded Rank*, hexagon:2611.00296v1, Lemma 3.1, (3.2), p. 5
(PDF p. 5).

Let `q ≥ 1` be an integer. For every `0 < x ≤ 1`, `log x ≤ λ_q h(x) + β_q`, with equality exactly
at `x = 1/q` and `x = 1/(q+1)`.

**Formalization Note.** The paper fixes `q` as the quotient in (1.2), `n = q k + s`, `1 ≤ k ≤ n`;
the values it takes are exactly the integers `q ≥ 1`. -/
theorem lemma_3_1 (q : ℕ) (hq : 1 ≤ q) (x : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    Real.log x ≤ lam q * fillH x + bet q ∧
      (Real.log x = lam q * fillH x + bet q ↔ x = 1 / (q : ℝ) ∨ x = 1 / ((q : ℝ) + 1)) := by sorry

end MaxDiagProduct

