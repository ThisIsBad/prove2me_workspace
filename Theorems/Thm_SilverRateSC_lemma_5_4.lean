import Mathlib
import Definitions.Def_SilverRateSC_pOf
import Definitions.Def_SilverRateSC_aBeta
import Definitions.Def_SilverRateSC_worstDist
import Definitions.Def_SilverRateSC_worstGap

open scoped ENNReal

namespace SilverRateSC

/-- **Lemma 5.4.** Under the hypotheses of Proposition 5.3, let `m` and `C` be as there. For every
integer `n ≥ 1` and every schedule `H ∈ [0, ∞)^n`,
`min{D_{n,κ}(H), E_{n,κ}(H)} ≥ exp[−(Cn/m) log(m + 1)]` (28).

Liu, Ye, *Silver Rate Is (Almost) Optimal for Gradient Descent: The Strongly Convex Case*,
arXiv:2609.26873, Lemma 5.4, p. 23 (hypotheses of Proposition 5.3, p. 21).

**Formalization Note** "Let `m` and `C` be as there" is made standalone: the constants
`c_*, C, ξ > 0` are quantified once and both (25) (Proposition 5.3) and (28) are asserted with
the same `C` and `m = ⌊c_*(κ/a_β)^{1/p(c_β)}⌋`, `S_0 = ξκ`. `D_{n,κ}`, `E_{n,κ}` are `worstDist`,
`worstGap` in `ℝ≥0∞`. -/
theorem lemma_5_4 :
    ∃ cs C ξ : ℝ, 0 < cs ∧ 0 < C ∧ 0 < ξ ∧
      ∀ β κ : ℝ, 0 < β → β ≤ 1 / 4 → 4 ≤ κ →
        1 ≤ ξ * κ → 1 ≤ ⌊cs * (κ / aBeta β) ^ (1 / pOf (cBeta β))⌋₊ →
        ∀ H : List ℝ, 1 ≤ H.length → (∀ x ∈ H, 0 ≤ x) →
          ENNReal.ofReal (Real.exp (-C * (1 + (H.length : ℝ) /
              ⌊cs * (κ / aBeta β) ^ (1 / pOf (cBeta β))⌋₊) *
              Real.log (⌊cs * (κ / aBeta β) ^ (1 / pOf (cBeta β))⌋₊ + 1))) ≤
            worstDist κ H ∧
          ENNReal.ofReal (Real.exp (-(C * H.length /
              ⌊cs * (κ / aBeta β) ^ (1 / pOf (cBeta β))⌋₊) *
              Real.log (⌊cs * (κ / aBeta β) ^ (1 / pOf (cBeta β))⌋₊ + 1))) ≤
            min (worstDist κ H) (worstGap κ H) := by sorry

end SilverRateSC

