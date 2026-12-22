import Mathlib
import Definitions.Def_SilverRateSC_pOf
import Definitions.Def_SilverRateSC_aBeta
import Definitions.Def_SilverRateSC_worstDist

open scoped ENNReal

namespace SilverRateSC

/-- **Proposition 5.3 (Global lower bound for fixed `β`).** There exist absolute constants
`c_*, C, ξ > 0` with the following property. For every `0 < β ≤ 1/4` and `κ ≥ 4`, set
`S_0 := ξκ`, `m := ⌊c_*(κ/a_β)^{1/p(c_β)}⌋` (24). If `S_0 ≥ 1` and `m ≥ 1`, then every horizon
`n ≥ 1` and every nonnegative schedule `H` satisfy `D_{n,κ}(H) ≥ exp[−C(1 + n/m) log(m + 1)]` (25).

Liu, Ye, *Silver Rate Is (Almost) Optimal for Gradient Descent: The Strongly Convex Case*,
arXiv:2609.26873, Proposition 5.3, p. 21.

**Formalization Note** `c_*, C, ξ` precede `β, κ`. `m` is `Nat.floor`, `log` is natural, the
schedule is a `List ℝ` with nonnegative entries and `n` its length, and `D_{n,κ}` is `worstDist`
(in `ℝ≥0∞`, so the bound is `ENNReal.ofReal` of the real right-hand side). -/
theorem proposition_5_3 :
    ∃ cs C ξ : ℝ, 0 < cs ∧ 0 < C ∧ 0 < ξ ∧
      ∀ β κ : ℝ, 0 < β → β ≤ 1 / 4 → 4 ≤ κ →
        1 ≤ ξ * κ → 1 ≤ ⌊cs * (κ / aBeta β) ^ (1 / pOf (cBeta β))⌋₊ →
        ∀ H : List ℝ, 1 ≤ H.length → (∀ x ∈ H, 0 ≤ x) →
          ENNReal.ofReal (Real.exp (-C * (1 + (H.length : ℝ) /
              ⌊cs * (κ / aBeta β) ^ (1 / pOf (cBeta β))⌋₊) *
              Real.log (⌊cs * (κ / aBeta β) ^ (1 / pOf (cBeta β))⌋₊ + 1))) ≤
            worstDist κ H := by sorry

end SilverRateSC

