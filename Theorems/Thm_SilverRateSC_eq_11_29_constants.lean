import Mathlib
import Definitions.Def_SilverRateLB_pSil
import Definitions.Def_SilverRateSC_pOf
import Definitions.Def_SilverRateSC_aBeta

namespace SilverRateSC

/-- **The bending constants, (11) and the estimates before (29).** The construction yields
constants `a_β ≥ 8` and `1 < c_β < 2`, depending only on `β`, with `c_β = 1 + O(β)`,
`log a_β = O(1/β)`, uniformly when `0 < β ≤ 1/4` (11); moreover `1/p(c_β) = 1/p_sil − O(β)`.

Liu, Ye, *Silver Rate Is (Almost) Optimal for Gradient Descent: The Strongly Convex Case*,
arXiv:2609.26873, (11), p. 15, and §5.2 "Choosing the Bending Parameter", p. 24.

**Formalization Note** Each `O(·)` is written out with one constant `C'`, chosen before `β` (this is
"uniformly when `0 < β ≤ 1/4`"); `X = Y + O(Z)` reads `|X − Y| ≤ C' Z`. `a_β`, `c_β` are the
explicit constants (31), (34); `p_sil` is the published `SilverRateLB.pSil`; `log` is natural. -/
theorem eq_11_29_constants :
    ∃ C' : ℝ, 0 < C' ∧ ∀ β : ℝ, 0 < β → β ≤ 1 / 4 →
      8 ≤ aBeta β ∧ 1 < cBeta β ∧ cBeta β < 2 ∧
      |cBeta β - 1| ≤ C' * β ∧ |Real.log (aBeta β)| ≤ C' / β ∧
      |1 / pOf (cBeta β) - 1 / SilverRateLB.pSil| ≤ C' * β := by sorry

end SilverRateSC

