import Mathlib

namespace DHRUniq

/-- **Majorization** (Donald, Horodecki, Rudolph, *The uniqueness theorem for entanglement measures*, arXiv:quant-ph/0105017v2, Definition 6, p. 6): for probability distributions
`(p_i)_{i=1}^{m_1}` and `(q_i)_{i=1}^{m_2}` arranged in decreasing order, `(q_i)` majorizes `(p_i)`
if `∑_{i=1}^k q_i ≥ ∑_{i=1}^k p_i` for all `k ≤ min{m_1, m_2}` (eq. (10)).

**Formalization Note** The sequences are lists, so that they may have different lengths, and
`Majorizes q p` is `q ≻ p`. Being decreasing probability distributions is the precondition of the
definition, not part of the predicate: the mission applies `Majorizes` only to `schmidtCoeffs` and
to the antitone Schmidt coefficients of Theorem 7. For `k = 0` the inequality is `0 ≤ 0`. -/
def Majorizes (q p : List ℝ) : Prop :=
  ∀ k ≤ min p.length q.length, (p.take k).sum ≤ (q.take k).sum

end DHRUniq
