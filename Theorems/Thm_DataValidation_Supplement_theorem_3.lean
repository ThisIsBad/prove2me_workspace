import Mathlib
import Definitions.Def_DataValidation_Supplement_Algorithms

set_option autoImplicit false

namespace DataValidation.Supplement

/-- **Theorem 3** (Tinguely--van der Heijden, *Approximation and Hardness for the Data
Validation Problem*, arXiv:2611.06773, sha256 6595f819..., p.2 (PDF p.3), proof p.9
(PDF p.10)). For every fixed rational `p ∈ (0,1]`, on arbitrary DAG instances with valid encoded
probabilities, unit probing costs and success probability `p` on every edge, a uniform encoded
algorithm returns a valid randomized adaptive policy whose reward is an `m`-approximation, in
`O(m n min{m,T})` Cook--Levin steps.

**Formalization Note.** Rational probabilities are the published instance encoding. The algorithm
may depend on the fixed `p`. Its finite policy family implements the paper's uniform random choice
of an edge followed by an edge-optimal policy. On the empty-edge instance, both optimum and reward
are zero; `max 1 m` states that harmless branch without adding `m > 0`. The additive `+1` in the
step bound is the standard totalization of big-O at zero. `IsDAGValid` omits only
transitivity from the base instance predicate, implementing the paper's explicit remark that these
algorithms work for arbitrary DAGs. -/
theorem theorem_3 (p : ℚ) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∃ (A : PolicyAlgorithm) (C : ℕ), 0 < C ∧
      IsPolicyApproximationOn A (fun I => max 1 I.E.card)
        (fun I => IsDAGValid I ∧ IsUniform p I) ∧
      ∀ I, IsDAGValid I → 0 < I.T → IsUniform p I →
        A.time I ≤ C * (I.E.card * I.n * min I.E.card I.T + 1) := by sorry

end DataValidation.Supplement

